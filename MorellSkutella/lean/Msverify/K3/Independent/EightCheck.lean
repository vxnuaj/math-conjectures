import Msverify.K3.Independent.EightMasks

namespace Msverify.K3.Eight.Check

abbrev Table := List (ℕ × ℕ)
abbrev Rel := Slot → Slot → ℕ

def any8 (f : Slot → ℕ) : ℕ :=
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5 ||| f 6 ||| f 7

def each8 (f : Slot → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7

def full (n : ℕ) := 2^(n*256)-1

def unique (p : Rel) : Bool :=
  each8 fun i => each8 fun j => each8 fun k =>
    (j.val == k.val) || ((p i j &&& p i k) == 0)

def onto (n : ℕ) (p : Rel) : Bool :=
  each8 fun j => any8 (fun i => p i j) == full n

def step (n : ℕ) (p : Rel) (i a : Slot) : ℕ :=
  p i a ||| ((any8 fun j => p i j &&& inside n j) &&& inside n a)

def select : Table → ℕ
  | [] => 0
  | (_,v)::rs => v ||| select rs

def source : Table → ℕ → ℕ
  | [],_ => 0
  | (r,_)::rs,t =>
    (if r.testBit t then 2^256-1 else 0) ||| (source rs t <<< 256)

def target : Table → ℕ → ℕ
  | [],_ => 0
  | (r,v)::rs,t => (if r.testBit t then v else 0) ||| target rs t

def loadMask (rs : Table) (a b c : Slot) : ℕ :=
  source rs (64*a.val+8*b.val+c.val) &&& permitted rs.length a b c

def first (rs : Table) (p : Rel) (i b c : Slot) : ℕ :=
  any8 fun a => step rs.length p i a &&& loadMask rs a b c

def second (rs : Table) (p : Rel) (i j c : Slot) : ℕ :=
  any8 fun b => step rs.length p j b &&& first rs p i b c

def third (rs : Table) (p : Rel) (i j k : Slot) : ℕ :=
  any8 fun c => step rs.length p k c &&& second rs p i j c

def checkAt (rs : Table) (p : Rel) (i j k : Slot) : Bool :=
  let y := target rs (64*i.val+8*j.val+k.val)
  (y &&& third rs p i j k) == y

def occupied (rs : Table) : Bool :=
  (any8 fun i => any8 fun j => any8 fun k =>
    source rs (64*i.val+8*j.val+k.val)) == full rs.length

def check (rs : Table) (p : Rel) : Bool :=
  unique p && onto rs.length p && (select rs == full rs.length) &&
  occupied rs && each8 (fun i => each8 fun j => each8 fun k => checkAt rs p i j k)


theorem at_any (f : Slot → ℕ) (k : ℕ) :
    (any8 f).testBit k = true ↔ ∃ i, (f i).testBit k = true := by
  simp only [any8, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (((((((h|h)|h)|h)|h)|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> simp_all

theorem from_each {f : Slot → Bool} (h : each8 f = true) (i : Slot) : f i = true := by
  simp only [each8,Bool.and_eq_true] at h
  fin_cases i <;> simp_all

theorem at_full {n q : ℕ} (hq : q < n) (e : Code) :
    (full n).testBit (q*256+e.val) = true := by
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

theorem bijection {n l : ℕ} {p : Rel} (hu : unique p = true)
    (hv : onto n p = true) (hf : (full n).testBit l = true) :
    ∃ σ : Slot ≃ Slot, ∀ i j, (p i j).testBit l = true → σ i = j := by
  have u : ∀ i j k, (p i j).testBit l = true → (p i k).testBit l = true → j = k := by
    intro i j k hij hik
    have h := from_each (from_each (from_each hu i) j) k
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h|h
    · exact Fin.ext h
    have bad := congrArg (fun x : ℕ => x.testBit l) h
    simp [Nat.testBit_and,hij,hik] at bad
  have v : ∀ j, ∃ i, (p i j).testBit l = true := by
    intro j
    have h := from_each hv j
    rw [beq_iff_eq] at h
    exact (at_any _ _).mp (h.symm ▸ hf : (any8 fun i => p i j).testBit l = true)
  choose g hg using v
  have inj : Function.Injective g := by
    intro a b he
    apply u (g a) a b (hg a)
    rw [he]
    exact hg b
  let f := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩)
  refine ⟨f.symm,fun i j hij => ?_⟩
  exact u i _ _ (by simpa only [show g = ⇑f from rfl, f.apply_symm_apply] using hg (f.symm i)) hij

theorem at_step {p : Rel} {n q : ℕ} {e : Code} (hq : q < n)
    {σ : Slot ≃ Slot} (hs : ∀ i j, (p i j).testBit (q*256+e.val) = true → σ i = j)
    {i a : Slot} (h : (step n p i a).testBit (q*256+e.val) = true) :
    Forward.Exchange (event e) (σ i) a := by
  simp only [step, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    at_any, at_inside hq] at h
  rcases h with h|⟨⟨j,hj,hj'⟩,ha⟩
  · exact Or.inl (hs i a h)
  exact Or.inr ⟨hs i j hj ▸ hj',ha⟩


theorem locate {rs : Table} {r : ℕ} (hr : r ∈ rs.map Prod.fst) :
    ∃ q < rs.length, ∀ (e : Code) t,
      (source rs t).testBit (q*256+e.val) = r.testBit t := by
  induction rs with
  | nil => simp at hr
  | cons z zs ih =>
    obtain ⟨u,v⟩ := z
    simp only [List.map_cons,List.mem_cons] at hr
    rcases hr with rfl|hr
    · refine ⟨0,by simp,fun e t => ?_⟩
      have he : e.val < 256 := e.isLt
      rw [source,Nat.testBit_or,Nat.testBit_shiftLeft]
      simp only [Nat.zero_mul,Nat.zero_add,show ¬e.val ≥ 256 by omega,decide_false,
        Bool.false_and,Bool.or_false]
      split <;> (try rw [Nat.testBit_two_pow_sub_one]) <;> simp_all
    · obtain ⟨q,hq,h⟩ := ih hr
      refine ⟨q+1,by simpa using hq,fun e t => ?_⟩
      have hl : (q+1)*256+e.val ≥ 256 := by omega
      rw [source,Nat.testBit_or,Nat.testBit_shiftLeft,
        show (q+1)*256+e.val-256 = q*256+e.val by omega, h e t]
      split <;> (try rw [Nat.testBit_two_pow_sub_one]) <;> simp [hl,show ¬(q+1)*256+e.val < 256 by omega]

theorem selected {rs : Table} {l : ℕ} (hs : (select rs).testBit l = true) :
    ∃ r ∈ rs.map Prod.fst, ∀ t, r.testBit t = true → (target rs t).testBit l = true := by
  induction rs with
  | nil => simp [select] at hs
  | cons z zs ih =>
    obtain ⟨u,v⟩ := z
    rw [select,Nat.testBit_or,Bool.or_eq_true] at hs
    rcases hs with hs|hs
    · refine ⟨u,by simp,fun t h => ?_⟩
      simp [target,h,Nat.testBit_or,hs]
    · obtain ⟨r,hr,h⟩ := ih hs
      refine ⟨r,by simp [hr],fun t ht => ?_⟩
      rw [target,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (h t ht)

theorem sound {rs : Table} {p : Rel} (h : check rs p = true) :
    Stable (rs.map Prod.fst) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hu,hv⟩,hs⟩,ho⟩,hc⟩ := h
  constructor
  · intro r hr
    obtain ⟨q,hq,h⟩ := locate hr
    have he := at_full hq 0
    rw [occupied,beq_iff_eq] at ho
    rw [← ho] at he
    simp only [at_any] at he
    obtain ⟨i,j,k,hb⟩ := he
    exact ⟨i,j,k,(h 0 _).symm.trans hb⟩
  intro r hr E
  obtain ⟨q,hq,h⟩ := locate hr
  obtain ⟨e,rfl⟩ := event_onto E
  have he := at_full hq e
  obtain ⟨σ,hσ⟩ := bijection hu hv he
  rw [← hs] at he
  obtain ⟨s,hs',ht⟩ := selected he
  refine ⟨s,hs',σ,fun i j k hb => ?_⟩
  have ok := from_each (from_each (from_each hc i) j) k
  simp only [checkAt, beq_iff_eq] at ok
  have ha := ht (64*i.val+8*j.val+k.val) hb
  have hl := (congrArg (fun x : ℕ => x.testBit (q*256+e.val)) ok).trans ha
  rw [Nat.testBit_and,Bool.and_eq_true] at hl
  have hg := hl.2
  simp only [third,second,first,loadMask,at_any,Nat.testBit_and,Bool.and_eq_true] at hg
  obtain ⟨c,hc',b,hb',a,ha',hm,hf⟩ := hg
  exact ⟨a,b,c,(h e _).symm.trans hm,at_permitted hq e a b c hf,
    at_step hq hσ ha',at_step hq hσ hb',at_step hq hσ hc'⟩

end Msverify.K3.Eight.Check
