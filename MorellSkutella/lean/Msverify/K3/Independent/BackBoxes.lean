/- Backward certificates for arbitrary product targets in three-label games. -/
import Msverify.K3.Independent.FiniteGame

namespace Msverify.K3.Game.Back

abbrev Box := ℕ × ℕ × ℕ

def set (n e : ℕ) := Finset.univ.filter fun i : Fin n => e.testBit i.val

def size (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => size e n + if e.testBit n then 1 else 0

theorem size_eq (e n : ℕ) : size e n = (set n e).card := by
  unfold set
  have he (k : ℕ) : size e k =
      ∑ i : Fin k, if e.testBit i.val then (1:ℕ) else 0 := by
    induction k with
    | zero => simp [size]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc,size,ih]
      rfl
  rw [he,Finset.sum_boole,Nat.cast_id]

def pick (w e a : ℕ) : List (ℕ × ℕ) :=
  let h := a &&& e
  let o := a ^^^ h
  (if h == 0 then [] else [(e,w)]) ++ (if o == 0 then [] else [(o,0)])

def pre (d : Fin 3 → ℕ) (R s e : ℕ) (t : Box) : List Box :=
  (pick (d 0) e t.1).flatMap fun a =>
  (pick (d 1) e t.2.1).flatMap fun b =>
  (pick (d 2) e t.2.2).flatMap fun c =>
    let w := a.2 + b.2 + c.2
    if w < s+R ∧ s < w+R then [(a.1,b.1,c.1)] else []

def step (d : Fin 3 → ℕ) (R n e : ℕ) (T : List Box) : List Box :=
  (T.flatMap (pre d R (size e n) e)).eraseDups

def rewind (d : Fin 3 → ℕ) (R n : ℕ) : List ℕ → List Box → List Box
  | [], T => T
  | e :: es, T => rewind d R n es (step d R n e T)

variable {n e : ℕ} {d : Fin 3 → ℕ} {R : ℕ}

def In (t : Box) (f : Fin 3 → Fin n) : Prop :=
  t.1.testBit (f 0).val ∧ t.2.1.testBit (f 1).val ∧ t.2.2.testBit (f 2).val

theorem mem_set {i : Fin n} : i ∈ set n e ↔ e.testBit i.val := by simp [set]

theorem pick_ok {i j : Fin n} {a : ℕ} (w : ℕ)
    (h : Forward.Exchange (set n e) i j) (hj : a.testBit j.val) :
    ∃ b ∈ pick w e a, b.1.testBit i.val ∧
      b.2 = (if i ∈ set n e then w else 0) := by
  by_cases hi : i ∈ set n e
  · have hh : j ∈ set n e := h.elim (fun he => he ▸ hi) And.right
    have hp : a &&& e ≠ 0 := by
      intro hz
      have hb : (a &&& e).testBit j.val := by simp [hj,mem_set.mp hh]
      simp [hz] at hb
    exact ⟨(e,w),by simp [pick,hp],mem_set.mp hi,by simp [hi]⟩
  have he : i = j := h.resolve_right (fun hh => hi hh.1)
  subst j
  have ho : (a ^^^ (a &&& e)).testBit i.val := by
    simp [hj,show e.testBit i.val = false by simpa [mem_set] using hi]
  have hp : a ^^^ (a &&& e) ≠ 0 := by
    intro hz
    simp [hz] at ho
  exact ⟨(_,0),by simp [pick,hp],ho,by simp [hi]⟩

theorem step_ok {T : List Box} {f g : Fin 3 → Fin n} {t : Box}
    (ht : t ∈ T) (hg : In t g)
    (fit : |weight d (set n e) f - ((set n e).card : ℤ)| < (R : ℤ))
    (move : ∀ i, Forward.Exchange (set n e) (f i) (g i)) :
    ∃ u ∈ step d R n e T, In u f := by
  obtain ⟨a,ha,fa,wa⟩ := pick_ok (d 0) (move 0) hg.1
  obtain ⟨b,hb,fb,wb⟩ := pick_ok (d 1) (move 1) hg.2.1
  obtain ⟨c,hc,fc,wc⟩ := pick_ok (d 2) (move 2) hg.2.2
  have eq : weight d (set n e) f = ((a.2+b.2+c.2 : ℕ) : ℤ) := by
    simp [weight,Fin.sum_univ_three,wa,wb,wc]
  rw [eq,abs_lt,← size_eq] at fit
  have ok : a.2+b.2+c.2 < size e n+R ∧ size e n < a.2+b.2+c.2+R := by omega
  refine ⟨(a.1,b.1,c.1),?_,fa,fb,fc⟩
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨t,ht,List.mem_flatMap.mpr ⟨a,ha,
    List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,by simp [ok]⟩⟩⟩⟩

theorem nonempty {L : List ℕ} {T : List Box} {g : Fin 3 → Fin n}
    (h : Run d R (L.map (set n)) g) (hg : ∃ t ∈ T, In t g) :
    rewind d R n L T ≠ [] := by
  induction L generalizing T g with
  | nil =>
    obtain ⟨t,ht,_⟩ := hg
    exact List.ne_nil_of_mem ht
  | cons e L ih =>
    rw [List.map_cons] at h
    cases h with
    | step prior fit move =>
      obtain ⟨t,ht,gt⟩ := hg
      exact ih prior (step_ok ht gt fit move)

end Msverify.K3.Game.Back
