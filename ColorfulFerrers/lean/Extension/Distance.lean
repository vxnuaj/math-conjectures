import Extension.Layer
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

namespace Layer
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} (k : J → I → Fin n)

omit [Fintype I] in
theorem obstruction (s : Finset I) (h : 2 ≤ s.card) (P : Rel (Bits I))
    (onS : ∀ z, P z ↔ ∃ b, ∀ i ∈ s, z i = b) : ¬Ample s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    intro good
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    have c := card_erase_of_mem hi
    by_cases more : 2 ≤ (s.erase i).card
    · apply ih _ (erase_ssubset hi) more (step false i false true P) _ (good.reduce false i false true hi)
      intro z
      simp only [step,Bool.false_eq_true,↓reduceIte,onS]
      have restrict (a : Bool) (e : ∃ b, ∀ j ∈ s, update z i a j = b) :
          ∃ b, ∀ j ∈ s.erase i, z j = b := by
        obtain ⟨b,hb⟩ := e
        exact ⟨b,fun j hj => by simpa [(mem_erase.mp hj).1] using hb j (mem_of_mem_erase hj)⟩
      refine ⟨fun e => e.elim (restrict _) (restrict _),?_⟩
      rintro ⟨b,hb⟩
      have e : ∃ a, ∀ j ∈ s, update z i b j = a := by
        refine ⟨b,fun j hj => ?_⟩
        by_cases ne : j = i
        · subst j;simp
        rw [update_of_ne ne]
        exact hb j (mem_erase.mpr ⟨ne,hj⟩)
      cases b <;> tauto
    obtain ⟨j,hj⟩ := card_eq_one.mp (by omega : (s.erase i).card = 1)
    have eq : s = {i,j} := by rw [← hj,insert_erase hi]
    have ne : i ≠ j := fun e => notMem_erase i s (by rw [hj,e];simp)
    subst s
    have bad := good.squares i j (by simp) (by simp) ne false true false true (origin I)
    simp [step,onS,ne,Ne.symm ne] at bad

omit [Fintype J] [DecidableEq J] in
theorem changed [Nontrivial I] (h : Anti k) (P : Rel (V I n)) (hp : Ample univ P) (j : J) :
    ∃ z : Point (V I n), (∀ i, (z i).1 = k j i) ∧ ¬(family k z ↔ P z) := by
  let sub (z : Point (Bits I)) : Point (V I n) := fun i => (k j i,if z i then 1 else 0)
  have cl (z : Point (Bits I)) : family k (sub z) ↔ ∃ b, ∀ i ∈ (univ : Finset I), z i = b := by
    constructor
    · rintro (l|⟨⟨b,a⟩,e⟩)
      · obtain ⟨i,l⟩ := earlier k h j l
        exact (lt_irrefl _ l).elim
      refine ⟨decide (b = 1),fun i _ => ?_⟩
      have f : b = if z i then 1 else 0 := congrArg Prod.snd (congrFun e i)
      cases e : z i <;> simp [e] at f <;> simp [f]
    rintro ⟨b,hb⟩
    right
    refine ⟨(if b then 1 else 0,j),?_⟩
    funext i; simp [site,sub,hb]
  by_contra! no
  have agree (z) : P (sub z) ↔ ∃ b, ∀ i ∈ (univ : Finset I), z i = b :=
    (no (sub z) (fun _ => rfl)).symm.trans (cl z)
  have restr (s : Finset I) (Q : Rel (V I n)) (e : Ample s Q) :
      Ample s (fun z => Q (sub z)) := by
    induction s using Finset.strongInductionOn generalizing Q with
    | _ s ih =>
      have up (z : Point (Bits I)) (i : I) (a : Bool) :
          sub (update z i a) = update (sub z) i (k j i, if a then 1 else 0) := by
        ext l <;> by_cases ne : l = i <;> simp [sub,ne]
      rw [ample_iff]
      constructor
      · intro i l hi hl ne a b u v z
        simpa only [step,up] using e.squares i l hi hl ne
          (k j i, if a then 1 else 0) (k j i, if b then 1 else 0)
          (k j l, if u then 1 else 0) (k j l, if v then 1 else 0) (sub z)
      intro q i a b hi
      have g := ih _ (erase_ssubset hi) _ (e.reduce q i
        (k j i, if a then 1 else 0) (k j i, if b then 1 else 0) hi)
      unfold step
      simp only [up]
      exact g
  exact obstruction univ (by rw [card_univ];exact Fintype.one_lt_card) _ agree (restr _ P hp)


def units (I : Type) (n : ℕ) : ∀ i, V I n i → ℝ := fun _ _ => 1
def law (I : Type) (n : ℕ) [NeZero n] : Law (V I n) :=
  normal (units I n) (fun _ _ => one_pos)

variable [NeZero n] [Nontrivial I]
omit [Nontrivial I] [Fintype I] [DecidableEq I] in
theorem law_p (i : I) (v : V I n i) : (law I n).p i v = 1 / (2*(n:ℝ)) := by
  simp [law,normal,units,V,mul_comm]

omit [Nontrivial I] [DecidableEq I] in
theorem wt_eq (z : Point (V I n)) :
    wt (law I n) z = 1 / (2*(n:ℝ)) ^ Fintype.card I := by
  simp only [wt,law_p,prod_const,card_univ,one_div,inv_pow]

def target (_k : J → I → Fin n) :=
  (Fintype.card J : ℝ) / (2*(n:ℝ)) ^ Fintype.card I

omit [DecidableEq J] in
theorem lower (h : Anti k) (P : Rel (V I n)) (hp : Ample univ P) :
    target k ≤ edits (law I n) (family k) P := by
  choose f hf ne using changed k h P hp
  have inj : Injective f := by
    intro a b e
    by_contra d
    obtain ⟨j,l⟩ := h a b d
    rw [← hf a j,← hf b j,e] at l
    exact lt_irrefl _ l
  let G := fun z => if family k z ↔ P z then (0:ℝ) else wt (law I n) z
  calc
    _ = ∑ j, G (f j) := by simp [G,ne,wt_eq,target,div_eq_mul_inv]
    _ = ∑ z ∈ univ.image f, G z := (sum_image inj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
      unfold G;split <;> [exact le_rfl;exact wt_nn _ _])

omit [DecidableEq J] in
theorem upper (h : Anti k) :
    edits (law I n) (family k) (repair k) = target k := by
  let f := fun j => site k (1,j)
  have inj : Injective (site k) := injection _ (code k h)
  have fi : Injective f := fun _ _ e => (Prod.mk.inj (inj e)).2
  have ne (j) : ¬(family k (f j) ↔ repair k (f j)) := by
    intro e
    rcases e.mp (.inr ⟨(1,j),rfl⟩) with b | ⟨a,eq⟩
    · obtain ⟨i,l⟩ := earlier k h j b
      exact (lt_irrefl _ l).elim
    exact zero_ne_one (Prod.mk.inj (inj eq)).1
  unfold edits
  rw [← Fintype.sum_of_injective f fi (fun _ => 1 / (2*(n:ℝ)) ^ Fintype.card I) _
    (fun z nz => if_pos ?_) (fun j => by rw [if_neg (ne j),wt_eq])]
  · simp [target, div_eq_mul_inv]
  constructor
  · rintro (l|⟨⟨a,j⟩,e⟩)
    · exact .inl l
    fin_cases a
    · exact .inr ⟨j,e⟩
    exact (nz ⟨j,e⟩).elim
  rintro (l|⟨j,e⟩)
  · exact .inl l
  exact .inr ⟨(0,j),e⟩

end Layer
end Ferrers.Stab
