import Extension.Front
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (r : ∀ i, V i → ℕ)
variable {J : Type} [Fintype J] (o : Point V)

theorem front_lines (B S : Rel V) (g : J → Point V) (code : Law.Code g)
    (f : ∀ a, edge r B (g a)) (hs : ∀ z, S z ↔ B z ∨ ∃ a, g a = z) :
    Hbox w o univ S = Hbox w o univ B * ∏ a, entry w r (g a) (g a) := by
  unfold Hbox entry
  rw [prod_comm (s := (univ : Finset J)),← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  let u := fun j => update (g j) i (o i)
  have hu (j) : Law.line i (u j) = Law.line i (g j) := by
    funext k; exact update_of_ne k.property _ _
  have inj : Injective u := fun a b h => code i (by dsimp; rw [← hu,← hu b,h])
  let c := fun j => pivot w r i (g j i) (g j i)
  let q (z : Point V) := ∏ j, if u j = z then c j else 1
  have eq : ∏ z ∈ grid o (univ.erase i), q z = ∏ j, c j := by
    unfold q
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    rw [prod_ite_eq,if_pos (by simp [on_grid,u])]
  change _ = _ * ∏ j, c j
  rw [← eq,← prod_mul_distrib]
  refine prod_congr rfl fun z hz => ?_
  by_cases inU : ∃ j, u j = z
  · obtain ⟨j,rfl⟩ := inU
    have qb : q (u j) = c j := by simp [q,inj.eq_iff]
    have before (a : V i) : B (update (u j) i a) ↔ r i a < r i (g j i) := by
      constructor
      · intro h
        obtain ⟨k,hk⟩ := (f j).1 _ h
        by_cases e : k = i
        · subst k; simpa using hk
        simp [e,u] at hk
      intro h
      apply (f j).2
      · intro k
        by_cases e : k = i
        · subst k;simpa using h.le
        simp [u,e]
      exact ⟨i,by simpa using h⟩
    have added (a : V i) : (∃ l, g l = update (u j) i a) ↔ a = g j i := by
      constructor
      · rintro ⟨l,hl⟩
        have e : l = j := code i (by
          dsimp; rw [hl,← hu j]
          funext k; exact update_of_ne k.property _ _)
        subst l
        simpa using (congrFun hl i).symm
      rintro rfl; exact ⟨j,by simp [u]⟩
    have after (a : V i) :
        (if S (update (u j) i a) then w.p i a else 0) =
        (if r i a < r i (g j i) then w.p i a else 0) +
        if a = g j i then w.p i a else 0 := by
      rw [hs,before,added]
      by_cases e : a = g j i <;> simp [e]
    rw [qb]
    simp only [lineMass,after,before,sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),
      c,pivot,lt_self_iff_false,↓reduceIte,Real.mul_self_sqrt (w.pos _ _).le]
    rw [←sub_sub]
    change residual w r i (g j i) - _ = residual w r i (g j i) * _
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (tail_pos w r i (g j i)).ne']
  have qz : q z = 1 := prod_eq_one fun j _ => if_neg (fun h => inU ⟨j,h⟩)
  have same (a : V i) : S (update z i a) ↔ B (update z i a) := by
    rw [hs]
    refine or_iff_left ?_
    rintro ⟨j,hj⟩
    have ht : z i = o i := (on_grid _ _ _).mp hz i (by simp)
    exact inU ⟨j,by simp [u,hj,← ht]⟩
  simp only [lineMass,same,qz,mul_one]

def down (P : Rel V) := ∀ i (a b : V i), r i a ≤ r i b →
  ∀ x, P (update x i b) → P (update x i a)

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem down_ample (s : Finset I) (P : Rel V) (h : down r P) : Ample s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    rw [ample_iff]
    constructor
    · intro i j _ _ ne a b c d x
      have hab := h i a b
      have hba := h i b a
      simp only [step,Bool.false_eq_true,↓reduceIte,update_comm ne]
      rcases le_total (r i a) (r i b) with l|l
      · exact fun ht => ht.2.imp (fun e => ⟨hab l _ e,e⟩) (fun e => ⟨hab l _ e,e⟩)
      exact fun ht => ht.1.imp (fun e => ⟨e,hba l _ e⟩) (fun e => ⟨e,hba l _ e⟩)
    intro q i a b hi
    apply ih _ (erase_ssubset hi)
    intro j c d le x
    by_cases e : i = j
    · subst j;simp [step]
    have z (k : V i) : P (update (update x i k) j d) → P (update (update x i k) j c) :=
      h j c d le _
    cases q <;> simp only [step,Bool.false_eq_true,↓reduceIte,update_comm (Ne.symm e)]
    · exact Or.imp (z a) (z b)
    exact And.imp (z a) (z b)
end Ferrers.Stab
