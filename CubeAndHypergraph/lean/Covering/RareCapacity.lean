import Covering.RareMass
import Covering.IdleSupply

/-! Enough anchors and enough terminal repairs, both with and without
a distinctness requirement. -/
noncomputable section
open Finset Classical
namespace Cube.Rare
variable {I : Type} [DecidableEq I] [Fintype I] {q d a b l r : ℕ} [NeZero q]
    {P : Cell I q} {D : Finset I} {x : I → Fin q} {g : Bool}

lemma idle_count (ha : a < q) (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :
    D.card.choose l * Idle.choices g (q-a) (D.card-l) ≤ (anchors a g D x l).card := by
  let f := Fin.castLEEmb (Nat.sub_le q a)
  apply Idle.count (x:=x) f
  intro P hp h
  refine mem_filter.mpr ⟨hp,?_⟩
  intro i hi hb
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hb
  rw [stars_plain] at hn
  obtain ⟨y,hy⟩ := h i (mem_sdiff.mpr ⟨hi,hn⟩)
  have hh := (on_iff ha hn).mp hl
  rw [← hy] at hh
  exact Nat.not_le_of_lt y.isLt hh

lemma active_count (ha : a < q) (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :
    D.card.choose l * Idle.choices g a (D.card-l) ≤
      ((Idle.hits g D x l).filter fun P => D ⊆ live (plain a P)).card := by
  apply Idle.count (x:=x) (upper ha)
  intro P hp h
  refine mem_filter.mpr ⟨hp,fun i hi => ?_⟩
  by_cases hs : i ∈ stars P
  · exact star_live _ (by rwa [stars_plain])
  obtain ⟨y,hy⟩ := h i (mem_sdiff.mpr ⟨hi,hs⟩)
  rw [on_iff ha hs,← hy]
  exact Nat.le_add_right _ _

lemma anchors_central (a b : ℕ) (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :
    anchors a g D x l ⊆ central a b g D x l := by
  intro P hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_⟩
  have he : D ∩ bottom (plain a P) = ∅ := disjoint_iff_inter_eq_empty.mp
    (disjoint_left.mpr fun _ hi => h _ hi)
  simp [level,he]

omit [NeZero q] in
lemma distinct_mass (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : d^3 ≤ q) (l : ℕ) :
    (1-err r)*(q:ℝ)^(d-l) ≤ Idle.choices true (q-2*d) (d-l) := by
  have hd' : 3*d ≤ d^3 := by
    rw [pow_succ']
    rw [mul_comm 3]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have he : 3*r*d^2 ≤ q := (Nat.mul_le_mul_right _
    (by omega : 3*r ≤ d)).trans ((pow_succ' d 2).symm.le.trans hq)
  have hh : 3*(r:ℝ)*d^2 ≤ q := by exact_mod_cast he
  have hl' : ((d-l:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d l
  have hp : 3*(d:ℝ) ≤ q := by exact_mod_cast hd'.trans hq
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h : 1-err r ≤ 1+((d-l:ℕ):ℝ)*(-(3*d:ℝ)/q) := by
    have he' : 3*(r:ℝ)*((d-l:ℕ):ℝ)*d ≤ q :=
      le_trans (by rw [sq,← mul_assoc]; gcongr) hh
    unfold err
    field_simp
    linarith
  have hn : (-2:ℝ) ≤ -(3*d:ℝ)/q := by rw [le_div_iff₀ qp]; linarith
  apply (mul_le_mul_of_nonneg_right (h.trans (one_add_mul_le_pow hn (d-l)))
    (pow_nonneg qp.le _)).trans
  rw [← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ qp.ne']
  have h3 := Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial (q-2*d) (d-l))
  rw [Nat.cast_pow] at h3
  apply le_trans _ h3
  apply pow_le_pow_left₀ (by linarith)
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_sub (by omega)]
  push_cast
  linarith

omit [NeZero q] in
lemma capacity (hl : l ≤ d) (ha : 2 ≤ a) (hg : g = true → 2*d ≤ a) :
    2^(d-l) ≤ d.choose l * Idle.choices g a (d-l) := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.choose_pos hl))
  unfold Idle.choices
  split
  · exact (Nat.pow_le_pow_left (by have := hg ‹_›;omega) _).trans (Nat.pow_sub_le_descFactorial ..)
  exact Nat.pow_le_pow_left ha _

end Cube.Rare
