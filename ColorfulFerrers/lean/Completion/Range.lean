import Completion.Isometric

/-! The interval of possible exponents in the last section. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Article
variable (d : ℕ) (hd : 2 ≤ d)

/-- Uniform weights on arbitrary nonempty finite alphabets. -/
def admissiblePowers (hd : 2 ≤ d) : Set ℝ :=
  letI := Fin.nontrivial_iff_two_le.mpr hd
  {a | 0 < a ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (V : Fin d → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
      (S : Rel V),
      let z := fun (i : Fin d) (_ : V i) => (1:ℝ)
      let hz := fun (i : Fin d) (_ : V i) => one_pos (α := ℝ)
      let p := normal z hz
      let r := R (canonical _) z hz S
      0 < H p S → 0 < r → c * rho p S ^ a ≤ -Real.log r}

theorem upper_power : ((2*d*(d-1) : ℕ):ℝ) ∈ admissiblePowers d hd := by
  letI := Fin.nontrivial_iff_two_le.mpr hd
  refine ⟨Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)),constant d,constant_pos d,?_⟩
  intro V _ _ _ S z hz p r h g
  have l := dimension_bound z hz S (canonical _) h
  rw [Real.rpow_natCast]
  dsimp only at l
  rw [Fintype.card_fin] at l
  exact l.trans (by linarith only [Real.log_le_sub_one_of_pos g])

theorem lower_power {a : ℝ} (h : a ∈ admissiblePowers d hd) : (d:ℝ)+1 ≤ a := by
  obtain ⟨ha,c,hc,u⟩ := h
  by_contra! hu
  obtain ⟨n,hn,S,hp,pr,_,bad⟩ := necessary d hd a c ha hu hc
  exact bad.not_ge (u _ S hp pr)

theorem exponent_range :
    (d:ℝ)+1 ≤ sInf (admissiblePowers d hd) ∧
    sInf (admissiblePowers d hd) ≤ 2*(d:ℝ)*((d:ℝ)-1) := by
  have a := upper_power d hd
  have l : ∀ x ∈ admissiblePowers d hd, (d:ℝ)+1 ≤ x := fun _ => lower_power d hd
  refine ⟨le_csInf ⟨_,a⟩ l,(csInf_le ⟨_,l⟩ a).trans_eq ?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega),Nat.cast_one]

end Ferrers.Article
