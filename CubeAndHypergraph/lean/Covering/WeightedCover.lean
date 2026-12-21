import Covering.Alteration

/-! A finite weighted transversal bound with distinct hits. -/
noncomputable section
open Finset Real Classical
namespace Covers.Alter
variable {Y : Type} [Fintype Y] [DecidableEq Y] {N Δ t : ℕ} {z : ℝ}

def price (t Δ : ℕ) (z : ℝ) := (√(t:ℝ)+√z)^2 + t*Δ*exp (-z)

lemma optimized (ht : 0 < t) (hz : 0 < z) :
    (1+√z/√(t:ℝ))*((t:ℝ)+z/(√z/√(t:ℝ))) = (√(t:ℝ)+√z)^2 := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have e := sq_sqrt ht'.le
  have a := sq_sqrt hz.le
  have b := sqrt_pos.mpr ht'
  have c := sqrt_pos.mpr hz
  rw [div_div_eq_mul_div]
  generalize √(t:ℝ) = x at e b ⊢
  generalize √z = y at a c ⊢
  rw [← e,← a]
  field_simp

theorem weighted (B : Finset (Finset Y)) (w : Y → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hr : ∀ R ∈ B, R.card = N) (h : ∀ x, degree B x ≤ Δ) (ht : 0 < t) (hu : t ≤ N)
    (hz : 0 < z) :
    ∃ S : Finset Y, (∀ R ∈ B, t ≤ (S ∩ R).card) ∧
      (N:ℝ)*(∑ x ∈ S, w x) ≤ price t Δ z * ∑ x, w x := by
  let p := (√(t:ℝ)+√z)^2/N
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (ht.trans_le hu)
  have ep : p*N = (√(t:ℝ)+√z)^2 := div_mul_cancel₀ _ hn.ne'
  by_cases high : 1 ≤ p
  · refine ⟨univ,fun R hR => by rw [univ_inter,hr R hR]; exact hu,?_⟩
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => hw x)
    apply le_trans (le_mul_of_one_le_left hn.le high)
    rw [ep,price]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨T,hT,hc⟩ := patches B w hw hr h hu
  have hg (R) (hR : R ∈ B) :
      (1+√z/√(t:ℝ))*((t:ℝ)+z/(√z/√(t:ℝ))) ≤ p*R.card := by
    rw [optimized ht hz,hr R hR,ep]
  obtain ⟨s,hs⟩ := sampling B T w hw ⟨show 0 ≤ p by unfold p; positivity,(not_le.mp high).le⟩
    (by positivity : 0 < √z/√(t:ℝ)) hg
  refine ⟨repair B T t s,hits B T hT s,?_⟩
  apply (mul_le_mul_of_nonneg_left hs hn.le).trans
  rw [price,← ep]
  linarith only [mul_le_mul_of_nonneg_left hc (exp_pos (-z)).le]

theorem pullback {I : Type} (V : Finset I) (f : I → Y) (B : Finset (Finset Y))
    (hr : ∀ R ∈ B, R.card = N) (h : ∀ x, degree B x ≤ Δ) (ht : 0 < t) (hu : t ≤ N)
    (hz : 0 < z) :
    ∃ S : Finset Y, (∀ R ∈ B, t ≤ (S ∩ R).card) ∧
      (N:ℝ)*((V.filter fun i => f i ∈ S).card:ℝ) ≤ price t Δ z * V.card := by
  let w := fun y => ((V.filter fun i => f i = y).card:ℝ)
  obtain ⟨S,hs,hc⟩ := weighted B w (fun _ => Nat.cast_nonneg _) hr h ht hu hz
  have he (A : Finset Y) :
      ∑ x ∈ A, w x = ((V.filter fun i => f i ∈ A).card:ℝ) := by
    have h' : ∀ i ∈ V.filter (fun i => f i ∈ A), f i ∈ A :=
      fun i hi => (mem_filter.mp hi).2
    rw [card_eq_sum_card_fiberwise h',Nat.cast_sum]
    apply sum_congr rfl
    intro x hx
    unfold w
    congr 2
    ext i
    simp only [mem_filter]
    grind
  refine ⟨S,hs,?_⟩
  rw [he,he] at hc
  simpa using hc

end Covers.Alter
