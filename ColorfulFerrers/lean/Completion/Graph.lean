import Completion.ChainGraph

/-! Normalizations for arbitrary labeled bipartite graphs. -/
noncomputable section
open Finset Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The quotient of the two sides of the graph polynomial inequality. -/
def weightedRatio (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :=
  (∑ a, x a) * (∑ b, y b) * poly x y E / volume x y E

/-- The ordinary Ferrers ratio. We invoke the division only for a live graph. -/
def ferrersRatio (E : Finset (A × B)) : ℝ :=
  (Fintype.card A : ℝ) * Fintype.card B * count E /
    ((∏ a, ((graph E).degree (inl a) : ℝ)) * ∏ b, ((graph E).degree (inr b) : ℝ))

theorem weighted_one (E : Finset (A × B)) :
    weightedRatio (fun _ => 1) (fun _ => 1) E = ferrersRatio E := by
  simp [weightedRatio,ferrersRatio,poly_one,volume,left_one,right_one]

omit [DecidableEq A] [DecidableEq B] in
theorem disconnected {E : Finset (A × B)} (h : ¬ (graph E).Connected) :
    ferrersRatio E = 0 := by simp [ferrersRatio,count_zero h]

variable [Nonempty A] [Nonempty B]
variable {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)

theorem complete_count :
    count (univ : Finset (A × B)) =
      Fintype.card A ^ (Fintype.card B - 1) * Fintype.card B ^ (Fintype.card A - 1) := by
  have e := mass_one (univ : Finset (A × B))
  rw [omitted_univ,Enumeration.bipartite_mass] at e
  exact_mod_cast e.symm

include hx hy in
theorem complete_poly :
    poly x y univ =
      (∑ a, x a) ^ (Fintype.card B - 1) * (∑ b, y b) ^ (Fintype.card A - 1) := by
  have h := mass_eq x y univ
  rw [omitted_univ,Enumeration.weighted_bipartite _ _ (weight_pos hx hy),treeSum_poly] at h
  exact mul_left_cancel₀
    (mul_pos (prod_pos fun a _ => hx a) (prod_pos fun b _ => hy b)).ne' h.symm

include hx hy in
theorem graph_quotient (E : Finset (A × B)) :
    ratio (weight x y) (omitted E) =
      poly x y E /
        ((∑ a, x a)^(Fintype.card B - 1) * (∑ b, y b)^(Fintype.card A - 1)) := by
  rw [ratio,mass_eq,treeSum_poly,Enumeration.weighted_bipartite _ _ (weight_pos hx hy)]
  exact mul_div_mul_left _ _
    (mul_pos (prod_pos fun a _ => hx a) (prod_pos fun b _ => hy b)).ne'

theorem graph_normalization (o : Point (Label A B)) (E : Finset (A × B)) :
    ratio (weight x y) (omitted E) /
      density (normal (weight x y) (weight_pos hx hy)) o univ (omitted E) =
      weightedRatio x y E := by
  rw [graph_quotient hx hy,graph_density hx hy,weightedRatio]
  have ha := total_pos hx
  have hb := total_pos hy
  have e (C : Type) [Fintype C] [Nonempty C] (z : ℝ) :
      z ^ Fintype.card C = z ^ (Fintype.card C - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  rw [e B (∑ a, x a), e A (∑ b, y b), div_div_div_comm,div_div_eq_mul_div]
  field_simp

include hx hy in
/-- Both inequalities and the equality test include the cases with isolates. -/
theorem graph_ferrers (E : Finset (A × B)) :
    (∑ a, x a) * (∑ b, y b) * poly x y E ≤ volume x y E ∧
    ((∑ a, x a) * (∑ b, y b) * poly x y E = volume x y E ↔ ¬Live E ∨ NestedRows E) := by
  let o : Point (Label A B) := points A B (Classical.arbitrary A,Classical.arbitrary B)
  have h := colorful_ferrers (weight x y) (weight_pos hx hy) o (omitted E)
  unfold Claim at h
  dsimp only at h
  rw [ample_iff_nested,graph_density hx hy,graph_quotient hx hy] at h
  set U := ∑ a, x a
  set V := ∑ b, y b
  have ha : 0 < U := total_pos hx
  have hb : 0 < V := total_pos hy
  set D := U^(Fintype.card B - 1) * V^(Fintype.card A - 1)
  have hd : 0 < D := by unfold D; positivity
  have e : U^Fintype.card B * V^Fintype.card A = (U*V)*D := by
    unfold D
    rw [mul_mul_mul_comm U V,← pow_succ',← pow_succ',
      Nat.sub_add_cancel Fintype.card_pos,Nat.sub_add_cancel Fintype.card_pos]
  rw [e,← div_div (volume x y E),div_le_div_iff_of_pos_right hd,div_left_inj' hd.ne',
    le_div_iff₀ (mul_pos ha hb),eq_div_iff (mul_pos ha hb).ne',
    div_eq_zero_iff,div_eq_zero_iff,or_iff_left hd.ne',or_iff_left (mul_pos ha hb).ne',
    mul_comm (poly x y E)] at h
  rw [← volume_pos hx hy,not_lt,show volume x y E ≤ 0 ↔ volume x y E = 0 from ⟨fun h => le_antisymm h (volume_nn hx hy E),Eq.le⟩]
  exact h

theorem unit_density (o : Point (Label A B)) (E : Finset (A × B)) :
    density (normal (weight (fun _ => 1) (fun _ => 1)) (weight_pos (fun _ => one_pos)
      (fun _ => one_pos))) o univ (omitted E) =
      (∏ a, ((graph E).degree (inl a) : ℝ) / Fintype.card B) *
      ∏ b, ((graph E).degree (inr b) : ℝ) / Fintype.card A := by
  rw [degree_factors (fun _ => one_pos) (fun _ => one_pos)]
  simp [left_one,right_one]

theorem unit_normalization (o : Point (Label A B)) (E : Finset (A × B)) :
    (count E : ℝ) /
      ((Fintype.card A : ℝ)^(Fintype.card B - 1) * (Fintype.card B : ℝ)^(Fintype.card A - 1)) /
      density (normal (weight (fun _ => 1) (fun _ => 1))
        (weight_pos (fun _ => one_pos) (fun _ => one_pos))) o univ (omitted E) =
      ferrersRatio E := by
  simpa [graph_quotient (fun (_ : A) => one_pos) (fun (_ : B) => one_pos),poly_one,
    weighted_one] using
      graph_normalization (fun (_ : A) => one_pos) (fun (_ : B) => one_pos) o E

theorem ordinary_ferrers (E : Finset (A × B)) :
    let L := Fintype.card A * Fintype.card B * count E
    let D := (∏ a, (graph E).degree (inl a)) * ∏ b, (graph E).degree (inr b)
    L ≤ D ∧ (L = D ↔ ¬Live E ∨ NestedRows E) := by
  have h := graph_ferrers (fun (_ : A) => one_pos) (fun (_ : B) => one_pos) E
  simp [poly_one,volume,left_one,right_one] at h
  dsimp only
  exact_mod_cast h

end Ferrers.Bipartite
