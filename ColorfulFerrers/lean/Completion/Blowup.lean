import Completion.Ordinary
import Bipartite.Replication

/-! The same quotient and the same checkerboard density after integer
replication. All clone multiplicities are literal numbers of vertices. -/
noncomputable section
open Finset Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (r : A → ℕ) (s : B → ℕ) (E : Finset (A × B))

abbrev natWeights (r : A → ℕ) (a : A) := (r a : ℝ)

omit [DecidableEq A] in
theorem clone_card : (Fintype.card (Clones r) : ℝ) = ∑ a, natWeights r a := by
  simp [Clones,Fintype.card_sigma,natWeights]

omit [DecidableEq A] in
theorem sum_clones (g : A → ℝ) :
    (∑ i : Clones r, g i.1) = ∑ a, natWeights r a * g a := by
  simp [Clones,Fintype.sum_sigma,natWeights]

theorem live_blowup (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b)
    (h : Live E) : Live (replicate r s E) := by
  rw [live_iff] at h ⊢
  constructor
  · intro i
    obtain ⟨b,hb⟩ := h.1 i.1
    exact ⟨⟨b,⟨0,hs b⟩⟩,mem_replicate.mpr hb⟩
  intro j
  obtain ⟨a,ha⟩ := h.2 j.1
  exact ⟨⟨a,⟨0,hr a⟩⟩,mem_replicate.mpr ha⟩

theorem crossing_blown (j k : Clones s) :
    ((exclusiveRows (replicate r s E) j k).card : ℝ) =
      ∑ a ∈ exclusiveRows E j.1 k.1, natWeights r a := by
  simp only [exclusiveRows,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,mem_replicate,sum_filter]
  have h := sum_clones r (fun a => if (a,j.1) ∉ E ∧ (a,k.1) ∈ E then (1:ℝ) else 0)
  refine Eq.trans ?_ (Eq.trans h ?_) <;> refine sum_congr rfl fun i _ => ?_ <;>
    split_ifs <;> simp

theorem replicate_mass :
    (checkerboards (replicate r s E) : ℝ) = checkMass (natWeights r) (natWeights s) E := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← checkMass_one,twice,twice]
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,crossing_blown]
  let g (b d : B) := (∑ a ∈ exclusiveRows E b d, natWeights r a) *
    ∑ a ∈ exclusiveRows E d b, natWeights r a
  change (∑ j : Clones s, ∑ k : Clones s, g j.1 k.1) = _
  rw [sum_clones s (fun b => ∑ k : Clones s, g b k.1)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_clones s (g b),mul_sum]
  exact sum_congr rfl (fun d _ => (mul_assoc _ _ _).symm)

theorem fraction_blowup :
    fraction (replicate r s E) = checkDensity (natWeights r) (natWeights s) E := by
  rw [fraction,clone_card,clone_card,replicate_mass,checkDensity]

theorem product_neighbors (x : A → ℝ) (y : B → ℝ) :
    volume x y E = ∏ v, neighborMass x y E v := by
  rw [Fintype.prod_sum_type]
  rfl

theorem volume_blowup (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b) :
    volume (fun _ => 1) (fun _ => 1) (replicate r s E) =
      volume (natWeights r) (natWeights s) E *
        ((∏ a, leftMass (natWeights s) E a ^ (r a - 1)) *
          ∏ b, rightMass (natWeights r) E b ^ (s b - 1)) := by
  rw [product_neighbors]
  simp_rw [neighbor_replicate]
  rw [clone_prod,Fintype.prod_sum_type]
  change (∏ a, leftMass (natWeights s) E a ^ r a) * (∏ b, rightMass (natWeights r) E b ^ s b) = _
  rw [volume,mul_mul_mul_comm (∏ a, leftMass _ _ a),← prod_mul_distrib,← prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · exact prod_congr rfl fun a _ => by rw [← pow_succ',Nat.sub_add_cancel (hr a)]
  exact prod_congr rfl fun b _ => by rw [← pow_succ',Nat.sub_add_cancel (hs b)]

variable [Nonempty A] [Nonempty B]

theorem ratio_blowup (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b) (h : Live E) :
    ferrersRatio (replicate r s E) = weightedRatio (natWeights r) (natWeights s) E := by
  have pos := (volume_pos (fun _ => one_pos) (fun _ => one_pos) _).mpr
    (live_blowup r s E hr hs h)
  rw [volume_blowup r s E hr hs] at pos
  rw [← weighted_one,weightedRatio,poly_one,volume_blowup r s E hr hs,
    replication r s E hr hs,sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one,clone_card,clone_card,← mul_assoc]
  exact mul_div_mul_right _ _ (mul_ne_zero_iff.mp pos.ne').2

theorem integral_deficit (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b) (h : Live E) :
    weightedRatio (natWeights r) (natWeights s) E ≤
      Real.exp (-checkDensity (natWeights r) (natWeights s) E) := by
  haveI : Nonempty (Clones r) := ⟨⟨Classical.arbitrary A,⟨0,hr _⟩⟩⟩
  haveI : Nonempty (Clones s) := ⟨⟨Classical.arbitrary B,⟨0,hs _⟩⟩⟩
  rw [← ratio_blowup r s E hr hs h,← fraction_blowup]
  exact count_deficit _ (live_blowup r s E hr hs h)

end Ferrers.Bipartite
