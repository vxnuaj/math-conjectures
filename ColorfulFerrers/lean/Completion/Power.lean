import Completion.Layers

/-! The staircase sequence and its vanishing quotient at each lower
power, measured using the minimum edit distance. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Ferrers.Article
open Stab Stab.Layer
variable (m : ℕ) [NeZero m]

abbrev canonical (I : Type) [Fintype I] := Fintype.equivFin I

theorem stair_values (t : ℕ) [NeZero t] :
    let I := Fin (m+1)
    let p := law I (size m t)
    let k := Layer.stairs m t
    let R₀ := uniformRatio k (canonical I)
    0 < H p (family k) ∧ 0 < R₀ ∧ R₀ < 1 ∧
      rho p (family k) = 1 / ((4*(m:ℝ))^(m+1)*t) ∧
      0 < -Real.log R₀ ∧
      -Real.log R₀ ≤ (2/((2*(m:ℝ))^(m+1))^2) / (t:ℝ)^(m+2) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have ht := Nat.pos_of_ne_zero (NeZero.ne t)
  have hn : 2 ≤ size m t :=
    (Nat.le_mul_of_pos_right 2 hm).trans (Nat.le_mul_of_pos_right _ ht)
  obtain ⟨h,p,c,lo,hi⟩ := middle (Layer.stairs m t) (canonical _) (ascending m t) (shallow m t) hn
  have z := c.trans (unit_cost m t)
  rw [z] at lo
  have l : 0 < -Real.log (uniformRatio (Layer.stairs m t) (canonical _)) :=
    lt_of_lt_of_le (by positivity) lo
  have u := (Real.log_neg_iff p).mp (neg_pos.mp l)
  rw [mul_comm 2 (Fintype.card _),pow_mul,cost_exp] at hi
  exact ⟨h,p,u,z,l,hi⟩

def lowerQuotient (a : ℝ) (l : ℕ) :=
  let t := l+1
  let k := Layer.stairs m t
  (-Real.log (uniformRatio k (canonical _))) /
    rho (law _ _) (family k) ^ a

theorem lower_limit (a : ℝ) (ha : a < (m:ℝ)+2) :
    Tendsto (lowerQuotient m a) atTop (𝓝 0) := by
  let b := 2/((2*(m:ℝ))^(m+1))^2
  let u := (4*(m:ℝ))^(m+1)
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hu : 0 < u := by unfold u; positivity
  have lim : Tendsto (fun l : ℕ => ((l+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have L := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp lim).const_mul (b * u^a)
  rw [mul_zero] at L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
    (Eventually.of_forall fun l => ?_) (Eventually.of_forall fun l => ?_)
  · obtain ⟨_,_,_,h,g,_⟩ := stair_values m (l+1)
    unfold lowerQuotient
    dsimp only
    rw [h]
    exact div_nonneg g.le (by positivity)
  obtain ⟨_,_,_,h,_,g⟩ := stair_values m (l+1)
  change -Real.log _ / _ ^ a ≤ _
  rw [h]
  refine le_trans (div_le_div_of_nonneg_right g (by positivity)) ?_
  let t := ((l+1:ℕ):ℝ)
  have ht : 0 < t := by unfold t; positivity
  change (b / t^(m+2)) / (1 / (u*t))^a ≤ b * u^a * t^(-((m:ℝ)+2-a))
  have eq : ((m:ℝ)+2) = ((m+2:ℕ):ℝ) := by simp
  rw [neg_sub,Real.rpow_sub ht,eq,Real.rpow_natCast,Real.div_rpow zero_le_one (by positivity),
    Real.one_rpow,Real.mul_rpow hu.le ht.le,one_div,div_inv_eq_mul]
  exact le_of_eq (by ring)

/-- Theorem 1.4 for each integer d at least two. All alphabets are the
same set of cardinality 2n, with every vertex of weight one. -/
theorem necessary (d : ℕ) (hd : 2 ≤ d) (a c : ℝ) (_ha : 0 < a) (hu : a < (d:ℝ)+1)
    (hc : 0 < c) :
    letI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    ∃ n : ℕ, ∃ _hn : NeZero n, ∃ S : Rel (Layer.V (Fin d) n),
      let p := law (Fin d) n
      let r := R (canonical _) (units _ _) (fun _ _ => one_pos) S
      0 < H p S ∧ 0 < r ∧ r < 1 ∧ -Real.log r < c * rho p S ^ a := by
  cases d with
  | zero => omega
  | succ k =>
    letI : NeZero k := ⟨by omega⟩
    have h : a < (k:ℝ)+2 := by push_cast at hu;linarith
    obtain ⟨l,b⟩ := ((lower_limit k a h).eventually (gt_mem_nhds hc)).exists
    obtain ⟨hh,hp,lt,z,_,_⟩ := stair_values k (l+1)
    have pos : 0 < rho (law _ _) (family (Layer.stairs k (l+1))) := by
      rw [z]; have := Nat.pos_of_ne_zero (NeZero.ne k); positivity
    exact ⟨size k (l+1),inferInstance, family (Layer.stairs k (l+1)),hh,hp,lt,
      (div_lt_iff₀ (Real.rpow_pos_of_pos pos a)).mp b⟩

end Ferrers.Article
