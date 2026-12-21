import Covering.FlatSample

/-! The excess in the density bound tends to zero with t alone. -/
noncomputable section
open Real Filter Topology Finset
namespace Polar

def overhead (t : ℕ) : ℝ := allowance t / t

theorem slack_lim : Tendsto slack atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℕ => log (t:ℝ) / √(t:ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, sqrt_eq_rpow] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun t : ℕ => (8:ℝ) / √(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (hlog.const_mul (4/log 2)).add hc
  rw [mul_zero,zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ)))
    h (Eventually.of_forall slack_nn) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hh := log_le_log (show 0 < (2:ℝ)^Nat.clog 2 t by positivity)
    (show (2:ℝ)^Nat.clog 2 t ≤ 2*t by exact_mod_cast (clog_range ht).2)
  rw [log_pow,log_mul (by norm_num) hp.ne'] at hh
  rw [slack,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  field_simp
  linarith

theorem overhead_lim : Tendsto overhead atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℕ => 1+4*slack t) atTop (𝓝 1) := by
    simpa using (slack_lim.const_mul 4).const_add 1
  have h2 : Tendsto (fun t : ℕ => 1+1/(t:ℝ)) atTop (𝓝 1) := by
    have hd : Tendsto (fun t : ℕ => 1/(t:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using hd.const_add 1
  have h := h1.mul h2
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  unfold overhead allowance
  field_simp

variable {X : Type} [Fintype X]
open Classical in
def minimum (H : Finset X → Prop) :=
  if h : ∃ n, ∃ T, H T ∧ T.card = n then Nat.find h else 0

theorem optimal {H : Finset X → Prop} {S : Finset X} (hs : H S) :
    (∃ T, H T ∧ T.card = minimum H) ∧ minimum H ≤ S.card := by
  classical
  have h : ∃ n, ∃ T, H T ∧ T.card = n := ⟨_,_,hs,rfl⟩
  rw [minimum,dif_pos h]
  exact ⟨Nat.find_spec h,Nat.find_min' h ⟨_,hs,rfl⟩⟩

def m (d t : ℕ) := minimum (fun S : Finset (V d) => Cover S t)
def ratio (d t : ℕ) : ℝ := 2^d * m d t / ((t:ℝ)*(points d).card)

variable {d t : ℕ}

lemma transfer_cost {C : Finset (V d)} {u v : ℕ}
    (h : (points d).card * v ≤ u * C.card) (hc : 2*(C.card:ℝ) ≤ allowance t * 2^d) :
    ((2:ℝ)^d+1)*v ≤ u*allowance t := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^d by positivity)
  have hn : ((points d).card:ℝ)*v ≤ (u:ℝ)*C.card := by exact_mod_cast h
  rw [← mul_assoc,← size_cast]
  nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg u)]

theorem ratio_bounds (ht : 0 < t) (hu : t ≤ 2^d) :
    1 ≤ ratio d t ∧ ratio d t ≤ overhead t := by
  obtain ⟨S,hs,hc⟩ := multiple ht hu
  obtain ⟨⟨T,ht',he⟩,hm⟩ := optimal (H := fun T => Cover T t) hs
  change T.card = m d t at he
  change m d t ≤ S.card at hm
  have hP : (0:ℝ) < (points d).card := Nat.cast_pos.mpr (card_pos.mpr ⟨0,in_points⟩)
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  rw [ratio,le_div_iff₀ (by positivity),one_mul,overhead,div_le_div_iff₀
    (by positivity) hp]
  constructor
  · rw [mul_comm (t:ℝ),← he]
    exact_mod_cast count ht'
  have h0 : 0 ≤ allowance t := by
    have := slack_nn t
    unfold allowance; positivity
  have hn := transfer_cost (C := S) (u := (points d).card) (v := S.card)
    le_rfl hc
  have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm : (m d t:ℝ) ≤ S.card)
    (show 0 ≤ (2:ℝ)^d by positivity)
  rw [mul_left_comm (allowance t),mul_comm _ (t:ℝ),mul_comm (allowance t)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith [Nat.cast_nonneg (α := ℝ) S.card]

theorem sharp (d t : ℕ → ℕ)
    (hf : ∀ᶠ i in atTop, t i ≤ 2^(d i)) (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => ratio (d i) (t i)) atTop (𝓝 1) := by
  have h := (ht.eventually_ge_atTop 1).and hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (overhead_lim.comp ht) (h.mono fun _ hh => (ratio_bounds hh.1 hh.2).1)
      (h.mono fun _ hh => (ratio_bounds hh.1 hh.2).2)

end Polar
