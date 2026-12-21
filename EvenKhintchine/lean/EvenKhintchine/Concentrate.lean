import EvenKhintchine.Obstruction

noncomputable section
namespace EK.Transition.Failures.Limits
open Real Set Filter Topology
variable {s : Failures} (t : s.Limits)

theorem Ht : Tendsto (fun i => (s.X i).H (s.p i)) s.L (𝓝 (t.D*A t.r)) := by
  obtain ⟨B,hB⟩ := s.w_bounded
  exact by_error (t.qt.mul (A_limit s.closed t.pt t.range)) (central_limit s.long_n s.closed hB)

theorem base_t : Tendsto s.base s.L (𝓝 (A t.r)) := by
  have h := drop_score_limit s.long s.even (by decide : 1 ≤ 2) s.closed
  simp only [Nat.cast_one,one_mul] at h
  exact by_error (A_limit s.closed t.pt t.range) h

theorem D_le : t.D ≤ 1 := by
  obtain ⟨e,he,hl⟩ := s.coarse_lower
  have hh := le_of_tendsto_of_tendsto (t.Ht.sub he) (t.base_t.add s.G_small)
    (hl.mono fun i h => h.trans (s.pad_le i))
  exact le_of_mul_le_mul_right (by linarith only [hh] : t.D*A t.r ≤ 1*A t.r) (A_pos t.range)

def low (s : Failures) (i : ℕ) :=
  area*(s.K i/48) + (s.Y i-area*moving (s.X i).d (s.p i))

theorem low_t : Tendsto (low s) s.L (𝓝 (area*(t.W/48))) := by
  have h := ((t.kt.div_const 48).const_mul area).add s.Y_approx
  rw [add_zero] at h
  exact h

theorem finite {b : ℝ} (hb : 1 ≤ b) (hl : Tendsto s.lam s.L (𝓝 b)) :
    t.r = 3 ∧ t.D + b/2*t.W ≤ 1 ∧ t.D + b/2*t.W ≤ b/2 := by
  have h3 : t.r = 3 := tendsto_nhds_unique t.pt (rate_finite s.long_n hb hl)
  have h := jump_limit s.long_n s.odd s.closed (h3 ▸ t.pt)
  have ht := t.Ht.add (hl.mul t.low_t)
  have h1 := le_of_tendsto_of_tendsto ht (t.base_t.add s.G_small) (by
    filter_upwards [s.Y_lower] with i hi
    have hh := s.pad_le i
    rw [s.score_eq] at hh
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi
      (zero_le_one.trans (s.lam_one i)))).trans hh)
  have h2 := le_of_tendsto_of_tendsto ht ((hl.mul h).add s.F_small) (by
    filter_upwards [s.Y_lower] with i hi
    have hh := s.diag_le i
    rw [s.score_eq] at hh
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi
      (zero_le_one.trans (s.lam_one i)))).trans hh)
  rw [h3,A3] at h1 h2
  refine ⟨h3,le_of_mul_le_mul_right ?_ area_pos,le_of_mul_le_mul_right ?_ area_pos⟩
  · linarith only [h1]
  · linarith only [h2]

theorem infinite (hl : Tendsto s.lam s.L atTop) : t.W = 0 := by
  have hu := ((t.base_t.add s.G_small).sub t.Ht).div_atTop hl
  have hh := le_of_tendsto_of_tendsto t.low_t hu (by
    filter_upwards [s.Y_lower] with i hi
    have h := s.pad_le i
    rw [s.score_eq] at h
    apply hi.trans
    rw [le_div_iff₀ (zero_lt_one.trans_le (s.lam_one i))]
    linarith only [h])
  have h := t.wpos
  by_contra he
  exact (mul_pos area_pos (div_pos (lt_of_le_of_ne h (Ne.symm he)) (by norm_num))).not_ge hh

theorem near_cases (h : t.D+t.W ≤ 1) :
    (Tendsto (fun i => (s.X i).w) s.L (𝓝 0) ∧ 1 ≤ t.W) ∨
    (1 ≤ t.D ∧ ∃ j : ∀ i, Fin (s.m i+1),
      Tendsto (fun i => ((s.x i).near (j i)).w) s.L (𝓝 0)) := by
  choose j hj using fun i => localized_shape (offset (s.x i).v) (s.x i).admissible
    (show (0:ℝ) ≤ 1 by norm_num)
  let w := fun i => (s.X i).w
  let d := fun i => (s.x i).Jcost (j i)
  have hm (i) : min (w i) (d i) ≤ 4*(s.Q i+s.K i-1) := by
    have hh := (hj i).2
    rw [min_self,one_mul,one_mul,← Config.full_C,← Config.full_w] at hh
    change 1 + min (w i) (d i)/4 ≤ s.Q i + s.K i at hh
    linarith only [hh]
  have hn (i) : 0 ≤ min (w i) (d i) :=
    le_min (s.X i).w_nn ((s.x i).J_nn (j i))
  have h1 := ((t.qt.add t.kt).sub_const 1).const_mul 4
  have he := ge_of_tendsto' h1 (fun i => (hn i).trans (hm i))
  rw [show 4*(t.D+t.W-1)=0 by linarith only [h,he]] at h1
  have ht : Tendsto (fun i => min (w i) (d i)) s.L (𝓝 0) := squeeze_zero hn hm h1
  have hd : ∀ᶠ i in (s.U : Filter ℕ), w i ≤ d i ∨ d i ≤ w i :=
    Eventually.of_forall fun _ => le_total ..
  rcases Ultrafilter.eventually_or.mp hd with hl|hl
  · have hw : Tendsto w s.L (𝓝 0) := ht.congr' (hl.mono fun _ hi => min_eq_left hi)
    have ha := ((hw.const_sub 1).pow 2)
    have he' := le_of_tendsto_of_tendsto ha t.kt (by
      filter_upwards [hw.eventually_le_const zero_lt_one] with i hi
      have hh : mass (offset (s.x i).v) ≤ 1 := by rwa [← Config.full_w]
      have h' := wave_lower _ hh
      rwa [← Config.full_w] at h')
    exact .inl ⟨hw,by simpa using he'⟩
  have hd' : Tendsto d s.L (𝓝 0) := ht.congr' (hl.mono fun _ hi => min_eq_right hi)
  have hw : Tendsto w s.L (𝓝 1) := by
    have hh := hd'.add (hd'.sqrt.const_mul 2)
    simp only [sqrt_zero,mul_zero,zero_add] at hh
    exact by_error tendsto_const_nhds
      (negligible (Eventually.of_forall fun i => (s.x i).J_small (j i)) hh)
  refine .inr ⟨le_of_tendsto_of_tendsto' hw t.qt (fun i => (s.x i).wC),j,?_⟩
  have hh := (hd'.const_mul 2).add ((tendsto_natCast_atTop_atTop.comp s.long_n).const_div_atTop 2)
  rw [mul_zero,zero_add] at hh
  exact squeeze_zero (fun i => ((s.x i).near (j i)).w_nn) (fun i => (s.x i).near_w (j i)) hh
end EK.Transition.Failures.Limits
