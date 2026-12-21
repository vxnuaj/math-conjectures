import EvenKhintchine.Candidates

noncomputable section
namespace EK.Transition
open Real Filter Topology Set

theorem Hbase_positive :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop, ∀ p ∈ Icc (2:ℝ) 3, b ≤ Hbase (lengthE k) p := by
  obtain ⟨b,hb,h⟩ := A_minimum
  refine ⟨b/2,by positivity,?_⟩
  have hlim := (tendsto_natCast_atTop_atTop.comp lengthE_top).const_div_atTop (4000*major)
  filter_upwards [hlim.eventually_le_const (show 0 < b/2 by positivity),
    lengthE_top.eventually (eventually_ge_atTop 4096)] with k hk hn p hp
  change 4000*major/(lengthE k:ℝ) ≤ b/2 at hk
  have hh := drop_error hn (by decide : 1 ≤ 2) hp
  rw [Nat.cast_one,one_mul] at hh
  unfold Hbase
  linarith only [(abs_le.mp hh).1,h p hp,hk]

theorem Tbase_positive :
    ∀ᶠ k in atTop, ∀ p ∈ Icc (2:ℝ) 3, floorJump/2 ≤ Tbase (lengthE k) p := by
  have hh := jump_lower lengthO_top (Eventually.of_forall odd_O)
  have hl := (tendsto_natCast_atTop_atTop.comp lengthO_top).const_div_atTop delConst
  have hf := floorJump_pos
  filter_upwards [hl.eventually_le_const (show 0 < floorJump/2 by positivity),hh,
    lengthE_top.eventually (eventually_ge_atTop 32)] with k hk h hn p hp
  change delConst/(lengthO k:ℝ) ≤ floorJump/2 at hk
  let a := dropped (lengthE k) 1
  have he : a.excess 0 p ≤ floorJump/2 :=
    ((le_abs_self _).trans (dropped_tail hn (even_E k) (by decide : 1 ≤ 2) hp)).trans hk
  rw [a.tail_abs hp.1] at he
  change floorJump/2 ≤ -a.tail 0 p
  change jumpRay (lengthO k) p + a.tail 0 p ≤ _ at he
  linarith only [h p hp,he]

theorem Hbase_three : Tendsto (fun k => Hbase (lengthE k) 3) atTop (𝓝 (area/24)) := by
  rw [← A3]
  apply by_error (tendsto_const_nhds (x:=A 3))
  have h := drop_H_limit lengthE_top (by decide : 1 ≤ 2) (r:=fun _ => 3)
    (Eventually.of_forall fun _ => by norm_num)
  simpa only [Hbase,Nat.cast_one,one_mul] using h

theorem Tbase_three : Tendsto (fun k => Tbase (lengthE k) 3) atTop (𝓝 (area/48)) := by
  have hp : ∀ᶠ _ : ℕ in atTop, (3:ℝ) ∈ Icc (2:ℝ) 3 := Eventually.of_forall fun _ => by norm_num
  have h := jump_limit (r:=fun _ => 3) lengthO_top (Eventually.of_forall odd_O) hp tendsto_const_nhds
  have ht := drop_tail_limit (r:=fun _ => 3) lengthE_top
    (Eventually.of_forall even_E) (by decide : 1 ≤ 2) hp
  simp only [rate,sub_self,rpow_zero,one_mul] at ht
  have hs := h.sub ht
  rw [sub_zero] at hs
  apply hs.congr'
  exact Eventually.of_forall fun k => by
    dsimp only
    rw [Pattern.tail_abs _ (by norm_num : (2:ℝ) ≤ 3),Tbase,lengthO]
    ring

theorem ratio_limit : Tendsto (fun k => ratio k 3) atTop (𝓝 (log 2)) := by
  have h := area_pos
  have h1 : 0 < area/24 := by positivity
  have h2 : 0 < area/48 := by positivity
  have he : log 2 = log (area/24) - log (area/48) := by
    rw [← log_div h1.ne' h2.ne',show area/24/(area/48)=2 by field_simp;ring]
  rw [he]
  exact (Hbase_three.log h1.ne').sub (Tbase_three.log h2.ne')

theorem ratio_bounds : ∃ B : ℝ, ∀ᶠ k in atTop, RatioBound k (ratio k) B := by
  obtain ⟨b,hb,h⟩ := Hbase_positive
  have ht : 0 < floorJump/2 := by linarith [floorJump_pos]
  let B := 8000*major/b + 2*budget/(floorJump/2)
  refine ⟨B,?_⟩
  filter_upwards [h,Tbase_positive,lengthE_top.eventually (eventually_ge_atTop 4096)]
    with k hk h' hn
  have h1 := (Hbase_lip hn).log hb hk
  have h2 := (Tbase_lip hn).log ht h'
  have hl : Lip (ratio k) B := by
    intro p hp q hq
    rw [ratio,ratio,sub_sub_sub_comm]
    unfold B
    exact (abs_sub _ _).trans (by linarith only [h1 p hp q hq,h2 p hp q hq])
  refine ⟨hl.cont,fun p hp q hq hpq => ?_,fun p hp => ?_⟩
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hpq)] using hl q hq p hp
  · exact agrees_ratio hn hp (hb.trans_le (hk p ⟨hp.1,hp.2.le⟩))
      (ht.trans_le (h' p ⟨hp.1,hp.2.le⟩))
/-- Unique crossing and strict entropy separation for all sufficiently large odd lengths. -/
theorem phase_transition :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 3) ∧
      Tendsto (fun k => (3-q k)*log ((2*k+3:ℕ):ℝ)) atTop (𝓝 (2*log 2)) ∧
      ∀ᶠ k in atTop, Crossing (2*k+2) (q k) ∧
        entropy (flat (2*k+3)) < entropy (flat (2*k+2)) ∧
        (3-q k)*level k = 2*ratio k (q k) := by
  obtain ⟨B,hB⟩ := ratio_bounds
  exact roots_of_estimates ratio B ratio_limit hB

end EK.Transition
