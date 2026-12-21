import Covering.IntegerGap
/-! When the maximizing profile is flat, a bounded displacement can prevent
counting even when the elementary cap gives no loss. -/
open Finset Real Filter Topology
noncomputable section
namespace Covers.Product
open Classical Lower Chart
variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J]
    (G : J → Finset W)

lemma flat_profile (hz : sMinus G = 0) :
    ∃ (g : W → W) (m h : ℕ), proper G g ∧ balanced (edges G g) m ∧
      Fintype.card J = h*m ∧ peak G = log m := by
  obtain ⟨g,hg,_,he⟩ := (minus_zero G).mp hz
  let i := Classical.arbitrary J
  let f := edges G g
  let m := (Cap.fiber f (f i)).card
  have eq : peak G = log m := (he i).symm
  have hb : balanced f m := by
    intro j
    rw [count_eq]
    change (Cap.fiber f (f j)).card = m
    have h : log (Cap.fiber f (f j)).card = log m := (he j).trans eq
    have h' : ((Cap.fiber f (f j)).card : ℝ) = m := by
      simpa only [exp_log (by exact_mod_cast pos_fiber f j : (0:ℝ) < (Cap.fiber f (f j)).card),
        exp_log (by exact_mod_cast pos_fiber f i : (0:ℝ) < m)] using congrArg exp h
    exact_mod_cast h'
  exact ⟨g,m,_,hg,hb,Chart.size hb,eq⟩

variable (inj : Function.Injective G) {r : ℕ} (rank : ∀ j, (G j).card = r)
  (g : W → W) (hg : proper G g) {m h : ℕ} (hb : balanced (edges G g) m)
include inj rank hg hb

lemma full_image (size : Fintype.card J = 1*m) (d t : ℕ)
    (ht : 0 < t) (ht' : t ≤ Fintype.card J^d) :
    delta (factors G d) (d*r) t = 1 := by
  have hr : r ≤ Fintype.card W :=
    (rank (Classical.arbitrary J)).symm.le.trans (card_le_univ _)
  have b := integer_bound G inj rank g hg hb size le_rfl hr (Nat.zero_le d) ht ht'
  have lb : 1 ≤ delta (factors G d) (d*r) t := by
    simp only [pow_zero,one_pow,mul_one,Nat.cast_one,one_mul] at b
    exact le_trans (by exact_mod_cast (show 1 ≤ roundUp (roundUp t (m^d)) 1 from Nat.succ_pos _)) b
  exact le_antisymm (density_one ..) lb

variable (t : ℕ → ℕ) (ht : ∀ d, 0 < d → 1 ≤ t d ∧ t d ≤ Fintype.card J^d)
include ht

theorem balanced_necessary (sz : Fintype.card J = h*m) (hh : 1 < h)
    (hc : Tendsto (relative G r t) atTop (𝓝 1)) :
    Tendsto (fun d => (t d:ℝ)/(m:ℝ)^d) atTop atTop := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_eq sz)
  obtain ⟨n,hn,hr,cp⟩ := chosen_multiple (r := r) (Nat.zero_lt_of_lt hh) (Fintype.card W)
  have bp := Nat.choose_pos hr
  rw [tendsto_atTop]
  intro a
  have h1 : (1:ℝ) < h := by exact_mod_cast hh
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (a+1) h1
  have pos : 1 < 1+1/((n.choose r:ℝ)^k*h^k) := lt_add_of_pos_right _ (by positivity)
  filter_upwards [hc.eventually (gt_mem_nhds pos),eventually_ge_atTop k,eventually_gt_atTop 0]
    with d hd kd pd
  have lt : (h^k-1)*m^d < t d := lt_of_not_ge fun hs => not_lt_of_ge
    (integer_gap G inj rank g hg hb sz hn hr kd cp (ht d pd).1 (ht d pd).2 hs) hd
  have lt' : ((h:ℝ)^k-1)*m^d < t d := by
    have q : 1 ≤ h^k := Nat.one_le_pow _ _ (by omega)
    have b : (((h^k-1:ℕ):ℝ))*((m:ℝ)^d) < t d := by exact_mod_cast lt
    rwa [Nat.cast_sub q,Nat.cast_pow,Nat.cast_one] at b
  exact le_trans (by linarith : a ≤ (h:ℝ)^k - 1)
    ((lt_div_iff₀ (by positivity)).mpr lt').le

omit hg hb in
theorem flat_necessary (hz : sMinus G = 0) (less : peak G < log (Fintype.card J))
    (hc : Tendsto (relative G r t) atTop (𝓝 1)) :
    Tendsto (gapLog G t) atTop atTop := by
  obtain ⟨w,M,H,hw,bw,sz,eq⟩ := flat_profile G hz
  have hh : 1 < H := by
    have : 0 < H := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_eq sz)
    by_contra! h'
    rw [eq,sz,show H = 1 by omega,one_mul] at less
    exact lt_irrefl _ less
  have hm : 0 < M := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_eq sz)
  have h1 := tendsto_log_atTop.comp (balanced_necessary G inj rank w hw bw t ht sz hh hc)
  apply h1.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have p : 0 < t d := (ht d hd).1
  simp only [Function.comp_apply,gapLog,eq,log_div (by positivity : (t d:ℝ) ≠ 0)
    (by positivity : (M:ℝ)^d ≠ 0),log_pow]

omit hg hb in
theorem full_iff (hz : sMinus G = 0) (full : peak G = log (Fintype.card J)) :
    Tendsto (relative G r t) atTop (𝓝 1) ↔
      Tendsto (fun d => (t d:ℝ)/(Fintype.card J:ℝ)^d) atTop (𝓝 1) := by
  obtain ⟨w,M,H,hw,bw,sz,eq⟩ := flat_profile G hz
  have hm : 0 < M := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_eq sz)
  have a : Fintype.card J = M := by
    have h' := congrArg exp (full.symm.trans eq)
    rw [exp_log (by positivity),exp_log (by positivity)] at h'
    exact_mod_cast h'
  have fe : (fun d => (t d:ℝ)/(Fintype.card J:ℝ)^d) =ᶠ[atTop] powerEff G r t := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [powerEff,efficiency,full_image G inj rank w hw bw (by rw [one_mul,a]) d _
      (ht d hd).1 (ht d hd).2,div_one,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [tendsto_congr' fe]
  simpa only [inv_one] using (flip G (r := r) (t := t) one_ne_zero).symm
end Covers.Product
