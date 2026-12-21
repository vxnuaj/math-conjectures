import EvenKhintchine.RootApply
import EvenKhintchine.Even

noncomputable section
namespace EK.SqrtChord
open Finset Real Topology Filter
variable {m : ℕ} {a : Fin (m+1) → ℝ} {p : ℝ}

theorem boundary (hm : 6 ≤ m) (ha : ∑ i,a i^2 = 1) (hs : ∑ i,|a i| = √(m:ℝ)) :
    ∀ i, 7/4 ≤ loc (m+1) (a i) := by
  intro i
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  rw [loc]
  split_ifs with hi
  · push_cast;linarith
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun j => |a (i.succAbove j)|) (fun _ => (1:ℝ))
  rw [Fin.sum_univ_succAbove _ i] at hs ha
  simp only [mul_one,one_pow,sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    eq_sub_iff_add_eq' |>.mpr hs,eq_sub_iff_add_eq' |>.mpr ha] at h1
  have hh : (↑m+1)*|a i| ≤ 2*√(m:ℝ) := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hi)
    rw [mul_assoc,← sq,sq_abs]
    rw [sub_sq,sq_abs,sq_sqrt (Nat.cast_nonneg _)] at h1
    linarith only [h1]
  have hr : 3/4*((m:ℝ)+1) ≥ 2*√(m:ℝ) := by
    have h2 := sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)
    nlinarith only [hm',h2,sq_nonneg (√(m:ℝ)-2)]
  have h2 : |a i| ≤ 3/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1 by positivity)
    linarith only [hr,hh]
  rw [le_inv_comm₀ (by norm_num) (sq_pos_of_ne_zero hi)]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3
  linarith

private theorem maximum_low (ha : ∑ i,a i^2 = 1) (hs : ∑ i,|a i| ≤ √(m:ℝ))
    (hp : 2 < p) : ∃ b : Fin (m+1) → ℝ, (∑ i,b i^2 = 1) ∧ (∑ i,|b i| ≤ √(m:ℝ)) ∧
    objective p a ≤ objective p b ∧
    ∀ c : Fin (m+1) → ℝ, ∑ i,c i^2=1 → ∑ i,|c i| ≤ √(m:ℝ) → objective p c ≤ objective p b := by
  let S := {b : Fin (m+1) → ℝ | (∑ i,b i^2 = 1) ∧ (∑ i,|b i| ≤ √(m:ℝ))}
  have hc : IsCompact S := by
    apply (isCompact_Icc (a := fun _ : Fin (m+1) => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset
    · have h1 : Continuous (fun b : Fin (m+1) → ℝ => ∑ i,b i^2) := by fun_prop
      have h2 : Continuous (fun b : Fin (m+1) → ℝ => ∑ i,|b i|) := by fun_prop
      exact (isClosed_eq h1 (continuous_const (y:=(1:ℝ)))).inter
        (isClosed_le h2 (continuous_const (y:=√(m:ℝ))))
    intro b hb
    have h (i) : b i ^ 2 ≤ 1 :=
      (single_le_sum (f:= fun j => b j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq hb.1
    exact ⟨fun i => by change -1 ≤ b i; nlinarith [h i],
      fun i => by change b i ≤ 1; nlinarith [h i]⟩
  have hf : Continuous (objective p (n:=m+1)) := by
    have hp' : 0 ≤ p := by linarith
    unfold objective moment value fourth
    fun_prop (disch := first | positivity | right; exact hp')
  obtain ⟨b,hb,hu⟩ := hc.exists_isMaxOn ⟨a,ha,hs⟩ hf.continuousOn
  exact ⟨b,hb.1,hb.2,hu ⟨ha,hs⟩,fun _ h1 h2 => hu ⟨h1,h2⟩⟩

theorem low_fourth (hm : 6 ≤ m) (he : Even m)
    (ha : ∑ i,a i^2 = 1) (hs : ∑ i,|a i| ≤ √(m:ℝ)) (hp : 2 < p) (hq : p < 3) :
    moment a p + (p-2)/10000*(fourth a - 1/(m:ℝ)) ≤ moment (flat m) p := by
  suffices objective p a ≤ moment (flat m) p + eta p*(1/(m:ℝ)) by
    unfold objective eta at this; linarith only [this]
  obtain ⟨b,hb,hl,hu,hw⟩ := maximum_low ha hs hp
  apply hu.trans
  by_contra! hn
  have hg : ∀ i, 7/4 ≤ loc (m+1) (b i) := by
    rcases hl.eq_or_lt with h|h
    · exact boundary hm hb h
    have hbench : bench p ≤ objective p b := by
      obtain ⟨d,hd⟩ := maximum (by omega : 0 < m) hp
      have hs1 := stability hm he hp hq d hd.1
      rw [fourth_defect (by omega) d hd.1] at hs1
      have ht := test_lower (by omega) hp d hd
      unfold objective eta at *
      linarith only [hn,ht,hs1]
    have hnear : ∀ᶠ c in 𝓝 b, ∑ i,c i^2 = 1 → objective p c ≤ objective p b := by
      have hcont : Continuous (fun c : Fin (m+1) → ℝ => ∑ i,|c i|) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h] with c hc
      exact fun h' => hw c h' hc.le
    intro i
    rw [loc]
    split_ifs with hi
    · have h1 : (6:ℝ) ≤ m := by exact_mod_cast hm
      push_cast;linarith
    exact stationary_cutoff hp hq (envelope hp hq) b hb hbench hnear i hi
  exact hn.not_ge (good hm he (by omega) b hb hl hg hp hq)
end EK.SqrtChord
