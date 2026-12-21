import EvenKhintchine.Delete

noncomputable section
namespace EK.Transition
open Real Set Filter Topology
variable {j m : ℕ} {p q : ℝ}

def Lip (g : ℝ → ℝ) (C : ℝ) := ∀ p ∈ Icc (2:ℝ) 3, ∀ q ∈ Icc (2:ℝ) 3,
  |g p-g q| ≤ C * |p-q|

theorem Lip.cont {g : ℝ → ℝ} {C : ℝ} (h : Lip g C) : ContinuousOn g (Icc (2:ℝ) 3) := by
  apply LipschitzOnWith.continuousOn (K:=⟨|C|,abs_nonneg _⟩)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  rw [dist_eq,dist_eq]
  exact (h p hp q hq).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

theorem A_cont : ContinuousOn A (Icc (2:ℝ) 3) :=
  Lip.cont (C:=2*major) (fun _ hp _ hq => A_lip hp hq)

theorem A_abs (hp : p ∈ Icc (2:ℝ) 3) : |A p| ≤ major := by
  rw [← one_mul major];exact front_bound hp (fun _ _ => A0_le _)

theorem A_minimum : ∃ b : ℝ, 0 < b ∧ ∀ p ∈ Icc (2:ℝ) 3, b ≤ A p := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) A_cont
  exact ⟨A x,A_pos hx,fun _ hy => h hy⟩

theorem drop_error (hm : 4096 ≤ m) (hj : j ≤ 2) (hp : p ∈ Icc (2:ℝ) 3) :
    |(dropped m j).H p - (j:ℝ)*A p| ≤ 4000*major/m := by
  obtain ⟨hw,-⟩ := dropped_bounds (by omega : 32 ≤ m) hj
  have hm' : (4096:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (m:ℝ) ≤ (↑(m+j:ℕ):ℝ) := by exact_mod_cast (show m ≤ m+j by omega)
  have hm0 : 0 < (m:ℝ) := by linarith
  have hh := (dropped m j).H_error (show (1:ℝ) ≤ 3 by norm_num) (by linarith) (by linarith) hp
  have he : 12*(3:ℝ)^4*(dropped m j).w / (↑(m+j:ℕ):ℝ) * major ≤ 3888 * major/m := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg (by norm_num) major_nn)
      (mul_le_mul_of_nonneg_right (by linarith) major_nn) hm0 hn
  have hu := hh.trans he
  have hs : (j:ℝ)^2 ≤ 4 := by nlinarith [show (j:ℝ) ≤ 2 by exact_mod_cast hj,Nat.cast_nonneg (α:=ℝ) j]
  have h1 := mul_le_mul (div_le_div_of_nonneg_right hs hm0.le) (A_abs hp)
    (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (j:ℝ)^2/m by positivity),← abs_mul] at h1
  rw [dropped_C (by omega),add_mul,← sub_sub] at hu
  have h2 := (abs_add_le ((dropped m j).H p - j*A p - (j:ℝ)^2/m*A p) ((j:ℝ)^2/m*A p))
  rw [sub_add_cancel] at h2
  simp only [div_eq_mul_inv] at hu h1 h2 ⊢
  linarith only [hu,h1,h2,mul_nonneg major_nn (inv_pos.mpr hm0).le]

theorem drop_lip (hm : 4096 ≤ m) (hj : j ≤ 2) :
    Lip (dropped m j).H (8000*major) := by
  intro p hp q hq
  obtain ⟨hw,hC⟩ := dropped_bounds (by omega : 32 ≤ m) hj
  have hn : (4096:ℝ) ≤ (↑(m+j:ℕ):ℝ) := by exact_mod_cast (show 4096 ≤ m+j by omega)
  have hh := (dropped m j).H_lip (show (1:ℝ) ≤ 3 by norm_num) (by linarith) (by linarith) hp hq
  refine hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ major_nn)
    (abs_nonneg _))
  have he : 12*(3:ℝ)^4*(dropped m j).w / (↑(m+j:ℕ):ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<↑(m+j:ℕ))]
    linarith
  linarith only [he,hC]

theorem drop_tail_lip (hm : 4096 ≤ m) (hj : j ≤ 2) :
    Lip ((dropped m j).tail 0) (2*budget) := by
  intro p hp q hq
  have hw := (dropped_bounds (by omega : 32 ≤ m) hj).1
  have hn : (4096:ℝ) ≤ (↑(m+j:ℕ):ℝ) := by exact_mod_cast (show 4096 ≤ m+j by omega)
  have h := packed_P (dropped m j) (by linarith)
  rw [Pattern.tail,Pattern.tail,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by
    linarith only [h.outer_lip 0 hp.1 hq.1,
      (packed_signed (show 0<m+j by omega)).outer_lip 0 hp.1 hq.1])

variable {ι : Type*} {L : Filter ι} {n : ι → ℕ} {r : ι → ℝ}

theorem add_top (hn : Tendsto n L atTop) (j : ℕ) :
    Tendsto (fun i => n i+j) L atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right ..) hn

theorem A_limit (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3)
    (hr : Tendsto r L (𝓝 p)) (hp' : p ∈ Icc (2:ℝ) 3) :
    Tendsto (fun i => A (r i)) L (𝓝 (A p)) :=
  (A_cont p hp').tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hr,hp⟩)

theorem drop_H_limit (hn : Tendsto n L atTop) (hj : j ≤ 2)
    (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3) :
    Tendsto (fun i => (dropped (n i) j).H (r i) - (j:ℝ)*A (r i)) L (𝓝 0) := by
  refine negligible ?_ ((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (4000*major))
  filter_upwards [hn.eventually (eventually_ge_atTop 4096),hp] with i hi hp'
  exact drop_error hi hj hp'

theorem drop_tail_limit (hn : Tendsto n L atTop) (he : ∀ᶠ i in L, Even (n i)) (hj : j ≤ 2)
    (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3) :
    Tendsto (fun i => rate (n i+j) (r i) * (dropped (n i) j).excess 0 (r i)) L (𝓝 0) := by
  refine negligible ?_ ((scale_top (add_top hn j)).const_div_atTop delConst)
  filter_upwards [hn.eventually (eventually_ge_atTop 32),he,hp] with i hi he' hp'
  have hs : 0 < √(n i+j:ℕ) := by have : 0 < n i+j := by omega
                                 positivity
  have hh := rate_bounds (by omega : 0<n i+j) hp'
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hh.1)]
  apply (mul_le_mul hh.2 (dropped_tail hi he' hj hp') (abs_nonneg _) hs.le).trans
  change √(n i+j:ℕ) * _ ≤ delConst/√(n i+j:ℕ)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hs]
  linarith only [congrArg (fun x => delConst*x) (sq_sqrt (by positivity : (0:ℝ) ≤ ↑(n i+j:ℕ)))]

theorem drop_score_limit (hn : Tendsto n L atTop) (he : ∀ᶠ i in L, Even (n i)) (hj : j ≤ 2)
    (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3) :
    Tendsto (fun i => (dropped (n i) j).score (r i) - (j:ℝ)*A (r i)) L (𝓝 0) := by
  convert! (drop_H_limit hn hj hp).add (drop_tail_limit hn he hj hp) using 2
  · unfold Pattern.score;ring
  · simp
end EK.Transition
