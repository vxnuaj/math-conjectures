import SmallCaps.AbsLimit

noncomputable section
namespace SmallCaps
open Real Filter Topology

def lowWalk (x : ℝ) := 1 + (1/4)/x
def highWalk (x : ℝ) := 1 + (1/4)/x + (1/16)/x^2

theorem walk_limit : Tendsto (fun l : ℕ => M (2*l+1)) atTop (𝓝 (√(2/Real.pi))) := by
  have ht : Tendsto (fun l : ℕ => 2*l+1) atTop atTop :=
    tendsto_atTop_mono (fun l => by dsimp; omega) tendsto_id
  have h := (clt_abs 0 1).comp ht
  have he : gaussian (fun z => |z|) = √(2/Real.pi) := by
    have hg := normal_abs (show (0:ℝ) ≤ 0 by norm_num) (show (0:ℝ) < 1 by norm_num)
    simp [φ] at hg
    rw [hg]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,inv_pow,sq_sqrt (by positivity : 0 ≤ Real.pi),sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt (by positivity : 0 ≤ 2/Real.pi)]
    field_simp
  have hm (k : ℕ) (ho : Odd k) : E (fun x => |Y k x|) = M k := by
    simp only [Y,abs_mul,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),E_mul,walk_mean ho,M]
    have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr ho.pos
    field_simp
    rw [sq_sqrt hk.le]
  simpa only [Function.comp_def,one_mul,zero_add,he,hm _ (show Odd (2*_+1) from ⟨_,rfl⟩)] using h

theorem walk_enclosure_step {k : ℕ} (ho : Odd k) :
    M (k+2) / lowWalk (k+2) ≤ M k / lowWalk k ∧
    M k / highWalk k ≤ M (k+2) / highWalk (k+2) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr ho.pos
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast ho.pos
  have hm := M_pos ho.pos
  have hn := M_pos (show 0 < k+2 by omega)
  have hv := V_step ho
  unfold V at hv
  have eq := (eq_div_iff (show ((k:ℝ)+1)^2 ≠ 0 by positivity)).mpr hv
  have hlow : ((k:ℝ)+1)^2*(lowWalk (k+2))^2 ≥ (((k:ℝ)+1)^2-1)*(lowWalk k)^2 := by
    unfold lowWalk
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hk1 (by positivity : (0:ℝ) ≤ (k:ℝ)^2),
      hk,mul_le_mul_of_nonneg_right hk1 hk.le]
  have hhigh : ((k:ℝ)+1)^2*(highWalk (k+2))^2 ≤ (((k:ℝ)+1)^2-1)*(highWalk k)^2 := by
    unfold highWalk
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  constructor
  · rw [div_le_div_iff₀ (by unfold lowWalk; positivity) (by unfold lowWalk; positivity),
      ← sq_le_sq₀ (by unfold lowWalk; positivity) (by unfold lowWalk; positivity),
      mul_pow,mul_pow,eq,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hlow (sq_nonneg (M k))]
  rw [div_le_div_iff₀ (by unfold highWalk; positivity) (by unfold highWalk; positivity),
      ← sq_le_sq₀ (by unfold highWalk; positivity) (by unfold highWalk; positivity),
      mul_pow,mul_pow,eq,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hhigh (sq_nonneg (M k))]

theorem walk_enclosure {k : ℕ} (ho : Odd k) :
    √(2/Real.pi) * lowWalk k ≤ M k ∧ M k ≤ √(2/Real.pi) * highWalk k := by
  let N := fun i : ℕ => 2*i+1
  have ht : Tendsto (fun i => (N i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i => by unfold N; dsimp; omega) tendsto_id)
  have hl : Tendsto (fun i => lowWalk (N i)) atTop (𝓝 1) := by
    simpa only [lowWalk,add_zero] using (ht.const_div_atTop (1/4)).const_add 1
  have hu : Tendsto (fun i => highWalk (N i)) atTop (𝓝 1) := by
    simpa only [highWalk,lowWalk,add_zero,Function.comp_def] using
      hl.add (((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp ht).const_div_atTop (1/16))
  have h1 : Antitone (fun i => M (N i) / lowWalk (N i)) := by
    apply antitone_nat_of_succ_le
    intro i
    have h := (walk_enclosure_step (show Odd (N i) from ⟨i,rfl⟩)).1
    rw [show N (i+1) = N i+2 by unfold N; omega]
    push_cast
    exact h
  have h2 : Monotone (fun i => M (N i) / highWalk (N i)) := by
    apply monotone_nat_of_le_succ
    intro i
    have h := (walk_enclosure_step (show Odd (N i) from ⟨i,rfl⟩)).2
    rw [show N (i+1) = N i+2 by unfold N; omega]
    push_cast
    exact h
  obtain ⟨j,rfl⟩ := ho
  have a := h1.le_of_tendsto (walk_limit.div hl one_ne_zero) j
  have b := h2.ge_of_tendsto (walk_limit.div hu one_ne_zero) j
  rw [div_one] at a b
  exact ⟨(le_div_iff₀ (by unfold lowWalk; positivity)).mp a,
    (div_le_iff₀ (by unfold highWalk; positivity)).mp b⟩

end SmallCaps
