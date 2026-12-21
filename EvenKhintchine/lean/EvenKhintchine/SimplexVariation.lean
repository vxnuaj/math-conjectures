import EvenKhintchine.SimplexBase

noncomputable section
namespace EK.Simplex
open Real Set Filter Topology Cube
variable {n : ℕ} {p A u v : ℝ} {a : Fin n → ℝ} {i j : Fin n}

def h (p A x : ℝ) := gradPower p x - A*x
def dh (p A x : ℝ) := (p-1)*|x|^(p-2) - A

theorem h_deriv (hp : 2 < p) (A x : ℝ) : HasDerivAt (h p A) (dh p A x) x := by
  simpa only [mul_one,h,dh] using! (gradPower_deriv hp x).sub ((hasDerivAt_id' x).const_mul A)

def normPath (u v t : ℝ) := 1+2*(u-v)*t+2*t^2
def perturb (p A u v t : ℝ) :=
  |u+t|^p + |v-t|^p - A * normPath u v t ^ (p/2)

theorem normPath_deriv (u v t : ℝ) :
    HasDerivAt (normPath u v) (2*(u-v)+4*t) t := by
  have hd := hasDerivAt_id' t
  convert! (((hd.const_mul (2*(u-v))).const_add 1).add ((hd.pow 2).const_mul 2)) using 1
  ring

theorem perturb_max (hp : 2 < p) (ha : Opt p a) (hij : i ≠ j) (t : ℝ) :
    perturb p (powerSum p a) (a i) (a j) t ≤ perturb p (powerSum p a) (a i) (a j) 0 := by
  have h1 : ∑ k, slots a i j t (-t) k = 0 := by
    rw [slots_sum _ _ _ _ _ (fun x => x) hij,ha.1.1];ring
  have h2 : energy (slots a i j t (-t)) = normPath (a i) (a j) t := by
    rw [energy,slots_sum _ _ _ _ _ (fun x => x^2) hij]
    unfold normPath
    linarith only [show ∑ i,a i^2=1 from ha.1.2]
  have h3 := homogeneous hp ha _ h1
  rw [h2,powerSum,slots_sum _ _ _ _ _ (fun x => |x|^p) hij,← sub_eq_add_neg] at h3
  rw [perturb,perturb,show normPath (a i) (a j) 0 = 1 by simp [normPath],
    one_rpow,mul_one,add_zero,sub_zero]
  unfold powerSum at *
  linarith only [h3]

theorem stationary (hp : 2 < p) (ha : Opt p a) (i j : Fin n) :
    h p (powerSum p a) (a i) = h p (powerSum p a) (a j) := by
  by_cases hij : i = j
  · rw [hij]
  let A := powerSum p a
  have hm : IsLocalMax (perturb p A (a i) (a j)) 0 :=
    Eventually.of_forall (perturb_max hp ha hij)
  have hu := (abs_power_deriv hp.le (a i+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (a i))
  have hv := (abs_power_deriv hp.le (a j-0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub (a j))
  have hn := ((normPath_deriv (a i) (a j) 0).rpow_const (p:=p/2)
    (Or.inr (by linarith))).const_mul A
  have he := hm.hasDerivAt_eq_zero ((hu.add hv).sub hn)
  simp [normPath,A] at he
  apply mul_left_cancel₀ (show p ≠ 0 by linarith)
  unfold h
  linarith only [he]

theorem second_test {f g : ℝ → ℝ} {D : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hm : ∀ t, f t ≤ f 0)
    (hg : HasDerivAt g D 0) : D ≤ 0 := by
  have h0 := (show IsLocalMax f 0 from Eventually.of_forall hm).hasDerivAt_eq_zero (hf 0)
  by_contra! hd
  have ht := hg.tendsto_slope_zero_right.eventually (lt_mem_nhds hd)
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  have h1 := h hx
  simp only [zero_add,h0,sub_zero,smul_eq_mul,mem_setOf_eq] at h1
  have h2 : 0 < g x := pos_of_mul_pos_right h1 (inv_nonneg.mpr hx.1.le)
  rw [he] at h2
  exact h2.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm b)) (sub_nonneg.mpr hb.le))

theorem repeated (hp : 2 < p) (ha : Opt p a) (hij : i ≠ j) (he : a i = a j) :
    dh p (powerSum p a) (a i) ≤ 0 := by
  let u := a i
  let A := powerSum p a
  let g := fun t : ℝ => p*gradPower p (u+t) - p*gradPower p (u-t) -
    (2*p*A)*t*(normPath u u t)^(p/2-1)
  have hm (t) : perturb p A u u t ≤ perturb p A u u 0 := by
    simpa only [← he] using perturb_max hp ha hij t
  have hf (t : ℝ) : HasDerivAt (perturb p A u u) (g t) t := by
    have h1 := (abs_power_deriv hp.le (u+t)).comp t ((hasDerivAt_id' t).const_add u)
    have h2 := (abs_power_deriv hp.le (u-t)).comp t ((hasDerivAt_id' t).const_sub u)
    have h3 := ((normPath_deriv u u t).rpow_const (p:=p/2)
      (Or.inr (by linarith))).const_mul A
    convert! (h1.add h2).sub h3 using 1
    unfold g;ring
  have hg : HasDerivAt g (2*p*dh p A u) 0 := by
    have h1 := ((gradPower_deriv hp (u+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add u)).const_mul p
    have h2 := ((gradPower_deriv hp (u-0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub u)).const_mul p
    have h3 := ((hasDerivAt_id' (0:ℝ)).const_mul (2*p*A)).mul
      ((normPath_deriv u u 0).rpow_const (p:=p/2-1) (Or.inl (by simp [normPath])))
    convert! (h1.sub h2).sub h3 using 1
    simp [normPath,dh];ring
  exact nonpos_of_mul_nonpos_right (second_test hf hm hg) (by positivity : 0 < 2*p)
end EK.Simplex
