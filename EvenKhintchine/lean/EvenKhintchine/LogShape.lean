import EvenKhintchine.SimplexLog

noncomputable section
namespace EK.Simplex
open Real Set Finset Cube
variable {n : ℕ} {x y u v A : ℝ} {a : Fin n → ℝ} {i j k : Fin n}

theorem LogOpt.repeated (ha : LogOpt a) (hij : i ≠ j) (he : a i = a j) :
    inner (score a) (a i) := by
  by_cases h0 : a i = 0
  · exact .inl h0
  let u := a i
  let A := score a
  let g := fun t : ℝ => 2*((u+t)*log (u+t) - (u-t)*log (u-t)) -
    4*A*t - 2*t*log (normPath u u t)
  have hu : u ≠ 0 := h0
  have hm (t) : logPerturb A u u t ≤ logPerturb A u u 0 := by
    simpa only [← he] using ha.perturb hij t
  have hn (t : ℝ) : normPath u u t ≠ 0 := by
    simp only [normPath,sub_self,mul_zero,zero_mul,add_zero]
    positivity
  have hf (t : ℝ) : HasDerivAt (logPerturb A u u) (g t) t := by
    have h1 := (weight_deriv (u+t)).comp t ((hasDerivAt_id' t).const_add u)
    have h2 := (weight_deriv (u-t)).comp t ((hasDerivAt_id' t).const_sub u)
    have hd := normPath_deriv u u t
    have h3 := ((hasDerivAt_mul_log (hn t)).comp t hd).div_const 2
    convert! ((h1.add h2).sub (hd.const_mul A)).sub h3 using 1
    unfold g;ring
  have hg : HasDerivAt g (4*(log u+1-A)) 0 := by
    have hd := hasDerivAt_id' (0:ℝ)
    have h1 := (hasDerivAt_mul_log (show u+0 ≠ 0 by simpa)).comp 0 (hd.const_add u)
    have h2 := (hasDerivAt_mul_log (show u-0 ≠ 0 by simpa)).comp 0 (hd.const_sub u)
    have h3 := (hd.const_mul 2).mul ((normPath_deriv u u 0).log (hn _))
    convert! (((h1.sub h2).const_mul 2).sub (hd.const_mul (4*A))).sub h3 using 1
    simp [normPath];ring
  right
  change log u + 1 ≤ A
  linarith only [second_test hf hm hg]

theorem logH_between (h1 : u < v) (h2 : logH A u = logH A v) (h : v ≤ 0 ∨ 0 ≤ u) :
    ∃ z ∈ Ioo u v, log z + 1 = A := by
  have hc : Continuous (logH A) :=
    continuous_mul_log.sub (continuous_const.mul continuous_id')
  have hd (t) (ht : t ∈ Ioo u v) : HasDerivAt (logH A) (log t + 1 - A) t := by
    have ht' : t ≠ 0 := h.elim (fun hv => (ht.2.trans_le hv).ne)
      (fun hu => (hu.trans_lt ht.1).ne')
    simpa only [mul_one] using! (hasDerivAt_mul_log ht').sub ((hasDerivAt_id' t).const_mul A)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero h1 hc.continuousOn h2 hd
  exact ⟨z,hz,sub_eq_zero.mp he⟩

private theorem llt (hu : u ≠ 0) (h : |u| < |v|) : log u < log v := by
  simpa only [log_abs] using log_lt_log (abs_pos.mpr hu) h

theorem inner_unique (he : logH A u = logH A v)
    (hu : inner A u) (hv : inner A v) : u = v := by
  suffices ∀ x y, logH A x = logH A y → inner A x → inner A y → ¬ x < y from
    le_antisymm (le_of_not_gt (this v u he.symm hv hu)) (le_of_not_gt (this u v he hu hv))
  intro x y he hx hy hlt
  rcases le_or_gt y 0 with h|h
  · obtain ⟨z,⟨hl,hr⟩,hz⟩ := logH_between hlt he (.inl h)
    have h1 := hr.trans_le h
    have h2 := llt h1.ne (v:=x) (by rw [abs_of_neg h1,abs_of_neg (hlt.trans_le h)];linarith)
    linarith only [hz,h2,hx.resolve_left (hlt.trans_le h).ne]
  rcases le_or_gt 0 x with h'|h'
  · obtain ⟨z,⟨hl,hr⟩,hz⟩ := logH_between hlt he (.inr h')
    have h1 := h'.trans_lt hl
    have h2 := llt h1.ne' (v:=y) (by rw [abs_of_pos h1,abs_of_pos h];linarith)
    linarith only [hz,h2,hy.resolve_left h.ne']
  have h1 : 0 < logH A x := by
    rw [logH,mul_comm A,← mul_sub]
    exact mul_pos_of_neg_of_neg h' (by linarith [hx.resolve_left h'.ne])
  have h2 : logH A y < 0 := by
    rw [logH,mul_comm A,← mul_sub]
    exact mul_neg_of_pos_of_neg h (by linarith [hy.resolve_left h.ne'])
  linarith

private theorem middle (ha : LogOpt a)
    (hl : a i ≤ a k) (hr : a k ≤ a j) (hki : k ≠ i) (hkj : k ≠ j) :
    inner (score a) (a k) := by
  rcases lt_or_eq_of_le hl with hl|he
  · rcases lt_or_eq_of_le hr with hr|he
    · rcases lt_trichotomy (a k) 0 with hu|hu|hu
      · obtain ⟨z,⟨_,hz⟩,he⟩ := logH_between hl (ha.stationary i k) (.inl hu.le)
        have h := hz.trans hu
        have hh := llt hu.ne (v:=z) (by rw [abs_of_neg h,abs_of_neg hu];linarith)
        exact .inr (by linarith)
      · exact .inl hu
      · obtain ⟨z,⟨hz,_⟩,he⟩ := logH_between hr (ha.stationary k j) (.inr hu.le)
        have h := hu.trans hz
        have hh := llt hu.ne' (v:=z) (by rw [abs_of_pos h,abs_of_pos hu];linarith)
        exact .inr (by linarith)
    · exact ha.repeated hkj he
  · exact ha.repeated hki he.symm

theorem LogOpt.orient (hn : 3 ≤ n) (ha : LogOpt a) :
    ∃ b : Fin n → ℝ, (b = a ∨ b = -a) ∧ ∃ i j w, 0 ≤ w ∧ Form b i j w := by
  obtain ⟨i,j,hij,ht⟩ := minmax ha.1 (by omega)
  obtain ⟨k,hki,hkj⟩ := third_index hn i j
  have h : Form a i j (a k) := by
    refine ⟨hij,(ht k).1,(ht k).2,fun l hli hlj => ?_⟩
    exact inner_unique (ha.stationary l k) (middle ha (ht l).1 (ht l).2 hli hlj)
      (middle ha (ht k).1 (ht k).2 hki hkj)
  rcases le_total 0 (a k) with hw|hw
  · exact ⟨a,.inl rfl,i,j,a k,hw,h⟩
  exact ⟨-a,.inr rfl,j,i,-a k,neg_nonneg.mpr hw,neg_lt_neg h.1,
    neg_le_neg h.2.2.1,neg_le_neg h.2.1,fun k h1 h2 => congrArg Neg.neg (h.2.2.2 k h2 h1)⟩
end EK.Simplex
