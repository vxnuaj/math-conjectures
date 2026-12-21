import SmallCaps.MassGlobal

/-! Nonemptiness and conversion between normalized loss and the extrema of
the first absolute moment at a prescribed reciprocal fourth mass. -/
noncomputable section
namespace SmallCaps.Grid
open Real Finset
variable {n : ℕ} {x : ℝ} {a : Vec n}

def meansAt (x : ℝ) : Set ℝ :=
  {z | ∃ (n : ℕ) (a : Vec n), Row x a ∧ moment a = z}

theorem row_exists (hx : 1 ≤ x) : ∃ (n : ℕ) (a : Vec n), Row x a := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hn' : 0 < (n:ℝ)+1 := by positivity
  let f := fun t : ℝ => (1-n*t)^2+n*t^2
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 = 1 := by simp [f]
  have h₁ : f (1/((n:ℝ)+1)) = 1/((n:ℝ)+1) := by
    unfold f
    field_simp
    ring
  have hi : 1/x ∈ Set.Icc (f (1/((n:ℝ)+1))) (f 0) := by
    rw [h₀,h₁]
    exact ⟨one_div_le_one_div_of_le hx' (by linarith),(div_le_iff₀ hx').mpr (by simpa using hx)⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by positivity) hf.continuousOn hi
  have hu : 0 ≤ 1-n*t := by
    linarith only [ht.1,(le_div_iff₀ hn').mp ht.2]
  let d : Vec (n+1) := Fin.cons (√(1-n*t)) (fun _ => √t)
  have h : normSq d = 1 := by
    simp only [normSq,d,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sq_sqrt hu,
      sq_sqrt ht.1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hq : fourth d = f t := by
    simp only [fourth,d,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,show (4:ℕ)=2*2 by rfl,
      pow_mul,sq_sqrt hu,sq_sqrt ht.1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  exact ⟨_,d,h,by rw [hq,he,mul_one_div_cancel hx'.ne']⟩

theorem Row.recover (h : Row x a) (o : Bool) :
    moment a = curve o (1/x) + QI.sign o * (c₀/(4*x^2)) * (x*loss o a) := by
  have hx := h.pos
  have hc := c_bounds.2.2
  rw [loss,h.four]
  cases o <;> norm_num [QI.sign] <;> field_simp <;> ring

theorem costs_glb (hx : 1 ≤ x) (o : Bool) : IsGLB (costsAt o x) (optimum o x) := by
  obtain ⟨n,d,h⟩ := row_exists hx
  have hx' := h.pos
  have hc := c_bounds.2.2
  have hr : 0 < c₀/(4*x^2) := by positivity
  refine isGLB_csInf (show (costsAt o x).Nonempty from ⟨_,n,d,h,rfl⟩) ?_
  refine ⟨(-1-curve o (1/x))/(c₀/(4*x^2)),?_⟩
  rintro _ ⟨m,w,hw,rfl⟩
  rw [div_le_iff₀ hr]
  have hh := hw.recover o
  cases o <;> dsimp [QI.sign] at hh
  · linarith only [hh,moment_positive w]
  linarith only [hh,curve_pos true (1/x),moment_hi hw.1.le]

theorem mean_extrema (hx : 1 ≤ x) :
    IsLUB (meansAt x) (curve true (1/x)-c₀*optimum true x/(4*x^2)) ∧
    IsGLB (meansAt x) (curve false (1/x)+c₀*optimum false x/(4*x^2)) := by
  have hc := c_bounds.2.2
  have hx' := lt_of_lt_of_le zero_lt_one hx
  let d := c₀/(4*x^2)
  have hd : 0 < d := by unfold d; positivity
  have hr (z : ℝ) : c₀*z/(4*x^2) = d*z := by unfold d; ring
  have ht := costs_glb hx true
  have hf := costs_glb hx false
  rw [hr,hr]
  constructor
  · constructor
    · rintro _ ⟨n,a,ha,rfl⟩
      have h₁ := ha.recover true
      have h₂ := mul_le_mul_of_nonneg_left (ht.1 (show x*loss true a ∈ costsAt true x from
        ⟨_,a,ha,rfl⟩)) hd.le
      dsimp [QI.sign] at h₁
      unfold d at *
      linarith only [h₁,h₂]
    intro z hz
    have hl : (curve true (1/x)-z)/d ≤ optimum true x := by
      apply ht.2
      rintro _ ⟨n,a,ha,rfl⟩
      rw [div_le_iff₀ hd]
      have h₁ := ha.recover true
      dsimp [QI.sign] at h₁
      unfold d
      linarith only [h₁,hz (show moment a ∈ meansAt x from ⟨_,a,ha,rfl⟩)]
    linarith only [(div_le_iff₀ hd).mp hl]
  constructor
  · rintro _ ⟨n,a,ha,rfl⟩
    have h₁ := ha.recover false
    have h₂ := mul_le_mul_of_nonneg_left (hf.1 (show x*loss false a ∈ costsAt false x from
      ⟨_,a,ha,rfl⟩)) hd.le
    dsimp [QI.sign] at h₁
    unfold d at *
    linarith only [h₁,h₂]
  intro z hz
  have hl : (z-curve false (1/x))/d ≤ optimum false x := by
    apply hf.2
    rintro _ ⟨n,a,ha,rfl⟩
    rw [div_le_iff₀ hd]
    have h₁ := ha.recover false
    dsimp [QI.sign] at h₁
    unfold d
    linarith only [h₁,hz (show moment a ∈ meansAt x from ⟨_,a,ha,rfl⟩)]
  linarith only [(div_le_iff₀ hd).mp hl]

end SmallCaps.Grid
