import SmallCaps.InverseSigns

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {D : (i : ι) → Vec (N i)}

/-- The phase formulation uses the original signed rows. -/
def Matches (o : Bool) (D : (i : ι) → Vec (N i)) (F : Filter ι) :=
  ∃ v : ι → ℝ, ∃ p : (i : ι) → Fin (N i) → ℤ, (∀ i, 0 < v i) ∧
    Tendsto (fun i => √(fourth (D i))*v i) F (𝓝 π) ∧
    Tendsto (fun i => phaseNorm (D i) (v i) (p i)) F (𝓝 0) ∧
    ∀ᶠ i in F, phaseParity o (p i)

theorem power_zero {f : ι → ℝ} (o : Bool) (hf : ∀ i, 0 ≤ f i) :
    Tendsto (fun i => power o (f i)) F (𝓝 0) ↔ Tendsto f F (𝓝 0) := by
  cases o
  · exact Iff.rfl
  change Tendsto (fun i => f i ^ 2) F (𝓝 0) ↔ _
  constructor
  · intro h
    simpa only [sqrt_sq (hf _),sqrt_zero] using h.sqrt
  exact fun h => by simpa using h.pow 2

theorem signed_cost (hn : normSq A = 1) (o : Bool) :
    ∃ v : ℝ, ∃ p : Fin n → ℤ, 0 < v ∧ (fourth A ≤ 1/10000 →
      phaseParity o p ∧ |(√(fourth A)*v/π)^2-1|+power o (phaseNorm A v p/π) ≤
      500000000000000*(endpointGap o A+500000000000000*√(fourth A))) := by
  by_cases hu : fourth A ≤ 1/10000
  · obtain ⟨r,hr,p,hp,h⟩ := (quantitative_inverse_explicit _ hn hu o).1
    refine ⟨π/r,turn A p,by positivity,fun _ => ⟨turn_parity A hp,?_⟩⟩
    rw [← turn_cost (by positivity),turn_twice,show π/(π/r)=r by field_simp]
    exact h
  exact ⟨1,fun _ => 0,zero_lt_one,fun h => (hu h).elim⟩

theorem recover_scale {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (ht : Tendsto (fun i => |(f i/π)^2-1|) F (𝓝 0)) : Tendsto f F (𝓝 π) := by
  have h1 : Tendsto (fun i => (f i/π)^2) F (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.dist_eq] using ht
  simpa only [sqrt_sq (div_nonneg (hf _) pi_pos.le),sqrt_one,one_mul,
    div_mul_cancel₀ _ pi_pos.ne'] using h1.sqrt.mul_const π

theorem gap_forward (hn : ∀ i, normSq (D i) = 1)
    (hq : Tendsto (fun i => fourth (D i)) F (𝓝 0))
    (he : Tendsto (fun i => endpointGap o (D i)) F (𝓝 0)) : Matches o D F := by
  choose v p hv h using fun i => signed_cost (hn i) o
  have hu := hq.eventually_le_const (by norm_num : (0:ℝ)<1/10000)
  have ht : Tendsto (fun i => 500000000000000*(endpointGap o (D i)+500000000000000*
      √(fourth (D i)))) F (𝓝 0) := by
    simpa using (he.add (hq.sqrt.const_mul 500000000000000)).const_mul 500000000000000
  have hp (i : ι) : 0 ≤ phaseNorm (D i) (v i) (p i)/π := by unfold phaseNorm; positivity
  refine ⟨v,p,hv,?_,?_,hu.mono fun i hi => (h i hi).1⟩
  · apply recover_scale (fun i => mul_nonneg (sqrt_nonneg _) (hv i).le)
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
    exact hu.mono fun i hi => (le_add_of_nonneg_right (power_nn o (hp i))).trans (h i hi).2
  have hr : Tendsto (fun i => phaseNorm (D i) (v i) (p i)/π) F (𝓝 0) := by
    apply (power_zero o hp).mp
    apply squeeze_zero' (Eventually.of_forall fun i => power_nn o (hp i)) _ ht
    exact hu.mono fun i hi => (le_add_of_nonneg_left (abs_nonneg _)).trans (h i hi).2
  simpa only [div_mul_cancel₀ _ pi_pos.ne',zero_mul] using hr.mul_const π


theorem gap_backward (hn : ∀ i, normSq (D i) = 1)
    (hq : Tendsto (fun i => fourth (D i)) F (𝓝 0)) (h : Matches o D F) :
    Tendsto (fun i => endpointGap o (D i)) F (𝓝 0) := by
  obtain ⟨v,p,hv,hs,hz,hp⟩ := h
  have hu := hq.eventually_le_const (by norm_num : (0:ℝ)<1/10000)
  have ht : Tendsto (fun i => |(√(fourth (D i))*v i/π)^2-1|) F (𝓝 0) := by
    simpa only [div_self pi_pos.ne',one_pow,sub_self,abs_zero] using
      (((hs.div_const π).pow 2).sub_const 1).abs
  have hr : Tendsto (fun i => power o (phaseNorm (D i) (v i) (p i)/π)) F (𝓝 0) := by
    apply (power_zero o (fun i => by unfold phaseNorm; positivity)).mpr
    simpa using hz.div_const π
  have hh : Tendsto (fun i => 500000000000000*(
      (|(√(fourth (D i))*v i/π)^2-1|+power o (phaseNorm (D i) (v i) (p i)/π))+
      √(fourth (D i)))) F (𝓝 0) := by
    simpa using ((ht.add hr).add hq.sqrt).const_mul 500000000000000
  have hl : Tendsto (fun i => -(500000000000000*√(fourth (D i)))) F (𝓝 0) := by
    simpa using (hq.sqrt.const_mul 500000000000000).neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh (hu.mono fun i hi => paid_gap o (hn i) hi)
  filter_upwards [hu,hp] with i hi hi'
  rw [← turn_cost (hv i)]
  exact (quantitative_inverse_explicit _ (hn i) hi o).2 _
    (div_pos pi_pos (hv i)) _ (turn_parity _ hi')

theorem deviation_iff (o : Bool) :
    Tendsto (fun i => deviation (D i)) F (𝓝 (-sign o/4)) ↔
    Tendsto (fun i => endpointGap o (D i)) F (𝓝 0) := by
  constructor
  · intro h
    simp_rw [deviation_eq]
    have hh := (h.const_mul (4*sign o)).const_add 1
    rwa [show 1+4*sign o*(-sign o/4)=0 by linarith only [sign_sq o]] at hh
  intro h
  have he (i : ι) : deviation (D i) = sign o/4*(endpointGap o (D i)-1) := by
    rw [deviation_eq]
    linarith only [congrArg (· * deviation (D i)) (sign_sq o)]
  simp_rw [he]
  simpa only [zero_sub,mul_neg_one,neg_div] using (h.sub_const 1).const_mul (sign o/4)

theorem endpoint_iff (hn : ∀ i, normSq (D i) = 1)
    (hq : Tendsto (fun i => fourth (D i)) F (𝓝 0)) (o : Bool) :
    Tendsto (fun i => deviation (D i)) F (𝓝 (-sign o/4)) ↔ Matches o D F :=
  (deviation_iff o).trans ⟨gap_forward hn hq,gap_backward hn hq⟩

end SmallCaps.QI

