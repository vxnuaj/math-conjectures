import SmallCaps.GridGlobal

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {P P' : (i : ι) → Fin (N i) → ℤ} {bq' : (i : ι) → Fin (N i) → ℕ}

theorem zero_parts (h : phaseCost o A r p ≤ 0) :
    fourth A/r^2 = 1 ∧ phaseErrorSq A r p=0 := by
  have h1 := (QI.phase_nonneg _ _ _ _).trans h
  rw [abs_nonpos_iff,sub_eq_zero] at h1
  have h2 := (error_cost _ _ _ _).trans h
  refine ⟨h1,?_⟩
  have hh := error_nn A r p
  cases o
  · change √(phaseErrorSq A r p) ≤ 0 at h2
    exact le_antisymm (by linarith only [(sqrt_le_iff.mp h2).2]) hh
  change √(phaseErrorSq A r p)^2 ≤ 0 at h2
  rw [sq_sqrt hh] at h2
  exact h2.antisymm hh

theorem zero_grid (hn : normSq A=1) (hr : 0 < r)
    (h : phaseCost o A r (lift β) ≤ 0) :
    flat (size β) A ∧ 0 < size β := by
  obtain ⟨h1,h2⟩ := zero_parts h
  have hx (i) : |A i|=r*coeffs β i := by
    have hi := (coord_error (A := A) (p := lift β) hr i).trans h2.le
    rw [sq_nonpos_iff,sub_eq_zero,div_eq_iff hr.ne'] at hi
    simpa [lift,coeffs,mul_comm] using hi
  have he : (fun i => |A i|)=(fun i => r*coeffs β i) := funext hx
  have hu : normSq (fun i => |A i|)=1 := by simpa only [normSq,sq_abs] using hn
  rw [he,QI.scaled_norm,size_norm] at hu
  have hk : 0 < (size β:ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_eq hu.symm) (sq_nonneg _)
  have hh := (div_eq_iff (by positivity : r^2 ≠ 0)).mp h1
  rw [← reflect_four A,he,fourth] at hh
  simp only [mul_pow,← mul_sum] at hh
  rw [← fourth] at hh
  have hz : H β=0 := by
    rw [H_eq,sub_eq_zero]
    apply mul_left_cancel₀ (by positivity : r^4 ≠ 0)
    linarith only [hh,congrArg (r^2*·) hu]
  have hR : R β=0 := by linarith only [H_ge β,hz,R_nn β]
  have hc : count β=size β := by
    have hi := count_eq β
    rw [hR,add_zero] at hi
    exact_mod_cast hi
  have heq : r=1/√(size β:ℝ) := by
    apply (sq_eq_sq₀ hr.le (by positivity)).mp
    rw [div_pow,one_pow,sq_sqrt hk.le,eq_div_iff hk.ne',hu]
  refine ⟨⟨core β,hc,?_⟩,by exact_mod_cast hk⟩
  intro i
  rw [hx]
  by_cases hi : i ∈ core β
  · simp [hi,coeffs,core_mem.mp hi,heq]
  have h0 := R_member (show i ∈ rest β from mem_compl.mpr hi)
  rw [hR,sq_nonpos_iff] at h0
  simp [hi,coeffs,h0]

theorem flat_of_zero (hn : normSq A=1) (hr : 0 < r)
    (hp : phaseParity o p) (h : phaseCost o A r p ≤ 0) :
    ∃ k : ℕ, 0 < k ∧ QI.parity o k ∧ flat k A := by
  have he := natural_eq hr ((zero_parts h).2.trans_lt zero_lt_one)
  have ht : phaseCost o A r (lift (natural p)) ≤ 0 := by rwa [he]
  obtain ⟨hf,hk⟩ := zero_grid hn hr ht
  exact ⟨_,hk,size_parity (by rw [he]; exact hp),hf⟩

theorem zero_of_flat (hk : 0 < k) (hp : QI.parity o k) (hf : flat k A) :
    ∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity o p ∧ phaseCost o A r p=0 := by
  obtain ⟨S,hs,he⟩ := hf
  let p : Fin n → ℤ := fun i => if i ∈ S then 1 else 0
  have h1 : ∑ i, p i = (k:ℤ) := by simp [p,hs]
  have h2 : phaseParity o p := by
    rw [phaseParity,h1]
    cases o
    · exact (Int.even_coe_nat k).mpr hp
    exact (Int.odd_coe_nat k).mpr hp
  let r := 1/√(k:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have h3 : ∀ i, |A i|=r*p i := by
    intro i
    by_cases hi : i ∈ S <;> simp [r,he,p,hi]
  have h4 : fourth A/r^2=1 := by
    rw [← reflect_four A,fourth]
    simp only [he,ite_pow,zero_pow (show 4≠0 by decide)]
    simp [hs,r,show √(k:ℝ)^4=(k:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,
      sq_sqrt (by positivity)]]
    field_simp
  exact ⟨r,hr,p,h2,by simp [phaseCost,phaseErrorSq,h3,h4]⟩


theorem TwoSided.equality (h : TwoSided o A c) (hc : 0 < c) (hn : normSq A=1) :
    loss o A=0 ↔ ∃ k : ℕ, 0 < k ∧ QI.parity o k ∧ flat k A := by
  constructor
  · intro he
    obtain ⟨r,hr,p,hp,hc'⟩ := h.1
    rw [he,mul_zero] at hc'
    exact flat_of_zero hn hr hp hc'
  rintro ⟨k,hk,hp,hf⟩
  obtain ⟨r,hr,p,hpar,he⟩ := zero_of_flat hk hp hf
  have hh := h.2 r hr p hpar
  rw [he,mul_zero] at hh
  exact hh.antisymm (h.nn hc)

theorem loss_zero (o : Bool) (hn : normSq A=1) :
    loss o A=0 ↔ moment A=curve o (fourth A) := by
  have hc := c_bounds.2.2
  have hq := fourth_pos hn
  have hs : QI.sign o≠0 := by cases o <;> norm_num [QI.sign]
  rw [loss,div_eq_zero_iff,mul_eq_zero_iff_left (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hs),
    or_iff_left (by positivity),sub_eq_zero]

/-- The two exact bounds at small fourth mass. Both equality statements
are for the original row, in arbitrary finite dimension. -/
theorem gamma_bounds :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {n : ℕ} (A : Vec n), normSq A=1 → fourth A ≤ τ →
    curve false (fourth A) ≤ moment A ∧ moment A ≤ curve true (fourth A) ∧
    ∀ o : Bool, moment A=curve o (fourth A) ↔
      ∃ k : ℕ, 0 < k ∧ QI.parity o k ∧ flat k A := by
  obtain ⟨C,τ,hC,hτ,h⟩ := exact_inverse
  refine ⟨τ,hτ,?_⟩
  intro n A hn hq
  have hc := zero_lt_one.trans_le hC
  have hh (o) : TwoSided o A C := h A hn hq o
  have he (o) := (hh o).nn hc
  have hp : 0 < c₀*fourth A := mul_pos c_bounds.2.2 (fourth_pos hn)
  refine ⟨?_,?_,fun o => (loss_zero o hn).symm.trans ((hh o).equality hc hn)⟩
  · have h1 := (le_div_iff₀ hp).mp (he false)
    simp only [QI.sign,Bool.false_eq_true,if_false] at h1
    linarith only [h1]
  have h1 := (le_div_iff₀ hp).mp (he true)
  simp only [QI.sign,if_true] at h1
  linarith only [h1]

end SmallCaps.Grid

