import SmallCaps.GridApproach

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

/-! Near a parity grid, changing the integer vector is impossible
even after optimizing the scale. -/
def anchored (A : Vec n) (β : Fin n → ℕ) (a : ℝ) := fourth A/(radius β a)^2

def budget (o : Bool) (k : ℕ) (a x b : ℝ) :=
  |x*b^2-1|+QI.power o (√(k*(b-1)^2+b^2*a^2))

theorem radius_pos (hk : 0 < size β) (a : ℝ) : 0 < radius β a := by
  unfold radius
  positivity

theorem Form.radius_pos (Hf : Form A β a w) : 0 < radius β a := Grid.radius_pos Hf.pos _

theorem Form.qeq (Hf : Form A β a w) :
    unitQ β a w=size β*fourth A := by rw [unitQ,Hf.eq,reflect_four]

theorem Form.anchor_eq (Hf : Form A β a w) :
    anchored A β a=unitQ β a w+fourth A*a^2 := by
  rw [Hf.qeq,anchored,radius_sq,one_div,div_inv_eq_mul]
  ring

theorem Form.coords (Hf : Form A β a w) (r : ℝ) (i : Fin n) :
    |A i|/r=radius β a/r*(coeffs β i+a*w i) := by
  have he : unitRow β a w i=|A i| := congrFun Hf.eq i
  rw [← he,unitRow,addRow]
  ring

theorem Form.normA (Hf : Form A β a w) : normSq A=1 := by
  have he := row_unit Hf.pos Hf.perp Hf.length
  rw [Hf.eq] at he
  simpa only [normSq,sq_abs] using he

theorem Form.ratio (Hf : Form A β a w) (r : ℝ) :
    fourth A/r^2=anchored A β a*(radius β a/r)^2 := by
  have h := Hf.radius_pos
  rw [anchored,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

theorem Form.error (Hf : Form A β a w) (hr : 0 < r) :
    phaseErrorSq A r (lift β)=
      size β*(radius β a/r-1)^2+(radius β a/r)^2*a^2 := by
  let b := radius β a/r
  have h (i : Fin n) : |A i|/r-(lift β i:ℝ)=(b-1)*coeffs β i+(b*a)*w i := by
    rw [Hf.coords r i]
    simp only [b,coeffs,lift,Int.cast_natCast]
    ring
  have hh : ∑ i, coeffs β i*w i=0 := Hf.perp
  have h1 : a^2*normSq w=a^2 := by rcases Hf.length with he|he <;> simp [he]
  rw [err_sum hr]
  simp_rw [h,add_sq,mul_pow,sum_add_distrib,show ∀ i, 2*((b-1)*coeffs β i)*(b*a*w i)=
    2*(b-1)*(b*a)*(coeffs β i*w i) by intros; ring,← mul_sum,hh]
  rw [← normSq,size_norm,mul_zero,add_zero,← normSq,mul_assoc _ (a^2),h1,mul_comm _ (size β:ℝ)]

theorem Form.cost (Hf : Form A β a w) (o : Bool) (hr : 0 < r) :
    phaseCost o A r (lift β)=budget o (size β) a (anchored A β a) (radius β a/r) := by
  rw [phaseCost,Hf.error hr,Hf.ratio,budget,QI.power,sq_sqrt (by positivity)]

theorem coord_sq (β : Fin n → ℕ) (i : Fin n) : coeffs β i^2 ≤ size β := by
  rw [← size_norm]
  exact single_le_sum (f := fun j => coeffs β j^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem int_match {p q : ℤ} (h : |(p:ℝ)-q| < 1) : p=q := by
  rw [abs_lt] at h
  have hl : -(1:ℤ)<p-q := by exact_mod_cast h.1
  have hu : p-q<(1:ℤ) := by exact_mod_cast h.2
  omega

theorem near_cost (h : phaseCost o A r p ≤ 1/100) :
    |fourth A/r^2-1| ≤ 1/100 ∧ phaseErrorSq A r p ≤ 1/100 := by
  refine ⟨(QI.phase_nonneg _ _ _ _).trans h,?_⟩
  have hh := (error_cost _ _ _ _).trans h
  cases o
  · change √(phaseErrorSq A r p) ≤ 1/100 at hh
    linarith only [(sqrt_le_iff.mp hh).2]
  change √(phaseErrorSq A r p)^2 ≤ 1/100 at hh
  rwa [sq_sqrt (error_nn _ _ _)] at hh

theorem near_scale (hu : |x-1| ≤ 1/100) (hb : 0 < b) (h : |x*b^2-1| ≤ 1/100) :
    |b-1| ≤ 1/3 := by
  have hl : 99/100 ≤ x := by linarith only [(abs_le.mp hu).1]
  have hr : x ≤ 101/100 := by linarith only [(abs_le.mp hu).2]
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg b)
  have h2 := mul_le_mul_of_nonneg_right hr (sq_nonneg b)
  rw [abs_le]
  constructor
  · by_contra! he
    have ht : b ≤ 2/3 := by linarith only [he]
    linarith only [(abs_le.mp h).1,h2,pow_le_pow_left₀ hb.le ht 2]
  by_contra! he
  have ht : 4/3 ≤ b := by linarith only [he]
  linarith only [(abs_le.mp h).2,h1,pow_le_pow_left₀ (by norm_num) ht 2]


theorem Form.pin (Hf : Form A β a w) (hr : 0 < r) (ha : a ≤ 1/100)
    (he : phaseErrorSq A r p ≤ 1/100) (hu : radius β a/r ≤ 2) (i : Fin n)
    (hv : |(radius β a/r-1)*coeffs β i| ≤ 1/3) : p i=lift β i := by
  let b := radius β a/r
  have hb : 0 ≤ b := (div_pos Hf.radius_pos hr).le
  have hz : |b*a*w i| ≤ 1/50 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hb Hf.nn)]
    apply (mul_le_of_le_one_right (mul_nonneg hb Hf.nn) (unit_coord Hf.unit _)).trans
    exact le_trans (mul_le_mul hu ha Hf.nn (by norm_num)) (by norm_num)
  have hh : |(|A i|/r-(p i:ℝ))| ≤ 1/10 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    exact le_trans ((coord_error hr _).trans he) (by norm_num)
  rw [Hf.coords] at hh
  apply int_match
  have eq : (lift β i:ℝ)=coeffs β i := by simp [lift,coeffs]
  rw [eq,abs_lt]
  unfold b at hz
  constructor <;> linarith only [abs_le.mp hz,abs_le.mp hv,abs_le.mp hh]

theorem Form.center (Hf : Form A β a w) (ht : theta β ≤ 1)
    (hr : 0 < r) (ha : a ≤ 1/100) (he : phaseErrorSq A r p ≤ 1/100)
    (hs : |radius β a/r-1| ≤ 1/3) :
    size β*(radius β a/r-1)^2 ≤ 1/16 := by
  let b := radius β a/r
  have hb : 0 ≤ b := (div_pos Hf.radius_pos hr).le
  have hu : b ≤ 2 := by unfold b; linarith only [(abs_le.mp hs).2]
  have hh (i) (hi : i ∈ core β) : (b-1)^2 ≤
      2*(|A i|/r-(p i:ℝ))^2 + 2*(b*a*w i)^2 := by
    have hc : coeffs β i=1 := by simp [coeffs,core_mem.mp hi]
    have hp := Hf.pin hr ha he hu i (by rwa [hc,mul_one])
    rw [Hf.coords,hp,hc,show (lift β i:ℝ)=1 by simp [lift,core_mem.mp hi]]
    change _ ≤ 2*(b*(1+a*w i)-1)^2+_
    linarith only [sq_nonneg (b-1+2*b*a*w i)]
  have hf := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← count] at hf
  have hl : (count β:ℝ)*(b-1)^2 ≤
      ∑ i, (2*(|A i|/r-(p i:ℝ))^2+2*(b*a*w i)^2) :=
    hf.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← err_sum hr,← normSq,QI.scaled_norm] at hl
  have hh' : b*a ≤ 1/50 := le_trans (mul_le_mul hu ha Hf.nn (by norm_num)) (by norm_num)
  have hx := mul_le_of_le_one_right (sq_nonneg (b*a)) Hf.unit
  change size β*(b-1)^2 ≤ 1/16
  linarith only [hl,he,hx,pow_le_pow_left₀ (mul_nonneg hb Hf.nn) hh' 2,
    mul_le_mul_of_nonneg_right (core_large Hf.pos ht) (sq_nonneg (b-1))]

/-- A uniform threshold for uniqueness of the integer grid. -/
theorem Form.unique (Hf : Form A β a w) (ht : theta β ≤ 1)
    (ha : a ≤ 1/100) (hu : |anchored A β a-1| ≤ 1/100)
    (hr : 0 < r) (hc : phaseCost o A r p ≤ 1/100) :
    p=lift β ∧ radius β a/r ∈ Set.Icc (1/2:ℝ) 2 := by
  obtain ⟨hx,he⟩ := near_cost hc
  rw [Hf.ratio] at hx
  have hs := near_scale hu (div_pos Hf.radius_pos hr) hx
  have hb : radius β a/r ≤ 2 := by linarith only [(abs_le.mp hs).2]
  refine ⟨?_,by exact ⟨by linarith only [(abs_le.mp hs).1],hb⟩⟩
  ext i
  apply Hf.pin hr ha he hb
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,mul_pow,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (coord_sq _ _) (sq_nonneg _))
    ((Hf.center ht hr ha he hs).trans (by norm_num))

end SmallCaps.Grid

