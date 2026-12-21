import SmallCaps.GridFourth

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

theorem small_times (ht : Tendsto tₙ F (𝓝 0))
    (hc : ∀ᶠ i in F, |yₙ i| ≤ c*zₙ i) :
    (fun i => tₙ i*yₙ i) =o[F] zₙ := by
  have h := ht.abs.mul_const c
  rw [abs_zero,zero_mul] at h
  apply minor h
  filter_upwards [hc] with i hi
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

theorem expanded {vₙ : ι → ℝ} (ht : Tendsto tₙ F (𝓝 a))
    (hy : (fun i => yₙ i-vₙ i) =o[F] zₙ)
    (hz : ∀ᶠ i in F, 0 ≤ zₙ i) (hv : ∀ᶠ i in F, |vₙ i| ≤ c*zₙ i) :
    (fun i => tₙ i*yₙ i-a*vₙ i) =o[F] zₙ := by
  have hb : ∀ᶠ i in F, |yₙ i| ≤ (1+c)*zₙ i := by
    filter_upwards [small_bound hy hz zero_lt_one,hv] with i hi hu
    linarith only [hi,hu,abs_sub_abs_le_abs_sub (yₙ i) (vₙ i)]
  have h := ht.sub_const a
  rw [sub_self] at h
  apply ((small_times h hb).add (hy.const_mul_left a)).congr' _ EventuallyEq.rfl
  filter_upwards with i
  ring

def radius (β : Fin n → ℕ) (a : ℝ) := 1/√((size β:ℝ)+a^2)
def unitRow (β : Fin n → ℕ) (a : ℝ) (w : Vec n) : Vec n :=
  fun i => radius β a*addRow β a w i

def shrink (β : Fin n → ℕ) (a : ℝ) := √(size β:ℝ)*radius β a
def unitQ (β : Fin n → ℕ) (a : ℝ) (w : Vec n) := (size β:ℝ)*fourth (unitRow β a w)
def unitChange (β : Fin n → ℕ) (a : ℝ) (w : Vec n) :=
  (size β:ℝ)*(moment (unitRow β a w)-massUnit (size β))

theorem row_norm (β : Fin n → ℕ) (a : ℝ) (w : Vec n) (he : QI.orth (coeffs β) w)
    (hn : a = 0 ∨ normSq w=1) : normSq (addRow β a w)=size β+a^2 := by
  have hm : a^2*normSq w=a^2 := by rcases hn with h|h <;> simp [h]
  have hh : ∑ i, coeffs β i*w i=0 := he
  simp only [addRow,normSq,add_sq,sum_add_distrib,mul_pow,
    show ∀ i, 2*coeffs β i*(a*w i)=2*a*(coeffs β i*w i) by intros; ring,← mul_sum,hh]
  rw [← normSq,size_norm,← normSq,hm,mul_zero,add_zero]

theorem row_unit (hk : 0 < size β) (he : QI.orth (coeffs β) w)
    (hn : a = 0 ∨ normSq w=1) : normSq (unitRow β a w)=1 := by
  unfold unitRow
  rw [QI.scaled_norm,row_norm _ _ _ he hn,radius,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem radius_sq (β : Fin n → ℕ) (a : ℝ) :
    radius β a^2=1/((size β:ℝ)+a^2) := by
  rw [radius,div_pow,sq_sqrt (by positivity),one_pow]

theorem shrink_sq (hk : 0 < size β) (a : ℝ) :
    shrink β a^2*(1+a^2/size β)=1 := by
  rw [shrink,mul_pow,sq_sqrt (by positivity),radius_sq]
  field_simp

theorem shrink_err (hk : 0 < size β) (a : ℝ) :
    size β*(1-shrink β a) = a^2*shrink β a^2/(1+shrink β a) := by
  have hh := shrink_sq hk a
  have h1 : 0 ≤ shrink β a := by unfold shrink radius; positivity
  rw [add_comm,mul_add,mul_one,← mul_div_assoc] at hh
  have he := (div_eq_iff (by positivity : (size β:ℝ) ≠ 0)).mp
    (eq_sub_of_add_eq hh)
  rw [eq_div_iff (by positivity)]
  linarith only [he]

theorem unitQ_eq (hk : 0 < size β) (w : Vec n) (a : ℝ) :
    unitQ β a w=shrink β a^4*additiveQ β a w := by
  unfold unitQ additiveQ unitRow
  simp only [fourth,mul_pow,← mul_sum]
  rw [shrink,mul_pow,show √(size β:ℝ)^4=(size β:ℝ)^2 by
    rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (by positivity)]]
  field_simp

theorem unitChange_eq (hk : 0 < size β) (w : Vec n) (a : ℝ) :
    unitChange β a w=shrink β a*scaledChange β a w-
      (shrink β a^2/(1+shrink β a)*massUnit (size β))*a^2 := by
  have h1 : moment (unitRow β a w)=radius β a*moment (addRow β a w) := by
    unfold unitRow
    simp only [moment,QI.lin_scaled,abs_mul,abs_of_nonneg
      (by unfold radius; positivity : 0 ≤ radius β a),E_mul]
  have h2 : shrink β a*scaledChange β a w=(size β:ℝ)*moment (unitRow β a w)-
      shrink β a*size β*massUnit (size β) := by
    rw [h1,shrink,scaledChange,massUnit]
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  rw [h2,unitChange,show shrink β a^2/(1+shrink β a)*massUnit (size β)*a^2 =
    a^2*shrink β a^2/(1+shrink β a)*massUnit (size β) by ring,← shrink_err hk]
  ring


theorem shrink_lim (ht : Tendsto (fun i => size (bq i)) F atTop)
    (ha : Tendsto aₙ F (𝓝 0)) : Tendsto (fun i => shrink (bq i) (aₙ i)) F (𝓝 1) := by
  have htop : Tendsto (fun i => (size (bq i):ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp ht
  have hl := (ha.pow 2).div_atTop htop
  have he := ((hl.const_add 1).inv₀ (by norm_num)).sqrt
  rw [add_zero,inv_one,sqrt_one] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [← eq_inv_of_mul_eq_one_left (shrink_sq hi _),sqrt_sq]
  unfold shrink radius
  positivity

theorem Regime.additive_lim (Hr : Regime o bq aₙ W F) :
    Tendsto (fun i => additiveQ (bq i) (aₙ i) (W i)) F (𝓝 1) := by
  have h := (((Hr.additive o).tendsto_zero_of_tendsto Hr.tiny).add Hr.light).add_const 1
  simpa only [zero_add,sub_add_cancel] using h

theorem Regime.unitQ_lim (Hr : Regime o bq aₙ W F) :
    Tendsto (fun i => unitQ (bq i) (aₙ i) (W i)) F (𝓝 1) := by
  have h := ((shrink_lim Hr.grow Hr.small).pow 4).mul Hr.additive_lim
  rw [one_pow,one_mul] at h
  apply h.congr'
  filter_upwards [Hr.pos] with i hi
  exact (unitQ_eq hi _ _).symm

theorem Regime.fourth_lim (Hr : Regime o bq aₙ W F) :
    Tendsto (fun i => fourth (unitRow (bq i) (aₙ i) (W i))) F (𝓝 0) := by
  apply (Hr.unitQ_lim.div_atTop Hr.top).congr'
  filter_upwards [Hr.pos] with i hi
  rw [unitQ,mul_div_cancel_left₀ _ (by positivity)]

theorem Regime.q_change (Hr : Regime o bq aₙ W F) (o' : Bool) :
    (fun i => unitQ (bq i) (aₙ i) (W i)-1-theta (bq i))
      =o[F] (fun i => scale o' (bq i) (aₙ i)) := by
  let q := fun i => additiveQ (bq i) (aₙ i) (W i)
  let y := fun i => shrink (bq i) (aₙ i)^2
  have hy : Tendsto y F (𝓝 1) := by
    have h := (shrink_lim Hr.grow Hr.small).pow 2
    rwa [one_pow] at h
  have hh := ((hy.mul (hy.const_add 1)).mul Hr.additive_lim).div_atTop Hr.top
  have hs : ∀ᶠ i in F, |aₙ i^2| ≤ 1*scale o' (bq i) (aₙ i) := by
    filter_upwards [Hr.nn,Hr.small.eventually_le_const zero_lt_one] with i ha hb
    rw [abs_of_nonneg (sq_nonneg _),one_mul]
    exact scale_sq _ _ ha hb
  apply ((Hr.additive o').sub (small_times hh hs)).congr' _ EventuallyEq.rfl
  filter_upwards [Hr.pos] with i hi
  rw [unitQ_eq hi]
  have he := shrink_sq hi (aₙ i)
  change y i*(1+aₙ i^2/(size (bq i):ℝ))=1 at he
  have hx : shrink (bq i) (aₙ i)^4=y i^2 := by unfold y; ring
  rw [hx]
  change q i-1-theta (bq i)-_ = _*q i-1-theta (bq i)
  rw [show y i*(1+y i)*q i/(size (bq i):ℝ)*aₙ i^2 =
      (y i*(aₙ i^2/(size (bq i):ℝ)))*(1+y i)*q i by ring]
  rw [mul_add,mul_one] at he
  rw [eq_sub_of_add_eq' he]
  ring

end SmallCaps.Grid

