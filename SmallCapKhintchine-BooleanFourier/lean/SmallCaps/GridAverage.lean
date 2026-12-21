import SmallCaps.InverseSharp

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}

/-! Fourier inversion on a single period of a parity class. -/
def arc := Set.Ioo (0:ℝ) (π/2)
def avg (f : ℝ → ℝ) := 2/π * ∫ t in (0:ℝ)..π/2, f t

def Intg (f : ℝ → ℝ) := IntervalIntegrable f volume 0 (π/2)
structure Law (f : ℝ → ℝ) (a : ℝ) : Prop where
  int : Intg f
  eq : avg f = a

theorem intg_of_cont (h : Continuous f) : Intg f := h.intervalIntegrable _ _

theorem avg_eq (h : ∀ t ∈ arc, f t = g t) : avg f = avg g := by
  unfold avg
  rw [intervalIntegral.integral_congr_Ioo_of_le (by positivity) h]

theorem Intg.congr (h : Intg f) (he : ∀ t ∈ arc, f t = g t) : Intg g := by
  unfold Intg
  apply IntervalIntegrable.congr_ae h
  rw [Set.uIoc_of_le (by positivity : 0 ≤ π/2)]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono he

theorem Law.congr (h : Law f a) (he : ∀ t ∈ arc, f t = g t) (h' : a = b) : Law g b :=
  ⟨h.int.congr he, (avg_eq he).symm.trans (h.eq.trans h')⟩

theorem avg_add (hf : Intg f) (hg : Intg g) :
    avg (fun t => f t+g t) = avg f+avg g := by
  rw [avg,intervalIntegral.integral_add hf hg,mul_add]
  rfl

theorem avg_sub (hf : Intg f) (hg : Intg g) :
    avg (fun t => f t-g t) = avg f-avg g := by
  rw [avg,intervalIntegral.integral_sub hf hg,mul_sub]
  rfl

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) :
    avg (fun t => a*f t) = a*avg f := by
  rw [avg,intervalIntegral.integral_const_mul,mul_left_comm]
  rfl

theorem Law.add (hf : Law f a) (hg : Law g b) :
    Law (fun t => f t+g t) (a+b) :=
  ⟨hf.int.add hg.int,by rw [avg_add hf.int hg.int,hf.eq,hg.eq]⟩

theorem Law.sub (hf : Law f a) (hg : Law g b) :
    Law (fun t => f t-g t) (a-b) :=
  ⟨hf.int.sub hg.int,by rw [avg_sub hf.int hg.int,hf.eq,hg.eq]⟩

theorem Law.mul (hf : Law f a) (b : ℝ) : Law (fun t => b*f t) (b*a) :=
  ⟨hf.int.const_mul b,by rw [avg_mul,hf.eq]⟩

theorem constant (a : ℝ) : Law (fun _ => a) a := by
  refine ⟨intg_of_cont continuous_const,?_⟩
  rw [avg,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

theorem Law.cube (F : Cube n → ℝ → ℝ) (G : Cube n → ℝ)
    (h : ∀ x, Law (F x) (G x)) : Law (fun t => E fun x => F x t) (E G) := by
  have hi (x) := (h x).int
  refine ⟨intervalIntegrable_E F hi,?_⟩
  rw [avg,interval_E F hi,← E_mul]
  exact congrArg E (funext fun x => (h x).eq)


theorem Law.le (hf : Law f a) (hg : Law g b) (h : ∀ t ∈ arc, f t ≤ g t) :
    a ≤ b := by
  rw [← hf.eq,← hg.eq,avg,avg]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo
    (by positivity) hf.int hg.int h) (by positivity)

theorem Law.bound (hf : Law f a) (hg : Law g b) (h : ∀ t ∈ arc, |f t| ≤ g t) :
    |a| ≤ b := by
  rw [abs_le]
  have hh := (hf.mul (-1)).le hg (fun t ht => by simpa using (neg_le_abs _).trans (h t ht))
  exact ⟨by linarith only [hh],hf.le hg (fun t ht => (le_abs_self _).trans (h t ht))⟩

theorem sin_pos (ht : t ∈ arc) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht.1 (by linarith only [ht.2,pi_pos])

theorem cos_pos (ht : t ∈ arc) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith only [ht.1,pi_pos],ht.2⟩

theorem integer_cos (j : ℤ) (hj : j ≠ 0) :
    Law (fun t => cos (2*(j:ℝ)*t)) 0 := by
  have hp : 2*(j:ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero (by decide : (2:ℤ) ≠ 0) hj
  have h (t : ℝ) : HasDerivAt (fun u => sin (2*j*u)/(2*j)) (cos (2*j*t)) t := by
    convert (((hasDerivAt_id' t).const_mul (2*(j:ℝ))).sin.div_const (2*j)) using 1 <;> try rfl
    simp [hp]
  refine ⟨intg_of_cont (by fun_prop),?_⟩
  rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show 2*(j:ℝ)*(π/2)=j*π by ring,sin_int_mul_pi]
  simp

end SmallCaps.Grid

