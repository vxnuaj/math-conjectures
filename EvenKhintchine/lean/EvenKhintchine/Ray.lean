import EvenKhintchine.Central
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.SuccPred.IntervalSucc

noncomputable section
namespace EK.Transition
open Real MeasureTheory Set
variable {m k j : ℕ} {p x : ℝ} {f g : ℝ → ℝ}

def edge (k : ℕ) := (k:ℝ) * π + π/2
def center (k : ℕ) := ((k+1:ℕ):ℝ) * π
def lobe (k : ℕ) := Ioc (edge k) (edge (k+1))
def window (m : ℕ) := Ioc (-(√m*π/2)) (√m*π/2)
def cell (m k : ℕ) (f : ℝ → ℝ) := √m * ∫ t in lobe k, f t
def ray (m j : ℕ) (f : ℝ → ℝ) := √m * ∫ t in Ioi (edge j), f t
def weigh (p : ℝ) (f : ℝ → ℝ) := fun x => Minor.wt p x * f x
def outer (m j : ℕ) (p : ℝ) (f : ℝ → ℝ) := ray m j (weigh p f)
def power (m : ℕ) (z : ℝ) := fun x => |cos (z*x)|^m
def zoom (m k : ℕ) (t : ℝ) := t / √m + center k

theorem power_cont (m : ℕ) (z : ℝ) : Continuous (power m z) := by unfold power;fun_prop

theorem power_le (m : ℕ) (z x : ℝ) : |power m z x| ≤ 1 := by
  rw [power,abs_of_nonneg (by positivity : 0 ≤ |cos (z*x)|^m)]
  exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)

theorem edge_ge (k : ℕ) : (k:ℝ)+1 ≤ edge k := by
  unfold edge
  nlinarith [pi_gt_three,Nat.cast_nonneg (α:=ℝ) k]

theorem edge_one (k : ℕ) : 1 ≤ edge k := by linarith [edge_ge k,Nat.cast_nonneg (α:=ℝ) k]

theorem edge_mono : Monotone edge := by
  intro i j h;unfold edge;gcongr

theorem edge_add (k : ℕ) : edge (k+1) = edge k + π := by unfold edge;push_cast;ring

theorem lobe_mem (hx : x ∈ lobe k) : (k:ℝ)+1 ≤ x ∧ |x-center k| ≤ π/2 := by
  refine ⟨(edge_ge _).trans hx.1.le,abs_le.mpr ?_⟩
  unfold lobe edge at hx
  unfold center
  push_cast at *
  constructor <;> linarith [hx.1,hx.2]

theorem lobe_zoom (hm : 0 < m) (k : ℕ) {t : ℝ} (ht : t ∈ window m) :
    zoom m k t ∈ lobe k := by
  have hs : 0 < √m := by positivity
  have h1 : -π/2 < t/√m := by rw [lt_div_iff₀ hs];linarith only [ht.1]
  have h2 : t/√m ≤ π/2 := by rw [div_le_iff₀ hs];linarith only [ht.2]
  unfold zoom center lobe edge
  push_cast
  constructor <;> linarith

theorem cell_zoom (hm : 0 < m) (k : ℕ) (f : ℝ → ℝ) :
    cell m k f = ∫ t, (window m).indicator (fun t => f (zoom m k t)) t := by
  have hs : 0 < √m := by positivity
  have hl : -(√m*π/2)/√m + center k = edge k := by
    unfold center edge;push_cast;field_simp;ring
  have hr : √m*π/2/√m + center k = edge (k+1) := by
    unfold center edge;push_cast;field_simp;ring
  rw [integral_indicator (show MeasurableSet (window m) from measurableSet_Ioc)]
  unfold window zoom
  rw [← intervalIntegral.integral_of_le (by linarith [show 0 < √m*π by positivity]),
    intervalIntegral.integral_comp_div_add f hs.ne',hl,hr,smul_eq_mul,
    intervalIntegral.integral_of_le (edge_mono (Nat.le_succ _))]
  rfl

theorem lobe_cover (j : ℕ) : (⋃ k : ℕ, lobe (j+k)) = Ioi (edge j) := by
  let F k := edge (j+k)
  have hh : ¬BddAbove (Set.range F) := by
    rintro ⟨b,hb⟩
    obtain ⟨k,hk⟩ := exists_nat_gt b
    have h := hb (mem_range_self k)
    unfold F at h
    have he := edge_ge (j+k)
    push_cast at he
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  simpa [F,lobe,Order.succ_eq_add_one,Nat.add_assoc] using
    iUnion_Ioc_map_succ_eq_Ioi (f:=F) (fun k => edge_mono (by simp)) hh

theorem ray_sum (m j : ℕ) (h : IntegrableOn f (Ioi (edge j))) :
    HasSum (fun k => cell m (j+k) f) (ray m j f) := by
  have hd : Pairwise (Function.onFun Disjoint fun k : ℕ => lobe (j+k)) := by
    intro a b h
    rcases lt_or_gt_of_ne h with hh|hh
    · exact Ioc_disjoint_Ioc_of_le (edge_mono (by omega : j+a+1 ≤ j+b))
    · exact (Ioc_disjoint_Ioc_of_le (edge_mono (by omega : j+b+1 ≤ j+a))).symm
  have hs := hasSum_integral_iUnion (s:=fun k => lobe (j+k)) (fun _ => measurableSet_Ioc)
    hd (f:=f) (μ:=volume) (by rwa [lobe_cover])
  rw [lobe_cover] at hs
  exact hs.mul_left _

theorem ray_split (m j : ℕ) (h : IntegrableOn f (Ioi (edge j))) :
    ray m j f = cell m j f + ray m (j+1) f := by
  have hj := edge_mono (Nat.le_succ j)
  have hs := setIntegral_union (Ioc_disjoint_Ioi_same (a:=edge j) (b:=edge (j+1)))
    measurableSet_Ioi (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi hj))
  rw [Ioc_union_Ioi_eq_Ioi hj] at hs
  unfold ray cell lobe;rw [hs,mul_add]

theorem wt_le {s : ℝ} (hp : s ≤ p+1) (hx : 1 ≤ x) :
    Minor.wt p x ≤ x^(-s) := by
  exact rpow_le_rpow_of_exponent_le hx (by linarith : -1-p ≤ -s)

theorem weigh_int (j : ℕ) (hp : 0 < p) (hf : Measurable f) {C : ℝ}
    (h : ∀ x, |f x| ≤ C) : IntegrableOn (weigh p f) (Ioi (edge j)) := by
  have he : 0 < edge j := by linarith [edge_one j]
  apply ((integrableOn_Ioi_rpow_of_lt (by linarith : -1-p < -1) he).integrable.mul_const C).mono'
    (by unfold weigh Minor.wt;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := he.trans hx
  rw [weigh,Minor.wt,norm_eq_abs,abs_mul,abs_of_pos (rpow_pos_of_pos hx' _)]
  exact mul_le_mul_of_nonneg_left (h x) (by positivity)

theorem outer_sub (m j : ℕ) (hp : 0 < p) (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    outer m j p (fun x => f x-g x) = outer m j p f - outer m j p g := by
  unfold outer ray
  rw [← mul_sub,← integral_sub (weigh_int j hp hf hf') (weigh_int j hp hg hg')]
  simp only [weigh,mul_sub]
end EK.Transition
