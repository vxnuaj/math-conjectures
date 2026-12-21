import Geometric
noncomputable section
open Finset Real
namespace Mass.Rays
variable {t : ℝ} {d a : ℤ}

/-- Integer isometry from the standard ray to a translated ray in either orientation. -/
def rayAt (a d : ℤ) (k : ℕ) := a + d*k
def rayMass (a d : ℤ) (t : ℝ) (x : ℤ) :=
  if 0 ≤ d*(x-a) then geo t (d*(x-a)).toNat else 0

theorem direction (hd : d = 1 ∨ d = -1) : d*d = 1 := by rcases hd with rfl|rfl <;> norm_num

theorem rayValue (a : ℤ) (hd : d = 1 ∨ d = -1) (t : ℝ) (k : ℕ) :
    rayMass a d t (rayAt a d k) = geo t k := by
  rw [rayMass,rayAt,add_sub_cancel_left,← mul_assoc,direction hd,one_mul]
  simp

theorem raySum (a : ℤ) (hd : d = 1 ∨ d = -1) (t : ℝ)
    (F : ℤ → ℝ → ℝ) (off : ∀ x, F x 0 = 0) {v : ℝ}
    (h : HasSum (fun k => F (rayAt a d k) (geo t k)) v) :
    HasSum (fun x => F x (rayMass a d t x)) v := by
  have inj : Function.Injective (rayAt a d) := by
    intro k m e
    unfold rayAt at e
    rcases hd with rfl|rfl <;> simp_all
  apply (inj.hasSum_iff _).mp
  · simpa only [Function.comp_def,rayValue a hd] using h
  intro x hx
  have neg : ¬0 ≤ d*(x-a) := by
    intro nn
    apply hx
    exact ⟨(d*(x-a)).toNat,by rw [rayAt,Int.toNat_of_nonneg nn,← mul_assoc,direction hd,
      one_mul,add_sub_cancel]⟩
  rw [rayMass,if_neg neg,off]

theorem rayMean (a : ℤ) (hd : d = 1 ∨ d = -1) (ht : 0 ≤ t) :
    HasSum (fun x : ℤ => (x:ℝ) * rayMass a d t x) ((a:ℝ)+d*t) := by
  apply raySum a hd t (fun x p => x*p) (fun _ => mul_zero _)
  have h := ((geoSum ht).mul_left (a:ℝ)).add ((geoMean ht).mul_left (d:ℝ))
  simpa only [rayAt,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc,mul_one] using h

theorem raySecond (a : ℤ) (hd : d = 1 ∨ d = -1) (ht : 0 ≤ t) :
    HasSum (fun x : ℤ => (x:ℝ)^2 * rayMass a d t x)
      ((a:ℝ)^2 + (2*a*d)*t + (d:ℝ)^2*(t*(1+2*t))) := by
  apply raySum a hd t (fun x p => (x:ℝ)^2*p) (fun _ => mul_zero _)
  have h := (((geoSum ht).mul_left ((a:ℝ)^2)).add ((geoMean ht).mul_left (2*(a:ℝ)*d))).add
    ((geoSecond ht).mul_left ((d:ℝ)^2))
  rw [mul_one] at h
  convert h using 1 <;> try rfl
  funext k
  simp only [rayAt,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  ring

theorem rayVariance (a : ℤ) (hd : d = 1 ∨ d = -1) (ht : 0 ≤ t) :
    HasSum (fun x : ℤ => ((x:ℝ)-(a+d*t))^2 * rayMass a d t x) (t*(1+t)) := by
  apply raySum a hd t (fun x p => ((x:ℝ)-(a+d*t))^2*p) (fun _ => mul_zero _)
  have h := ((geoSecond ht).sub ((geoMean ht).mul_left (2*t))).add ((geoSum ht).mul_left (t^2))
  rw [show t*(1+2*t)-2*t*t+t^2*1 = t*(1+t) by ring] at h
  convert h using 1 <;> try rfl
  funext k
  simp only [rayAt,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rcases hd with rfl|rfl <;> push_cast <;> ring

theorem rayLog (hd : d = 1 ∨ d = -1) (ht : 0 ≤ t) (x : ℤ) (nz : rayMass a d t x ≠ 0) :
    log (rayMass a d t x) = d*log (t/(1+t))*((x:ℝ)-(a+d*t)) - g t := by
  have le : 0 ≤ d*(x-a) := by_contra fun e => nz (if_neg e)
  rw [rayMass,if_pos le] at nz ⊢
  rw [geoLog ht _ nz,← Int.cast_natCast,Int.toNat_of_nonneg le]
  rcases hd with rfl|rfl <;> push_cast <;> ring
end Mass.Rays
