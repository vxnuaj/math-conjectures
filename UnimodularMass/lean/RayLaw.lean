import RayMass
noncomputable section
open Finset Real
namespace Mass.Rays
variable {t : ℝ} {d a : ℤ}

theorem rayNN (a d : ℤ) (ht : 0 ≤ t) (x : ℤ) : 0 ≤ rayMass a d t x := by
  unfold rayMass geo
  split
  · positivity
  exact le_rfl

theorem raySupport (hd : d = 1 ∨ d = -1) (ht : 0 ≤ t) (x : ℤ) :
    0 < rayMass a d t x ↔ 0 ≤ d*(x-a) ∧ (t = 0 → x = a) := by
  by_cases pos : 0 ≤ d*(x-a)
  · simp only [rayMass,pos,true_and]
    rcases ht.eq_or_lt with rfl|tp
    · by_cases h : x = a
      · simp [geo,h]
      have ne : (d*(x-a)).toNat ≠ 0 := by
        rcases hd with rfl|rfl <;> simp at pos ⊢ <;> omega
      simp [geo,zero_pow ne,h]
    simp only [tp.ne',false_implies,iff_true,geo]
    exact div_pos (pow_pos (div_pos tp (by positivity)) _) (by positivity)
  simp [rayMass,pos]

theorem rayLaw (a : ℤ) (hd : d = 1 ∨ d = -1) (ht : 0 ≤ t) :
    ∃ p : Law, p.p = rayMass a d t ∧ p.mean = (a:ℝ) + d*t ∧
      p.variance = t*(1+t) ∧ HasSum (fun x => negMulLog (p.p x)) (g t) := by
  have nn := rayNN a d ht
  have inter (i j k) (ij : i ≤ j) (jk : j ≤ k)
      (hi : 0 < rayMass a d t i) (hk : 0 < rayMass a d t k) :
      0 < rayMass a d t j := by
    rw [raySupport hd ht] at hi hk ⊢
    rcases hd with rfl|rfl <;> simp at hi hk ⊢ <;> constructor
    all_goals first | omega | intro z; have u := hi.2 z; have v := hk.2 z; omega
  have lc (x) : rayMass a d t (x-1) * rayMass a d t (x+1) ≤ (rayMass a d t x)^2 := by
    rcases (nn (x-1)).eq_or_lt with z|left
    · rw [← z,zero_mul]; exact sq_nonneg _
    rcases (nn (x+1)).eq_or_lt with z|right
    · rw [← z,mul_zero]; exact sq_nonneg _
    have mid := inter (x-1) x (x+1) (by omega) (by omega) left right
    apply (log_le_log_iff (mul_pos left right) (pow_pos mid _)).mp
    rw [log_mul left.ne' right.ne',log_pow,rayLog hd ht _ left.ne',rayLog hd ht _ right.ne',
      rayLog hd ht _ mid.ne']
    push_cast
    exact le_of_eq (by ring)
  let p : Law := ⟨rayMass a d t,nn,raySum a hd t (fun _ p => p) (fun _ => rfl) (geoSum ht),
    inter,lc,(raySecond a hd ht).summable⟩
  have mean : p.mean = (a:ℝ)+d*t := (rayMean a hd ht).tsum_eq
  refine ⟨p,rfl,mean,?_,raySum a hd t (fun _ p => negMulLog p)
    (fun _ => negMulLog_zero) (geoEntropy ht)⟩
  rw [Law.variance,mean]
  exact (rayVariance a hd ht).tsum_eq

/-- The prescribed scalar optimizer is positive except at unattainable points
when its mean lies at an endpoint, where a signed linear test forces zero. -/
structure Fit (J : Set ℤ) (z : ℝ) (p : Law) (a G : ℝ) : Prop where
  mean : p.mean = z
  off : ∀ x, p.p x ≠ 0 → x ∈ J
  lin : ∀ x, p.p x ≠ 0 → log (p.p x) = a*((x:ℝ)-z) - G
  forced : ∀ x ∈ J, p.p x = 0 →
    (z < x ∧ ∀ y ∈ J, z ≤ y) ∨ ((x:ℝ) < z ∧ ∀ y ∈ J, (y:ℝ) ≤ z)

theorem fitRay (a : ℤ) (hd : d = 1 ∨ d = -1) (ht : 0 ≤ t) :
    ∃ p : Law, Fit {x | 0 ≤ d*(x-a)} (a+d*t) p (d*log (t/(1+t))) (g t) ∧
      p.variance = t*(1+t) ∧ HasSum (fun x => negMulLog (p.p x)) (g t) := by
  obtain ⟨p,e,m,v,h⟩ := rayLaw a hd ht
  refine ⟨p,⟨m,fun x nz => ?_,fun x nx => ?_,?_⟩,v,h⟩
  · rw [e] at nz
    exact ((raySupport hd ht x).mp ((rayNN a d ht x).lt_of_ne nz.symm)).1
  · rw [e] at nx ⊢
    exact rayLog hd ht _ nx
  intro x hx z
  have bad : ¬ (t = 0 → x = a) := fun c =>
    ((raySupport hd ht x).mpr ⟨hx,c⟩).ne' (e ▸ z)
  push Not at bad
  obtain ⟨rfl,ne⟩ := bad
  rcases hd with rfl|rfl
  · left
    simp at hx ⊢
    exact hx.lt_of_ne ne.symm
  right
  simp at hx ⊢
  exact hx.lt_of_ne ne

end Mass.Rays
