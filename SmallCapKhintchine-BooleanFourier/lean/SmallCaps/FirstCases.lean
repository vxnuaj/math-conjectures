import SmallCaps.FirstSigned
import SmallCaps.ChowStrict

/-! Boundary cases and the exact coordinates used in the Boolean proof. -/
noncomputable section
namespace SmallCaps
open Finset Real
variable {n k : ℕ} {θ b p t : ℝ} {f : Cube n → ℝ} {i : Fin n}

namespace Chow

theorem influence_reflect (f : Cube n → ℝ) (w : Vec n) (i : Fin n) :
    influence (f ∘ reflect w) i = influence f i := by
  have h (x : Cube n) : reflect w (flip i x) = flip i (reflect w x) := by
    funext j
    by_cases h : j = i
    · subst j
      by_cases hw : 0 ≤ w i <;> simp [reflect,flip,hw]
    simp [reflect,flip,h]
  simp only [influence,Function.comp_def,h]
  rw [E,E]
  exact congrArg (fun t : ℝ => t/2^n)
    (Equiv.sum_comp (reflect w) (fun x => if f x = f (flip i x) then (0:ℝ) else 1))

theorem optimal_influence (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : W f ∈ upperBounds (RelaxSet θ)) (i : Fin n) : influence f i = |coeff f i| := by
  obtain ⟨d,hg,-⟩ := optimal_good ht hf hc hz
  rw [← influence_reflect f d,← (coeff_influence hg.1 i).2 hg.2.2.1,← abs_of_nonneg
    (show 0 ≤ coeff (f ∘ reflect d) i by
      rw [(coeff_influence hg.1 i).2 hg.2.2.1]
      exact (abs_nonneg _).trans (coeff_influence hg.1 _).1),reflected,abs_mul]
  simp [show |sg (d i)| = 1 by unfold sg; split <;> norm_num]

theorem zero_constant (hf : boolean f) (hm : Monotone f) (hc : cap (coeff f) 0) :
    ∀ x y, f x = f y := by
  have h (i : Fin n) (x : Cube n) : f x=f (flip i x) := by
    have h₁ := ((coeff_influence hf i).2 hm).symm.trans (abs_nonpos_iff.mp (hc i))
    have h₂ := E_zero (f:=fun y => if f y=f (flip i y) then (0:ℝ) else 1)
      (fun _ => by split <;> norm_num) h₁ x
    split at h₂
    · assumption
    norm_num at h₂
  intro x y
  have change (s : Finset (Fin n)) : f (fun i => if i ∈ s then y i else x i) = f x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let z : Cube n := fun j => if j ∈ s then y j else x j
      have hz : f z = f x := ih
      by_cases he : y i = x i
      · rw [← hz]
        congr 1
        funext j
        by_cases hj : j=i <;> simp [z,hj,he]
      rw [← hz,h i z]
      congr 1
      funext j
      by_cases hj : j=i
      · subst j
        have : y i = !(x i) := by cases a : y i <;> cases b : x i <;> simp_all
        simp [z,flip,hi,this]
      simp [z,flip,hj]
  simpa using (change univ).symm

theorem zero_not_balanced (hf : boolean f) (hm : Monotone f) (hc : cap (coeff f) 0) :
    E f ≠ 0 := by
  let x : Cube n := fun _ => true
  have he : f = fun _ => f x := funext fun y => zero_constant hf hm hc y x
  have hu := hf x
  intro h
  rw [he,E_const] at h
  simp [h] at hu

end Chow

namespace Large

/-- The full price inequality, including the possible equality case. -/
theorem plate_price (hf : bounded f) (hb : 1/2 < |coeff f i|) (hu : |coeff f i| < 1) :
    let p := 1-|coeff f i|
    let v := normSq (rem f i)
    v ≤ p-min (p/4) ((1/2-p)^2) ∧
    (p-min (p/4) ((1/2-p)^2) ≤ v → p=1/4 ∧ v=3/16 ∧ Override 3 f) := by
  intro p v
  suffices h : p-min (p/4) ((1/2-p)^2) ≤ v → p=1/4 ∧ v=3/16 ∧ Override 3 f by
    refine ⟨le_of_not_gt ?_,h⟩
    intro hl
    obtain ⟨h₁,h₂,-⟩ := h hl.le
    rw [h₁,h₂] at hl
    norm_num at hl
  intro he
  rcases lt_trichotomy (|coeff f i|) (3/4) with h|h|h
  · have ha : p-(1/2-p)^2 ≤ v := (sub_le_sub_left (min_le_right _ _) _).trans he
    unfold p v at ha
    linarith only [ha,vote_interior hf hb h,rem_mass f i]
  · have hp : p=1/4 := by rw [show p=1-|coeff f i| from rfl,h];norm_num
    have hv : v=3/16 := by
      rw [hp] at he
      norm_num at he
      unfold v at *
      linarith only [he,ratio_bound hf h.ge,h]
    have hcap : cap (coeff f) (3/4) := by
      intro j
      by_cases hj : j=i
      · exact hj ▸ h.le
      linarith only [other_coeff hf hj,h]
    have hw : W f=3/4 := by rw [rem_mass f i,h,← show v=normSq (rem f i) from rfl,hv];norm_num
    refine ⟨hp,hv,((three_classification hf hcap).mp hw).resolve_left ?_⟩
    rintro ⟨a,⟨s,hs,ha⟩,hg⟩
    have hx : f=fun x => sg (block s a x) := by
      funext x
      exact (hg x).trans (lin_flat (by norm_num : (0:ℝ)<3) ha x)
    rw [hx,majority_coeff _ hs (by decide),threeU] at h
    split at h <;> norm_num [show |sg (a i)|=1 by unfold sg;split <;>norm_num] at h
  · have ha : p-p/4 ≤ v := (sub_le_sub_left (min_le_left _ _) _).trans he
    unfold p v at ha
    linarith only [ha,strict_ratio hf h hu]

/-- Oriented Fourier coefficients of either override, including unused bits. -/
theorem Override.coefficients (hf : Override k f) (hp : bits k p) :
    ∃ (i : Fin n) (s : Finset (Fin n)), i ∉ s ∧ s.card=k ∧
      ∀ j, |coeff f j| = if j=i then 1-p else if j∈s then p else 0 := by
  obtain ⟨i,s,w,hi,hs,hw⟩ := hf
  have hbound : bounded f := fun x => (congrArg (|·|) (hw x)).le.trans (sg_bound _)
  obtain ⟨hm,hk⟩ := vote_moments hi w hs hp
  have hz := vote_linear f i s w (k-1)
  have hz' := vote_linear f i s w k
  conv_lhs at hz => arg 1; ext x; rw [hw,sg_mul]
  conv_lhs at hz' => arg 1; ext x; rw [hw,vote_pair hs]
  rw [hm] at hz
  rw [hk] at hz'
  have he : sg (w i)*coeff f i=1-p := by linarith only [hz,hz']
  have hσ (j : Fin n) : |sg (w j)|=1 := by unfold sg; split <;> norm_num
  have hv : |coeff f i| = 1-p := by
    have hh := congrArg (|·|) he
    rw [abs_mul,hσ,one_mul,abs_of_nonneg (by
      rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num : 0 ≤ 1-p)] at hh
    exact hh
  have hx : (∑ j ∈ s, sg (w j)*coeff f j) = ∑ _j ∈ s, p := by
    rw [sum_const,nsmul_eq_mul,hs]
    linarith only [hz,he,congrArg (fun x : ℝ => (k:ℝ)*x) he]
  have hle (j : Fin n) (hj : j∈s) : sg (w j)*coeff f j ≤ p := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,hσ,one_mul]
    linarith only [other_coeff hbound (show j≠i by rintro rfl; contradiction),hv]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hx
  refine ⟨i,s,hi,hs,fun j => ?_⟩
  split
  · next h => rwa [h]
  next h =>
    split
    · next hj =>
        have ha := congrArg (|·|) (hall j hj)
        rw [abs_mul,hσ,one_mul,abs_of_nonneg (by
          rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num : 0 ≤ p)] at ha
        exact ha
    next hj =>
      have hg (x : Cube n) : f (flip j x) = f x := by
        rw [hw,hw,switchVote,switchVote,block_flip hj]
        simp [X,flip,Ne.symm h]
      have ha : 2*coeff f j=0 := by
        rw [coeff,E_pair j]
        simp only [hg,X_flip,mul_neg,add_neg_cancel,E_const]
      rw [abs_eq_zero]
      linarith only [ha]

end Large

namespace Density

theorem fixed_density_gaussian (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : E f=(1-response t)/2) (ht : 263/60 ≤ t) : √(W f) < φ t := by
  by_cases hw : 0 < W f
  · obtain ⟨hn,hz⟩ := normalize hw
    have hc := Tilt.strict_call hn ht
    rw [normal_call (by linarith only [ht])] at hc
    have hm : E (fun x => f x*lin (direction f) x) ≤
        t*E f + E (fun x => max (lin (direction f) x-t) 0) := by
      rw [← E_mul,← E_add]
      apply E_le
      intro x
      have h : f x*(lin (direction f) x-t) ≤ max (lin (direction f) x-t) 0 := by
        rcases le_total (lin (direction f) x) t with h|h
        · exact (mul_nonpos_of_nonneg_of_nonpos (hf x).1 (sub_nonpos.mpr h)).trans
            (le_max_right _ _)
        exact (mul_le_of_le_one_left (sub_nonneg.mpr h) (hf x).2).trans (le_max_left _ _)
      linarith only [h]
    rw [hz,he] at hm
    linarith only [hm,hc]
  rw [sqrt_eq_zero_of_nonpos (not_lt.mp hw)]
  exact φ_pos t

end Density
end SmallCaps
