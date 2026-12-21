import EvenKhintchine.SliceRolle

noncomputable section
namespace EK.Slice
open Real

variable {b : ℝ}

def weight (x : ℝ) := (x^2-1)^2

def basis (A B C D E x : ℝ) :=
  A + x*B + (C+x*D)*(x^2-1) + E*weight x

def basisJet (b A B C D E : ℝ) : Jet b where
  f := basis A B C D E
  g x := B + 2*x*C + (3*x^2-1)*D + 4*x*(x^2-1)*E
  h x := 2*C + 6*x*D + (12*x^2-4)*E
  i x := 6*D + 24*x*E
  j _ := 24*E
  df x _ := by
    unfold basis weight
    convert! (by
      let d := hasDerivAt_id' x
      exact (((d.mul_const B).const_add A).add
        (((d.mul_const D).const_add C).mul ((d.pow 2).sub_const 1))).add
        ((((d.pow 2).sub_const 1).pow 2).const_mul E) : HasDerivAt _ _ x) using 1
    simp only [Pi.pow_apply];ring
  dg x _ := by
    let d := hasDerivAt_id' x
    convert! (((((d.const_mul 2).mul_const C).const_add B).add
      ((((d.pow 2).const_mul 3).sub_const 1).mul_const D)).add
      (((d.const_mul 4).mul ((d.pow 2).sub_const 1)).mul_const E)) using 1
    simp only [Pi.pow_apply];ring
  dh x _ := by
    let d := hasDerivAt_id' x
    convert! ((((d.const_mul 6).mul_const D).const_add (2*C)).add
      ((((d.pow 2).const_mul 12).sub_const 4).mul_const E)) using 1
    ring
  di x _ := by
    convert! (((hasDerivAt_id' x).const_mul 24).mul_const E).const_add (6*D) using 1
    ring

def Jet.mean (r : Jet b) := (r.f 1+r.f (-1))/2
def Jet.first (r : Jet b) := (r.f 1-r.f (-1))/2
def Jet.second (r : Jet b) := (r.g 1-r.g (-1))/4
def Jet.thirdCoeff (r : Jet b) := (r.g 1+r.g (-1)-2*r.first)/4

def Jet.herm (r : Jet b) := basis r.mean r.first r.second r.thirdCoeff 0

def Jet.error (r : Jet b) (e : ℝ) :=
  r.diff (basisJet b r.mean r.first r.second r.thirdCoeff e)

theorem Jet.zeroes (r : Jet b) (e : ℝ) :
    (r.error e).f (-1) = 0 ∧ (r.error e).f 1 = 0 ∧
    (r.error e).g (-1) = 0 ∧ (r.error e).g 1 = 0 := by
  simp only [error,diff,basisJet,basis,mean,first,second,thirdCoeff,weight]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem Jet.coeff_bound (r : Jet b) (hb : 1 ≤ b) {c : ℝ} (h : ∀ x < b, r.i x ≤ 6*c) :
    r.thirdCoeff ≤ c := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := r.zeroes 0
  obtain ⟨x,hx,he⟩ := (r.error 0).third hb a₁ a₂ a₃ a₄
  change r.i x - (6*r.thirdCoeff+24*x*0) = 0 at he
  linarith only [he,h x hx]

theorem Jet.le_herm (r : Jet b) (hb : 1 ≤ b) (h : ∀ x < b, r.j x ≤ 0)
    {y : ℝ} (hy : y ≤ b) : r.f y ≤ r.herm y := by
  obtain ⟨a₁,a₂,_,_⟩ := r.zeroes 0
  by_cases hl : y = -1
  · rw [hl];exact sub_nonpos.mp (le_of_eq a₁)
  by_cases hr : y = 1
  · rw [hr];exact sub_nonpos.mp (le_of_eq a₂)
  let e := (r.f y-r.herm y)/weight y
  have hw : 0 < weight y := sq_pos_of_ne_zero (by
    rw [show y^2-1=(y-1)*(y-(-1)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hr) (sub_ne_zero.mpr hl))
  have he : e*weight y = r.f y-r.herm y := div_mul_cancel₀ _ hw.ne'
  have hz : (r.error e).f y = 0 := by
    simp only [error,diff,basisJet,basis]
    unfold herm basis at he
    linarith only [he]
  obtain ⟨a,b',c,d⟩ := r.zeroes e
  obtain ⟨x,hx,he'⟩ := (r.error e).fourth hb a b' c d hy hl hr hz
  change r.j x-24*e = 0 at he'
  have he₀ : e ≤ 0 := by linarith only [he',h x hx]
  exact sub_nonpos.mp (he ▸ mul_nonpos_of_nonpos_of_nonneg he₀ hw.le)

theorem Jet.residual (r s : Jet b) (hb : 1 ≤ b) (h : ∀ x < b, r.j x ≤ s.j x)
    {y : ℝ} (hy : y ≤ b) :
    r.f y ≤ r.herm y + (s.f y-s.herm y) := by
  have he := (r.diff s).le_herm hb (fun x hx => sub_nonpos.mpr (h x hx)) hy
  simp only [diff,herm,basis,mean,first,second,thirdCoeff] at he ⊢
  linarith only [he]

end EK.Slice
