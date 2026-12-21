import Parity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.MeanInequalities

noncomputable section
open Matrix Finset Filter
open scoped Matrix ComplexConjugate
namespace Mass
variable {r n N : ℕ}
abbrev R (N : ℕ) := ZMod (N+1)
abbrev Grid (N r : ℕ) := Fin r → R N

def chi (t : R N) (a : ℤ) : ℂ := ZMod.stdAddChar (t * (a : R N))
def phase (t : Grid N r) (x : Vec r) : ℂ := ∏ i, chi (t i) (x i)
def freq (A : Mat r n) (t : Grid N r) (i : Fin n) : R N :=
  ∑ j, t j * (A j i : R N)
def phi (p : Law) (l u : ℤ) (t : R N) : ℂ :=
  ∑ k ∈ Icc l u, (p.p k : ℂ) * chi t k
def transform (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (t : Grid N r) : ℂ :=
  ∑ y ∈ outputs A l u, (mass A p y : ℂ) * phase t y

theorem chi_sum {ι : Type} (s : Finset ι) (g : ι → R N) :
    ZMod.stdAddChar (∑ i ∈ s, g i) = ∏ i ∈ s, ZMod.stdAddChar (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul,ih]

theorem phaseAction (A : Mat r n) (t : Grid N r) (x : Vec n) :
    phase t (A *ᵥ x) = ∏ i, chi (freq A t i) (x i) := by
  simp only [phase,chi,freq,mulVec,dotProduct,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,
    chi_sum, mul_assoc]
  exact Finset.prod_comm

theorem transformProd {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (A : Mat r n) (t : Grid N r) :
    transform A p l u t = ∏ i, phi (p i) (l i) (u i) (freq A t i) := by
  let f (x : Vec n) := (joint p x : ℂ) * phase t (A *ᵥ x)
  have e : transform A p l u t = ∑ x ∈ Icc l u, f x := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := A.mulVec) (t := outputs A l u)
      (fun x hx => mem_image_of_mem _ hx) f)
    apply sum_congr rfl
    intro y _
    rw [h.event,count,fiber,Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro x hx
    unfold f
    rw [(mem_filter.mp hx).2]
    rfl
  rw [e]
  unfold phi
  rw [prod_univ_sum (fun i => Icc (l i) (u i))
    (fun i k => ((p i).p k : ℂ) * chi (freq A t i) k)]
  simp only [f,phaseAction,joint,Complex.ofReal_prod,prod_mul_distrib]
  rfl

theorem phaseDiff (t : Grid N r) (x y : Vec r) :
    phase t x * conj (phase t y) = phase t (x-y) := by
  simp only [phase,map_prod,← prod_mul_distrib,chi,Pi.sub_apply,sub_eq_add_neg,Int.cast_add,Int.cast_neg,mul_add,mul_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

theorem ortho (x : Vec r) (N : ℕ) :
    ∑ t : Grid N r, phase t x =
      if (∀ i, (x i : R N) = 0) then ((N+1:ℕ):ℂ)^r else 0 := by
  classical
  have e := prod_univ_sum (fun _ : Fin r => (univ : Finset (R N)))
    (fun i t => chi t (x i))
  rw [Fintype.piFinset_univ] at e
  unfold phase
  rw [← e]
  simp only [chi,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (N+1)),ZMod.card]
  split
  · rename_i h; simp [h]
  · rename_i h; push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem exactOrtho (x : Vec r) :
    ∀ᶠ N : ℕ in atTop, ∑ t : Grid N r, phase t x =
      if x = 0 then ((N+1:ℕ):ℂ)^r else 0 := by
  by_cases hx : x = 0
  · filter_upwards with N; simp [ortho,hx]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  filter_upwards [eventually_ge_atTop (x i).natAbs] with N h
  rw [ortho,if_neg hx,if_neg]
  intro he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (he i)
  have := Int.natAbs_le_of_dvd_ne_zero hd hi
  omega

theorem inversion {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (A : Mat r n) :
    ∀ᶠ N : ℕ in atTop, ∑ t : Grid N r, transform A p l u t =
      ((N+1:ℕ):ℂ)^r * (mass A p 0 : ℂ) := by
  filter_upwards [(eventually_all_finset (outputs A l u)).mpr
    (fun x _ => exactOrtho x)] with N hn
  unfold transform
  rw [sum_comm]
  rw [← sum_ite_eq' (outputs A l u) 0 (fun x => ((N+1:ℕ):ℂ)^r * (mass A p x : ℂ)) |>.trans
    (show (if (0:Vec r) ∈ outputs A l u then ((N+1:ℕ):ℂ)^r * (mass A p 0 : ℂ) else 0) = ((N+1:ℕ):ℂ)^r * (mass A p 0 : ℂ)
      from by split; rfl; rename_i he; simp [h.off A 0 he])]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum,hn x hx]
  split <;> simp [mul_comm]

theorem parseval {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (A : Mat r n) :
    ∀ᶠ N : ℕ in atTop, ∑ t : Grid N r, ∏ i, ‖phi (p i) (l i) (u i) (freq A t i)‖^2 =
      ((N+1:ℕ):ℝ)^r * collision A p l u := by
  let Y := outputs A l u
  filter_upwards [(eventually_all_finset Y).mpr fun x _ =>
    (eventually_all_finset Y).mpr fun y _ => exactOrtho (x-y)] with N hn
  apply Complex.ofReal_injective
  simp only [Finset.prod_pow,← norm_prod,← transformProd h A]
  simp only [Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_natCast,collision]
  simp only [transform,map_sum,map_mul, Complex.conj_ofReal,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,sum_eq_single_of_mem x hx]
  · simp only [mul_mul_mul_comm (mass A p x : ℂ) (phase _ x) _ _,phaseDiff,← mul_sum,
      hn x hx x hx]
    rw [if_pos (sub_self x)]
    push_cast; ring
  · intro y hy ne
    simp only [mul_mul_mul_comm (mass A p x : ℂ) (phase _ x) _ _,phaseDiff,← mul_sum,
      hn x hx y hy,if_neg (sub_ne_zero.mpr ne.symm), mul_zero]

theorem gridBasis {A : Mat r n} (tu : A.IsTotallyUnimodular)
    {s : Finset (Fin n)} (hs : s ∈ bases A) (g : Fin n → R N → ℝ) :
    ∑ t : Grid N r, ∏ i ∈ s, g i (freq A t i) = ∏ i ∈ s, ∑ a, g i a := by
  obtain ⟨hc,f,ef,ne⟩ := mem_filter.mp hs
  have inj : Set.InjOn f (↑(univ : Finset (Fin r))) := card_image_iff.mp
    (by rw [ef,(mem_powersetCard.mp hc).2,card_univ,Fintype.card_fin])
  let M := (A.submatrix id f)ᵀ.map (Int.castRingHom (R N))
  have unit : IsUnit M := by
    rw [isUnit_iff_isUnit_det,show M.det = _ from
      ((Int.castRingHom (R N)).map_det (A.submatrix id f)ᵀ).symm,det_transpose]
    obtain ⟨a,ha⟩ := (isTotallyUnimodular_iff A).mp tu r id f
    rw [← ha] at ne ⊢
    cases a with
    | zero => exact (ne rfl).elim
    | pos => simp
    | neg => simp
  let E := Equiv.ofBijective M.mulVec
    (Finite.injective_iff_bijective.mp (mulVec_injective_of_isUnit unit))
  have he (t : Grid N r) (i : Fin r) : E t i = freq A t (f i) := by
    change (M *ᵥ t) i = _
    simp [M,mulVec,dotProduct,freq,mul_comm]
  simp only [← ef,prod_image inj,← he]
  rw [Equiv.sum_comp E (fun t => ∏ i, g (f i) (t i))]
  simpa only [Fintype.piFinset_univ] using
    (prod_univ_sum (fun _ : Fin r => (univ : Finset (R N))) (fun i a => g (f i) a)).symm
end Mass
