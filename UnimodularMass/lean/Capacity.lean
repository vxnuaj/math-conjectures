import Moments
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Finset Real Filter Matrix
open scoped Topology Matrix
namespace Mass
variable {n r : ℕ}

abbrev Param (n : ℕ) := Fin n → ℝ
def means (p : Fin n → Law) : Param n := fun i => (p i).mean

def tilt (p : Fin n → Law) (a : Param n) (x : Vec n) :=
  joint p x * exp (a ⬝ᵥ (liftV x - means p))

def part (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (a : Param n) :=
  ∑ x ∈ fiber A (Icc l u) b, tilt p a x

theorem expMin {ι : Type} [Fintype ι] (F : Param n →ₗ[ℝ] (ι → ℝ))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (bound : ∀ i : ι, ∃ d : ℝ, 0 < d ∧ ∀ a : Param n, ∀ B : ℝ,
      (∀ j, F a j ≤ B) → -d * F a i ≤ B) :
    ∃ a, ∀ t, ∑ i, w i * exp (F a i) ≤ ∑ i, w i * exp (F t i) := by
  classical
  let g := fun x : ι → ℝ => ∑ i, w i * exp (x i)
  choose d hd low using bound
  let B := ∑ i, |log (g 0 / w i)|
  let L := fun i => -B / d i
  let U := fun _ : ι => B
  have box (t : Param n) (ht : g (F t) ≤ g 0) : F t ∈ Set.Icc L U := by
    have h (i) : F t i ≤ B := by
      have e : w i * exp (F t i) ≤ g 0 := le_trans
        (single_le_sum (s := univ) (f := fun j => w j * exp (F t j))
          (fun j _ => (mul_pos (hw j) (exp_pos _)).le) (mem_univ i)) ht
      have e' : exp (F t i) ≤ g 0 / w i := (le_div_iff₀ (hw i)).mpr (by rwa [mul_comm])
      have H := log_le_log (exp_pos _) e'
      rw [log_exp] at H
      exact H.trans ((le_abs_self _).trans (single_le_sum (f := fun j => |log (g 0 / w j)|)
        (fun _ _ => abs_nonneg _) (mem_univ i)))
    exact ⟨fun i => (div_le_iff₀ (hd i)).mpr (by linarith [low i t B h]),h⟩
  have c : Continuous g := by unfold g; fun_prop
  let T := Set.Icc L U ∩ (LinearMap.range F : Set (ι → ℝ))
  have ct : IsCompact T := isCompact_Icc.inter_right (LinearMap.range F).closed_of_finiteDimensional
  have z : (0 : ι → ℝ) ∈ T := ⟨by simpa using box 0 (by simp),Submodule.zero_mem _⟩
  obtain ⟨x,hx,m⟩ := ct.exists_isMinOn ⟨0,z⟩ c.continuousOn
  obtain ⟨a,rfl⟩ := hx.2
  refine ⟨a,fun t => ?_⟩
  rcases le_total (g (F t)) (g 0) with e|e
  · exact m ⟨box t e, t, rfl⟩
  exact (m z).trans e

theorem affineBound {A : Mat r n} (tu : A.IsTotallyUnimodular) {l u : Vec n}
    {b : Vec r} (a z : Param n) (C : ℝ)
    (h : ∀ x ∈ fiber A (Icc l u) b, a ⬝ᵥ (liftV x - z) ≤ C)
    {v : Param n} (hv : v ∈ boxFiber A l u b) : a ⬝ᵥ (v-z) ≤ C := by
  rw [← integralHull tu] at hv
  have lin : IsLinearMap ℝ (fun t => a ⬝ᵥ t) :=
    ⟨fun x y => dotProduct_add _ _ _,fun c x => dotProduct_smul c a x⟩
  have e : liftV '' (↑(fiber A (Icc l u) b) : Set (Vec n)) ⊆
      {t | a ⬝ᵥ t ≤ C + a ⬝ᵥ z} := by
    rintro _ ⟨x,hx,rfl⟩
    have H := h x hx
    rw [dotProduct_sub] at H
    exact sub_le_iff_le_add.mp H
  rw [dotProduct_sub,sub_le_iff_le_add]
  exact convexHull_min e (convex_halfSpace_le lin _) hv

namespace SupportBox
variable {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
include h

theorem endpoints (i : Fin n) : l i ≤ u i := by
  by_contra! e
  have a := h.coord i
  rw [Icc_eq_empty_of_lt e,sum_empty] at a
  exact zero_ne_one a

theorem positive (i : Fin n) (k : ℤ) (hk : k ∈ Icc (l i) (u i)) : 0 < (p i).p k :=
  (h.site i).pos _ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2

theorem jointPos {x : Vec n} (hx : x ∈ Icc l u) : 0 < joint p x :=
  prod_pos fun i _ => h.positive i _ (Fintype.mem_piFinset.mp hx i)

theorem meanEq (i : Fin n) :
    means p i = ∑ k ∈ Icc (l i) (u i), (k:ℝ) * (p i).p k :=
  tsum_eq_sum fun k hk => by rw [h.outside i k hk,mul_zero]

theorem interior (i : Fin n) :
    ((l i:ℝ) < means p i ∧ means p i < (u i:ℝ)) ∨ (l i = u i ∧ means p i = l i) := by
  rw [h.meanEq i]
  rcases (h.endpoints i).eq_or_lt with e | e
  · have a := h.coord i
    simp [e] at a
    simp [e,a]
  left
  constructor
  · calc
      _ = ∑ k ∈ Icc (l i) (u i), (l i:ℝ) * (p i).p k := by rw [← mul_sum,h.coord,mul_one]
      _ < _ := by
        apply sum_lt_sum
        · exact fun k hk => mul_le_mul_of_nonneg_right
            (Int.cast_le.mpr (mem_Icc.mp hk).1) ((p i).nonneg k)
        exact ⟨u i,right_mem_Icc.mpr e.le,mul_lt_mul_of_pos_right (Int.cast_lt.mpr e)
          (h.positive _ _ (right_mem_Icc.mpr e.le))⟩
  · calc
      _ < ∑ k ∈ Icc (l i) (u i), (u i:ℝ) * (p i).p k := by
        apply sum_lt_sum
        · exact fun k hk => mul_le_mul_of_nonneg_right
            (Int.cast_le.mpr (mem_Icc.mp hk).2) ((p i).nonneg k)
        exact ⟨l i,left_mem_Icc.mpr e.le,mul_lt_mul_of_pos_right (Int.cast_lt.mpr e)
          (h.positive _ _ (left_mem_Icc.mpr e.le))⟩
      _ = _ := by rw [← mul_sum,h.coord,mul_one]

variable {A : Mat r n} {b : Vec r}

theorem reflected (hb : Central A p b) {x : Vec n} (hx : x ∈ fiber A (Icc l u) b) :
    ∃ d : ℝ, 0 < d ∧ means p + d • (means p - liftV x) ∈ boxFiber A l u b := by
  have near (i : Fin n) : ∀ᶠ d : ℝ in 𝓝[>] 0,
      (means p + d • (means p - liftV x)) i ∈ Set.Icc (liftV l i) (liftV u i) := by
    rcases h.interior i with hi|⟨e,m⟩
    · have c : Continuous (fun d : ℝ => (means p + d • (means p - liftV x)) i) := by fun_prop
      have H := (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (Ioo_mem_nhds (a := liftV l i) (b := liftV u i) (by simpa [liftV] using hi.1)
          (by simpa [liftV] using hi.2))
      exact H.mono fun d hd => Set.Ioo_subset_Icc_self hd
    have xi := mem_Icc.mp (mem_filter.mp hx).1
    have z := le_antisymm (xi.2 i) (e ▸ xi.1 i : u i ≤ x i)
    filter_upwards with d
    simp [liftV,z,m,e]
  obtain ⟨d,hd,H⟩ := (eventually_mem_nhdsWithin.and (eventually_all.mpr near)).exists
  refine ⟨d,hd,⟨fun i => (H i).1,fun i => (H i).2⟩,?_⟩
  change liftA A *ᵥ means p = liftV b at hb
  change liftA A *ᵥ _ = _
  rw [mulVec_add,mulVec_smul,mulVec_sub,hb,liftAction,(mem_filter.mp hx).2]
  simp

theorem optimizer (tu : A.IsTotallyUnimodular) (hb : Central A p b) :
    ∃ a, ∀ t, part A p l u b a ≤ part A p l u b t := by
  let s := fiber A (Icc l u) b
  let F : Param n →ₗ[ℝ] (s → ℝ) := {
    toFun := fun a x => a ⬝ᵥ (liftV x.val - means p)
    map_add' := fun a c => funext fun x => add_dotProduct _ _ _
    map_smul' := fun d a => funext fun x => smul_dotProduct d a _ }
  have g (x : s) : ∃ d : ℝ, 0 < d ∧ ∀ a : Param n, ∀ B : ℝ,
      (∀ j, F a j ≤ B) → -d * F a x ≤ B := by
    obtain ⟨d,hd,e⟩ := h.reflected hb x.property
    refine ⟨d,hd,fun a B H => ?_⟩
    have w := affineBound tu a (means p) B (fun y hy => H ⟨y,hy⟩) e
    rw [add_sub_cancel_left,dotProduct_smul,smul_eq_mul,← neg_sub (liftV x.val),
      dotProduct_neg,mul_neg,← neg_mul] at w
    exact w
  obtain ⟨a,m⟩ := expMin F (fun x => joint p x.val)
    (fun x => h.jointPos (mem_filter.mp x.property).1) g
  refine ⟨a,fun t => ?_⟩
  unfold part
  rw [← sum_attach,← sum_attach (f := tilt p t)]
  exact m t

end SupportBox

theorem stationary {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r} {a : Param n}
    (m : ∀ t, part A p l u b a ≤ part A p l u b t) (i : Fin n) :
    ∑ x ∈ fiber A (Icc l u) b, Trunc.x (p i) (x i) * tilt p a x = 0 := by
  let f (x : Vec n) (t : ℝ) := joint p x *
    exp (a ⬝ᵥ (liftV x - means p) + t * Trunc.x (p i) (x i))
  let S := fiber A (Icc l u) b
  have der (x) : HasDerivAt (f x) (Trunc.x (p i) (x i) * tilt p a x) 0 := by
    have d := ((((hasDerivAt_id' (0:ℝ)).mul_const (Trunc.x (p i) (x i))).const_add
      (a ⬝ᵥ (liftV x - means p))).exp).const_mul (joint p x)
    convert d using 1 <;> first | rfl | (simp [tilt]; ring)
  have H (t : ℝ) : ∑ x ∈ S, f x t = part A p l u b (a + Pi.single i t) := by
    apply sum_congr rfl
    intro x _
    simp [f,tilt,add_dotProduct,Trunc.x,means,liftV]
    ring_nf
    exact Or.inl trivial
  have loc : IsLocalMin (fun t => ∑ x ∈ S, f x t) 0 := by
    filter_upwards with t
    change (∑ x ∈ S, f x 0) ≤ ∑ x ∈ S, f x t
    rw [H,H,Pi.single_zero,add_zero]
    exact m _
  exact loc.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u := S) (A := f) fun x _ => der x)
end Mass
