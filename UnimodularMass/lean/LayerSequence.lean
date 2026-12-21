import TwoTermConvolution
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Tables.Binary
open Stable
variable {h : ℕ}

def generating (w : Fin h → Bool → ℝ) (z : Fin h → ℝ) : ℝ[X] :=
  ∏ i, (C (w i false) + C (w i true * z i) * X)

def value (w : Fin h → Bool → ℝ) (z : Fin h → ℝ) (t : ℤ) :=
  form (layer h t) e (weight w) z

theorem genExpand (w : Fin h → Bool → ℝ) (z : Fin h → ℝ) :
    generating w z = ∑ x : Word h, C (weight w x * powers (e x) z) * X ^ size x := by
  let g (i : Fin h) (b : Bool) : ℝ[X] := C (w i b * z i ^ b.toNat) * X ^ b.toNat
  have eq (i) : C (w i false) + C (w i true * z i) * X = ∑ b, g i b := by
    simp [g,add_comm]
  simp only [generating,eq]
  rw [prod_univ_sum (fun _ => univ) g,Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  simp only [g,prod_mul_distrib,prod_pow_eq_pow_sum,← map_prod,weight,powers,e,size]

theorem atMonomial (a : ℝ) (d : ℕ) (t : ℤ) :
    atZ (C a * X ^ d) t = if (d:ℤ) = t then a else 0 := by
  rw [atZ,coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | omega

theorem valueEq (w : Fin h → Bool → ℝ) (z : Fin h → ℝ) (t : ℤ) :
    value w z t = atZ (generating w z) t := by
  rw [genExpand,value,form,layer,sum_filter]
  let f (x : Word h) := C (weight w x * powers (e x) z) * X ^ size x
  have eq : atZ (∑ x, f x) t = ∑ x, atZ (f x) t := by
    by_cases lt : t < 0 <;> simp [atZ,lt,finsetSum_coeff]
  rw [eq]
  exact sum_congr rfl fun x _ => (atMonomial _ _ _).symm

theorem valueSite {w : Fin h → Bool → ℝ} (hw : ∀ i b, 0 < w i b)
    {z : Fin h → ℝ} (hz : ∀ i, 0 < z i) : Site (value w z) 0 h := by
  rw [funext (valueEq w z)]
  simpa only [generating,card_univ,Fintype.card_fin] using
    (bitBand univ _ _ (fun i => hw i false) (fun i => mul_pos (hw i true) (hz i))).site

theorem concaveMean {α : Type} {S : Finset α} {p : α → ℝ}
    (pos : ∀ y ∈ S, 0 < p y) (norm : ∑ y ∈ S, p y = 1)
    {t : α → ℤ} {b : ℤ} (mean : ∑ y ∈ S, (t y:ℝ) * p y = (b:ℝ))
    (supp : ∀ y ∈ S, 0 ≤ t y ∧ t y ≤ h) (hb : 0 ≤ b ∧ b ≤ h)
    {f : ℤ → ℝ} (hf : Site f 0 h) :
    ∑ y ∈ S, log (f (t y)) * p y ≤ log (f b) := by
  obtain ⟨g,hg,e⟩ := hf.extend
  have a := hg.map_sum_le (t := S) (w := p) (p := fun y => (t y:ℝ))
    (fun y hy => (pos y hy).le) norm (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,mul_comm (p _),mean,e b hb.1 hb.2] at a
  rw [sum_congr rfl (fun y hy => by rw [e _ (supp y hy).1 (supp y hy).2,neg_mul] :
    ∀ y ∈ S, g (t y) * p y = -(log (f (t y)) * p y)),sum_neg_distrib] at a
  exact neg_le_neg_iff.mp a
end Mass.Tables.Binary
