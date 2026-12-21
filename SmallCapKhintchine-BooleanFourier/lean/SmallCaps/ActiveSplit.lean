import SmallCaps.AtomEnvelope

noncomputable section
namespace SmallCaps.RowSharp
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open MeasureTheory
variable {p q e c L α β η ζ : ℝ} {w : Vec n} {l : ℕ} {xₙ : ι → ℝ}

open Slice

def energy (s : Finset (Fin n)) (d : Vec n) := ∑ i ∈ s, d i^2

theorem energy_nn (s : Finset (Fin n)) (d : Vec n) : 0 ≤ energy s d :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem splits (s : Finset (Fin n)) (d : Vec n) :
    energy s d + energy sᶜ d = normSq d := s.sum_add_sum_compl _

theorem part_norm (s : Finset (Fin n)) (d : Vec n) :
    normSq (part s d) = energy s d := by
  simp [normSq,part,ite_pow,energy]

theorem lin_energy (s : Finset (Fin n)) (d : Vec n) (x : Cube n) :
    lin (part s d) x ^ 2 ≤ s.card * energy s d := by
  rw [lin_part]
  have h := sum_mul_sq_le_sq_mul_sq s d (X x)
  simp only [show ∀ i, (X x i)^2=1 by intro i; unfold X; split <;> norm_num,sum_const,
    nsmul_eq_mul,mul_one] at h
  exact h.trans_eq (mul_comm _ _)

theorem energy_tilt (s : Finset (Fin n)) (d : Vec n) (t : ℝ) :
    energy s (fun i => t*d i) = t^2*energy s d := by simp [energy,mul_pow,mul_sum]

theorem tilt_norm (d : Vec n) (t : ℝ) :
    normSq (fun i => t*d i) = t^2*normSq d := by simp [normSq,mul_pow,mul_sum]

theorem tilt_lin (d : Vec n) (t : ℝ) (x : Cube n) :
    lin (fun i => t*d i) x = t*lin d x := by simp [lin,mul_sum,mul_assoc]

theorem separate (s : Finset (Fin n)) (d : Vec n) (t : ℝ) :
    slab s 1 1 (forward d t) =
      slab s 1 1 (fun x => E (forward (part sᶜ d) (t-lin (part s d) x))) := by
  let g := fun x => if 1*plain s x=1 then forward d t x else 0
  have h := Equiv.sum_comp (exchange s) (fun xy => g xy.1)
  have e (x y : Cube n) : lin d (join s x y) = lin (part s d) x + lin (part sᶜ d) y := by
    rw [lin_part,lin_part,lin,← s.sum_add_sum_compl]
    congr 1
    · apply sum_congr rfl; intro i hi; simp [X,join,hi]
    apply sum_congr rfl; intro i hi; simp [X,join,mem_compl.mp hi]
  have he (x y : Cube n) : g (join s x y) =
      if 1*plain s x = 1 then forward (part sᶜ d) (t-lin (part s d) x) y else 0 := by
    have hx : plain s (join s x y) = plain s x :=
      sum_congr rfl (fun _ hi => by simp [X,join,hi])
    unfold g forward
    rw [hx,e,show lin (part s d) x+lin (part sᶜ d) y-t =
      lin (part sᶜ d) y-(t-lin (part s d) x) by ring]
  simp only [Fintype.sum_prod_type,exchange,Equiv.coe_fn_mk,he,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum] at h
  rw [show Fintype.card (Cube n)=2^n by simp [Cube],Nat.cast_pow,Nat.cast_ofNat] at h
  have h₁ (x : Cube n) :
      (if 1*plain s x=1 then E (forward (part sᶜ d) (t-lin (part s d) x)) else 0) =
      (∑ y, if 1*plain s x=1 then forward (part sᶜ d) (t-lin (part s d) x) y else 0)/(2:ℝ)^n :=
    by by_cases hh : 1*plain s x=1 <;> simp only [hh,if_true,if_false,E,sum_const_zero,zero_div]
  change E g = _
  unfold slab
  simp_rw [h₁]
  unfold E
  rw [← sum_div,h]
  field_simp

theorem sparse_head (ht : 0 < t) (hη : 0 < η) (hk : (s.card:ℝ) ≤ 16*t^2)
    (ha : energy s d ≤ η^2/16) (x : Cube n) :
    lin (part s d) x ≤ η*t := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (lin_energy s d x).trans ((mul_le_mul hk ha (energy_nn _ _) (by positivity)).trans_eq
    (by ring))

end SmallCaps.RowSharp

