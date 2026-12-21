/- Graph specialization for one distinguished label. -/
import Msverify.K3.Independent.CompressFlow

namespace Msverify.K3.Compress

open Finset

variable {V A I : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
  {u v : A → V} {s : V} {t : I → V} {D b x : ℝ} {q p r z : ℤ}

def weights {R : Type} (ℓ : I) (D b : R) (i : I) : R := if i = ℓ then b else D

theorem balance (s : V) (t : I → V) (ℓ : I) (D b : ℝ) (w : V) :
    multiflowBalance s t (weights ℓ D b) w =
      intMultiflowBalance s t (weights ℓ 1 0) w * D + (endpointBalance s (t ℓ) 1 w : ℝ)*b := by
  let f (i : I) := (endpointBalance s (t i) 1 w : ℝ) * b
  have term (i) : realEndpointBalance s (t i) (weights ℓ D b i) w =
      (endpointBalance s (t i) (weights ℓ 1 0 i) w : ℝ)*D + (if i = ℓ then f i else 0) := by
    simp only [weights,realEndpointBalance,endpointBalance,f]
    split_ifs <;> simp
  simp only [multiflowBalance,term,sum_add_distrib,← sum_mul,intMultiflowBalance,Int.cast_sum]
  simp [f]

omit [DecidableEq V] in
theorem load [DecidableEq A] (ℓ : I) (R : Routing u v s t) (D b : ℝ) (a : A) :
    routingLoad u v (weights ℓ D b) R a =
      intRoutingLoad u v (weights ℓ 1 0) R a * D + ((R ℓ).flow a : ℝ)*b := by
  have term (i) : weights ℓ D b i * ((R i).flow a : ℝ) =
      ((weights ℓ (1:ℤ) 0 i * (R i).flow a : ℤ) : ℝ)*D +
      (if i = ℓ then ((R i).flow a : ℝ)*b else 0) := by
    by_cases h : i = ℓ <;> simp [weights,h,mul_comm]
  simp only [routingLoad,term,sum_add_distrib,← sum_mul,intRoutingLoad,Int.cast_sum]
  simp

theorem replace [Fintype A] [Fintype V] (g : Gauge D b (Fintype.card A + 1) r q p)
    (hD : 0 < D) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ℓ : I) {x : A → ℝ} (hx : FractionalMultiflow u v s t (weights ℓ D b) x) :
    ∃ z : A → ℤ, FractionalMultiflow u v s t (weights ℓ (q:ℝ) p) (fun a => (z a : ℝ)) ∧
      ∀ a, Box D b r q p (x a) (z a) := by
  have zero : ∑ w, endpointBalance s (t ℓ) 1 w = 0 := by rw [sum_endpointBalance]; simp
  have size (S : Finset V) :
      -1 ≤ ∑ w ∈ S, endpointBalance s (t ℓ) 1 w ∧ ∑ w ∈ S, endpointBalance s (t ℓ) 1 w ≤ 1 := by
    rw [sum_endpointBalance]; split_ifs <;> decide
  obtain ⟨z,hz,dz⟩ := round hD hr hr' g _ _ (intMultiflowBalance_sum s t (weights ℓ 1 0))
    zero size x (by intro w; rw [hx.2,balance])
  refine ⟨z,⟨fun a => by change 0 ≤ (z a : ℝ); exact_mod_cast (hz a).nonneg (hx.1 a),fun w => ?_⟩,hz⟩
  rw [div_intCast,dz,balance]
  push_cast
  rfl

theorem Box.keep {i j : ℤ} (h : Box D b r q p x z) (l : -1 ≤ j) (u : j ≤ 1) :
    (x ≤ i*D+j*b → z ≤ i*q+j*p) ∧ (x < i*D+j*b → z+r ≤ i*q+j*p) ∧
    (i*D+j*b ≤ x → i*q+j*p ≤ z) ∧ (i*D+j*b < x → i*q+j*p+r ≤ z) := by
  obtain ⟨a,c⟩ := h.1 i j l u
  obtain ⟨d,e⟩ := h.2 (-i) (-j) (by omega) (by omega)
  push_cast at d e
  exact ⟨a,c,fun f => by linarith [d (by linarith)],fun f => by linarith [e (by linarith)]⟩

omit [DecidableEq V] in
theorem Box.arc [DecidableEq A] (h : Box D b r q p x z)
    (ℓ : I) (R : Routing u v s t) (a : A) :
    let E := |routingLoad u v (weights ℓ D b) R a - x|
    let F := |routingLoad u v (weights ℓ (q:ℝ) p) R a - z|
    (F < q → E < D) ∧ (r = 1 → ((F < q ↔ E < D) ∧ (F ≤ q ↔ E ≤ D))) := by
  let i := intRoutingLoad u v (weights ℓ 1 0) R a
  let j := (R ℓ).flow a
  have hj : -1 ≤ j ∧ j ≤ 1 := by
    have := (R ℓ).flow_eq_zero_or_one a
    unfold j; omega
  obtain ⟨A₁,A₂,A₃,A₄⟩ := h.keep (i:=i-1) hj.1 hj.2
  obtain ⟨B₁,B₂,B₃,B₄⟩ := h.keep (i:=i+1) hj.1 hj.2
  simp only [load,abs_lt,abs_le]
  change ((-(q:ℝ) < (i:ℝ)*q+j*p-z ∧ (i:ℝ)*q+j*p-z < q) → _) ∧ _
  push_cast at A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄
  simp only [sub_mul,add_mul,one_mul] at A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄
  have order :
      (x ≤ i*D+j*b-D → (z:ℝ) ≤ (i:ℝ)*q+j*p-q) ∧
      (i*D+j*b+D ≤ x → (i:ℝ)*q+j*p+q ≤ (z:ℝ)) := by
    constructor
    · intro l; exact_mod_cast (show z ≤ i*q+j*p-q by linarith [A₁ (by linarith)])
    intro l; exact_mod_cast (show i*q+j*p+q ≤ z by linarith [B₃ (by linarith)])
  have basic (f : -(q:ℝ) < (i:ℝ)*q+j*p-z ∧ (i:ℝ)*q+j*p-z < q) :
      -D < i*D+j*b-x ∧ i*D+j*b-x < D := by
    constructor
    · by_contra! bad; linarith [order.2 (by linarith)]
    by_contra! bad; linarith [order.1 (by linarith)]
  refine ⟨basic,fun r1 => ⟨⟨basic,?_⟩,⟨?_,?_⟩⟩⟩
  · intro a
    have lo : (i:ℝ)*q+j*p-q < (z:ℝ) := by
      exact_mod_cast (show i*q+j*p-q < z by linarith [A₄ (by unfold i j; linarith)])
    have hi : (z:ℝ) < (i:ℝ)*q+j*p+q := by
      exact_mod_cast (show z < i*q+j*p+q by linarith [B₂ (by unfold i j; linarith)])
    unfold i j at lo hi
    constructor <;> linarith
  · intro a
    constructor
    · by_contra! bad
      have : (i:ℝ)*q+j*p+q < (z:ℝ) := by
        exact_mod_cast (show i*q+j*p+q < z by linarith [B₄ (by unfold i j; linarith)])
      unfold i j at this; linarith
    by_contra! bad
    have : (z:ℝ) < (i:ℝ)*q+j*p-q := by
      exact_mod_cast (show z < i*q+j*p-q by linarith [A₂ (by unfold i j; linarith)])
    unfold i j at this; linarith
  intro a
  have lo : (i:ℝ)*q+j*p-q ≤ (z:ℝ) := by
    exact_mod_cast (show i*q+j*p-q ≤ z by linarith [A₃ (by unfold i j; linarith)])
  have hi : (z:ℝ) ≤ (i:ℝ)*q+j*p+q := by
    exact_mod_cast (show z ≤ i*q+j*p+q by linarith [B₁ (by unfold i j; linarith)])
  unfold i j at lo hi
  constructor <;> linarith

end Msverify.K3.Compress
