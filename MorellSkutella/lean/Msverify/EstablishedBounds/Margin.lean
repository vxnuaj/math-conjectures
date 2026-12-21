/- A failing real flow can have arbitrarily small optimal excess
with graph and positive integer demands fixed. -/
import Msverify.Counterexample.ComplementAttain
import Msverify.Foundations.FlowBasics

namespace Msverify.C1.Margin

variable {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {k : ℕ} {t : Fin k → V} {d : Fin k → ℝ}
  {x : A → ℝ} {R : ℝ}

def Exact (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ) (r : ℝ) :=
  (∀ p : Routing u v s t, ∃ a, r ≤ |routingLoad u v d p a - x a|) ∧
  ∃ p : Routing u v s t, ∀ a, |routingLoad u v d p a - x a| ≤ r

theorem shrink (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne u v s t d x) (h : Exact u v s t d x R)
    (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ z, EquationOne u v s t d z ∧ Exact u v s t d z (q * R) := by
  obtain ⟨lo,p,hp⟩ := h
  let y := routingLoad u v d p
  let z := fun a => q * x a + (1-q)*y a
  have hy : FractionalMultiflow u v s t d y :=
    routingLoad_is_fractional u v (fun i => (hd i).le) p
  have hf := (equationOne_iff hi ht).mp hx
  refine ⟨z,(equationOne_iff hi ht).mpr ⟨fun a =>
    add_nonneg (mul_nonneg hq (hf.1 a)) (mul_nonneg (sub_nonneg.mpr hu) (hy.1 a)),?_⟩,
    fun r => ?_,p,fun a => ?_⟩
  · intro w
    have H : div u v z w = q * div u v x w + (1-q)*div u v y w := by
      simp only [div,z,Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    rw [H,hf.2,hy.2]
    ring
  · obtain ⟨a,ha⟩ := lo r
    refine ⟨a,?_⟩
    have hlt : |z a - x a| ≤ (1-q)*R := by
      rw [show z a - x a = (1-q)*(y a - x a) by unfold z; ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact mul_le_mul_of_nonneg_left (hp a) (sub_nonneg.mpr hu)
    linarith [abs_sub_le (routingLoad u v d r a) (z a) (x a)]
  · change |y a - z a| ≤ _
    rw [show y a - z a = q*(y a - x a) by unfold z; ring,abs_mul,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (hp a) hq

end Msverify.C1.Margin

namespace Msverify.Complement
open C1 Node

noncomputable def weights (i : Fin (4*3+3)) : ℤ :=
  match labels 3 i with
  | .inl _ | .inr (.inr _) => 32
  | .inr (.inl _) => 22

theorem fixed_demands (i) : (weights i = 32 ∨ weights i = 22) ∧
    (weights i : ℝ) = (demand ∘ labels 3) i := by
  unfold weights
  rw [Function.comp_apply]
  rcases labels 3 i with _|_|_ <;> norm_num [demand,D,M]

theorem margins (ε : ℝ) (he : 0 ≤ ε) (hu : ε ≤ 1) :
    ∃ z, EquationOne tail head source (sink ∘ labels 3) (fun i => weights i) z ∧
      Margin.Exact tail head source (sink ∘ labels 3) (fun i => weights i) z (32+ε) ∧
      (ε = 0 → Good tail head source (sink ∘ labels 3) (fun i => weights i) z) ∧
      (0 < ε → Fails tail head source (sink ∘ labels 3) (fun i => weights i) z) := by
  rw [show (fun i => (weights i : ℝ)) = demand ∘ labels 3 from funext fun i => (fixed_demands i).2]
  have hk : 2 ≤ 3 := by decide
  obtain ⟨z,hz,ho⟩ := Margin.shrink (d := demand ∘ labels 3) distinct off (fun j => (demand_bounds hk (labels 3 j)).1)
    (equation hk) (R := gap 3) (exact_error hk) ((32+ε)/33) (by linarith) (by linarith)
  rw [show (32+ε)/33 * gap 3 = 32+ε by norm_num [gap]] at ho
  have hD : largest (demand ∘ labels 3) = 32 := by rw [maximum hk]; norm_num [D]
  refine ⟨z,hz,ho,fun h => ?_,fun h p => ?_⟩
  · obtain ⟨p,hp⟩ := ho.2
    refine ⟨p,fun a => ?_⟩
    have := abs_le.mp (hp a)
    rw [hD]
    constructor <;> linarith
  · obtain ⟨a,ha⟩ := ho.1 p
    refine ⟨a,?_⟩
    rw [hD]
    by_contra! hh
    linarith [abs_le.mpr (show -(32:ℝ) ≤ routingLoad tail head (demand ∘ labels 3) p a - z a ∧
        routingLoad tail head (demand ∘ labels 3) p a - z a ≤ 32 from ⟨by linarith,by linarith⟩)]

end Msverify.Complement
