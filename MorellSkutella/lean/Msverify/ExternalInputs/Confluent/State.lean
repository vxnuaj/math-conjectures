/- E11. Keep each supply implicit in the aggregate and remaining sinks. -/
import Msverify.ExternalInputs.DGG.Perturb
namespace Msverify.Confluent
open DGG
variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A] [DecidableEq I]
    {u v : A → V} {t : I → V} {f : A → ℝ} {d : I → ℝ} {U : V → Prop}
    {ρ : V → ℕ} {D : ℝ} {upper : Bool} {i : I} {a : A}

def Need (t : I → V) (d : I → ℝ) (i : I) (w : V) := if t i = w then d i else 0

def supply (u v : A → V) (t : I → V) (d : I → ℝ) (f : A → ℝ) (w : V) :=
  div u v f w + ∑ i, Need t d i w

structure State (u v : A → V) (t : I → V) (d : I → ℝ) (D : ℝ)
    (f : A → ℝ) (U : V → Prop) : Prop where
  pos : ∀ i, 0 < d i
  limit : ∀ i, d i ≤ D
  nonneg : ∀ a, 0 ≤ f a
  available : ∀ w, 0 ≤ supply u v t d f w
  down : ∀ a, 0 < f a → U (u a) → U (v a)
  unary : ∀ w, U w → OneOut u f w
  sink : ∀ i, U (t i) → Excess v f (t i) (d i) → ∀ a, u a = t i → f a = 0
  unique : ∀ w, U w → ∀ i j, t i = w → t j = w →
    Excess v f w (d i) → Excess v f w (d j) → i = j

def total (g : I → A → ℝ) (a : A) := ∑ i, g i a

structure Sol (u v : A → V) (t : I → V) (d : I → ℝ) (D : ℝ)
    (f : A → ℝ) (U : V → Prop) (upper : Bool) (g : I → A → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ g i a
  confluent : ∀ i w, OneOut u (g i) w
  localSupply : ∀ i w, 0 ≤ div u v (g i) w + Need t d i w
  div_eq : ∀ w, ∑ i, div u v (g i) w = div u v f w
  zero : ∀ i a, f a = 0 → g i a = 0
  above : upper = true → ∀ a, total g a < f a + D
  cap : upper = true → ∀ a, U (v a) → total g a ≤ D
  below : upper = false → ∀ a, f a - D < total g a

def Result (u v : A → V) (t : I → V) (d : I → ℝ) (D : ℝ)
    (f : A → ℝ) (U : V → Prop) (upper : Bool) :=
  ∃ g, Sol u v t d D f U upper g

def Smaller (u v : A → V) (I : Type*) [Fintype I] (D : ℝ) (ρ : V → ℕ)
    (upper : Bool) (n : ℕ) :=
  ∀ (t' : I → V) (d' : I → ℝ) f' U', size ρ t' f' < n →
    State u v t' d' D f' U' → Result u v t' d' D f' U' upper

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem Sol.split {g : I → A → ℝ} (H : Sol u v t d D f U upper g) (w) :
    ∑ i, (div u v (g i) w + Need t d i w) = supply u v t d f w := by
  rw [supply,Finset.sum_add_distrib,H.div_eq]

end Msverify.Confluent

