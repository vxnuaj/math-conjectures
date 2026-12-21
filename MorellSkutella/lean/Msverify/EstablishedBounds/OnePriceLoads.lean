/- Track the two coefficients of the load using the same path tuple. -/
import Msverify.EstablishedBounds.OnePriceGraph
namespace Msverify.OnePrice
open Finset

abbrev Routes := Routing tail head source sink
def used (p : Routes) (e : Arc) (i : Fin 3) : Bool := decide ((p i).flow e = 1)
def value (u : Fin 3 → Bool) : ℕ := ∑ i, if u i then qty i else 0
def slope (u : Fin 3 → Bool) : ℕ := ∑ i, if u i then inc i else 0
def y (p : Routes) (e : Arc) : ℕ := value (used p e)
def dy (p : Routes) (e : Arc) : ℕ := slope (used p e)
noncomputable def load (n : ℝ) (p : Routes) := routingLoad tail head (demand n) p

theorem expand (n : ℝ) (p : Routes) (e : Arc) :
    load n p e = y p e + n * dy p e := by
  unfold load routingLoad y dy value slope
  rw [Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (p i).flow_eq_zero_or_one e with h|h <;> simp [used,h,demand]

theorem cast_y (p : Routes) (e : Arc) : routingLoad tail head (demand 0) p e = (y p e : ℝ) := by
  change load 0 p e = _
  simp [expand]

theorem law (p : Routes) (v : Node) :
    (∑ a ∈ (atNode v).1, (y p a : ℝ)) - (∑ a ∈ (atNode v).2, (y p a : ℝ)) =
      multiflowBalance source sink (demand 0) v := by
  have h := div_routingLoad tail head (demand 0) p v
  rw [divergence] at h
  simp_rw [cast_y] at h
  exact h

theorem join (p : Routes) (v : Node) {e a b : Arc}
    (h : v ≠ source ∧ (∀ i, v ≠ sink i) ∧ a ≠ b ∧
      (atNode v = ({e},{a,b}) ∨ atNode v = ({a,b},{e}))) :
    y p e = y p a + y p b := by
  obtain ⟨hs,ht,hn,h⟩ := h
  have hl := law p v
  have hz : multiflowBalance source sink (demand 0) v = 0 := by
    simp [multiflowBalance,realEndpointBalance,hs,ht]
  rw [hz,sub_eq_zero] at hl
  rcases h with h|h
  · rw [h] at hl
    simp only [sum_singleton,sum_pair hn] at hl
    exact_mod_cast hl
  rw [h] at hl
  simp only [sum_singleton,sum_pair hn] at hl
  exact_mod_cast hl.symm

theorem sink_law (i : Fin 3) :
    multiflowBalance source sink (demand 0) (sink i) = -demand 0 i := by
  simp [multiflowBalance,realEndpointBalance,off,distinct.eq_iff]

theorem outer (p : Routes) (i : Fin 3) {e : Arc} {z : ℕ}
    (h : atNode (sink i) = (∅,{e}) ∧ qty i = z) : y p e = z := by
  have hl := law p (sink i)
  rw [sink_law,h.1,demand,h.2] at hl
  simp at hl
  exact hl



theorem total (p : Routes) : y p 19 + y p 23 = 50 := by
  have hl := law p source
  have he : atNode source = ({19,23},∅) := by decide
  rw [he] at hl
  have h0 (i) : source ≠ sink i := (off i).symm
  have heq : multiflowBalance source sink (demand 0) source = 50 := by
    simp only [multiflowBalance,realEndpointBalance,h0,if_false,if_true,sub_zero]
    rw [Fin.sum_univ_three]
    norm_num [demand,show qty 0 = 18 by decide,show qty 1 = 14 by decide,
      show qty 2 = 18 by decide]
  rw [heq] at hl
  simp only [sum_empty,sub_zero,sum_pair (show (19:Arc) ≠ 23 by decide)] at hl
  exact_mod_cast hl

theorem columns (p : Routes) (a : Arc) :
    (y p a = 0 ∧ dy p a = 0) ∨ (y p a = 14 ∧ dy p a = 3) ∨
    (y p a = 18 ∧ dy p a = 4) ∨ (y p a = 32 ∧ dy p a = 7) ∨
    (y p a = 36 ∧ dy p a = 8) ∨ (y p a = 50 ∧ dy p a = 11) := by
  have eu : used p a = ![used p a 0,used p a 1,used p a 2] := by
    ext i; fin_cases i <;> rfl
  rw [y,dy,eu]
  generalize used p a 0 = i
  generalize used p a 1 = j
  generalize used p a 2 = k
  cases i <;> cases j <;> cases k <;> decide +kernel

def Below (p : Routes) (n : ℝ) (R S : ℕ) :=
  ∀ a, |load n p a - x n a| < (R:ℝ) + n * S

theorem admit {n : ℝ} (hn : 0 ≤ n) {p : Routes} {R S : ℕ} (h : Below p n R S)
    (a : Arc) {T : List ℕ}
    (check : ∀ i j k : Bool, let u := ![i,j,k]
      (value u < base a + R ∨ slope u < growth a + S) →
      (base a < value u + R ∨ growth a < slope u + S) → value u ∈ T) :
    y p a ∈ T := by
  have eu : used p a = ![used p a 0,used p a 1,used p a 2] := by
    ext i; fin_cases i <;> rfl
  have ok := check (used p a 0) (used p a 1) (used p a 2)
  dsimp only at ok
  rw [← eu] at ok
  have he := h a
  rw [expand,x,abs_lt] at he
  apply ok
  · change y p a < _ ∨ dy p a < _
    by_contra! h'
    have h₁ : (base a:ℝ) + R ≤ y p a := by exact_mod_cast h'.1
    have h₂ : (growth a:ℝ) + S ≤ dy p a := by exact_mod_cast h'.2
    nlinarith [mul_le_mul_of_nonneg_left h₂ hn]
  · change _ < y p a + _ ∨ _ < dy p a + _
    by_contra! h'
    have h₁ : (y p a:ℝ) + R ≤ base a := by exact_mod_cast h'.1
    have h₂ : (dy p a:ℝ) + S ≤ growth a := by exact_mod_cast h'.2
    nlinarith [mul_le_mul_of_nonneg_left h₂ hn]

end Msverify.OnePrice
