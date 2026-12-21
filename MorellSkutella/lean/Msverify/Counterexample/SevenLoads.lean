/- A path-independent load calculation. No enumeration of paths. -/
import Msverify.Counterexample.SevenGraph

namespace Msverify.Seven
open Finset

abbrev Routes := Routing tail head source sink

def used (p : Routes) (e : Arc) (i : Fin 7) : Bool := decide ((p i).flow e = 1)
def value (u : Fin 7 → Bool) : ℕ := ∑ i, if u i then qty i else 0
def y (p : Routes) (e : Arc) : ℕ := value (used p e)

theorem cast_y (p : Routes) (e : Arc) : routingLoad tail head demand p e = (y p e : ℝ) := by
  rw [routingLoad,y,value,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rcases (p i).flow_eq_zero_or_one e with h|h <;> simp [used,h,demand]

def allowed : List ℕ := [0,74,92,148,166,184,240,258,276,332,350,368,424,442,460,516,534,608]

theorem all_values (f : Fin 7 → Bool) : value f ∈ allowed := by
  have check : ∀ a b c d e g h : Bool, value ![a,b,c,d,e,g,h] ∈ allowed := by decide +kernel
  have he : f = ![f 0,f 1,f 2,f 3,f 4,f 5,f 6] := by
    ext i; fin_cases i <;> rfl
  rw [he]
  exact check _ _ _ _ _ _ _

def Below (p : Routes) := ∀ e, |routingLoad tail head demand p e - x e| < 93

theorem screen (p : Routes) (h : Below p) (a : Arc) :
    y p a ∈ allowed ∧ y p a ≤ ref a + 92 ∧ ref a ≤ y p a + 92 := by
  have hh := h a
  rw [cast_y,x,abs_lt] at hh
  have h1 : y p a < ref a + 93 := by
    exact_mod_cast (show (y p a:ℝ) < (ref a:ℝ) + 93 by linarith)
  have h2 : ref a < y p a + 93 := by
    exact_mod_cast (show (ref a:ℝ) < (y p a:ℝ) + 93 by linarith)
  exact ⟨all_values _,by omega⟩

theorem law (p : Routes) (v : Node) :
    (∑ a ∈ (atNode v).1, (y p a : ℝ)) - (∑ a ∈ (atNode v).2, (y p a : ℝ)) =
      multiflowBalance source sink demand v := by
  have h := div_routingLoad tail head demand p v
  rw [divergence] at h
  simp_rw [cast_y] at h
  exact h

theorem join (p : Routes) (v : Node) {e a b : Arc}
    (h : v ≠ source ∧ (∀ i, v ≠ sink i) ∧ a ≠ b ∧
      (atNode v = ({e},{a,b}) ∨ atNode v = ({a,b},{e}))) :
    y p e = y p a + y p b := by
  obtain ⟨hs,ht,hn,h⟩ := h
  have hl := law p v
  have hz : multiflowBalance source sink demand v = 0 := by
    simp [multiflowBalance,realEndpointBalance,hs,ht]
  rw [hz,sub_eq_zero] at hl
  rcases h with h|h
  · rw [h] at hl
    simp only [sum_singleton,sum_pair hn] at hl
    exact_mod_cast hl
  rw [h] at hl
  simp only [sum_singleton,sum_pair hn] at hl
  exact_mod_cast hl.symm

theorem sink_law (i : Fin 7) :
    multiflowBalance source sink demand (sink i) = -demand i := by
  simp [multiflowBalance,realEndpointBalance,off,distinct.eq_iff]

theorem outer (p : Routes) (i : Fin 7) {e : Arc} {z : ℕ}
    (h : atNode (sink i) = (∅,{e}) ∧ qty i = z) : y p e = z := by
  have hl := law p (sink i)
  rw [sink_law,h.1,demand,h.2] at hl
  simp at hl
  exact hl

theorem center (p : Routes) : y p 0 = 92 ∨ y p 75 = 92 := by
  have hl := law p (sink 0)
  have he : atNode (sink 0) = (∅,{0,75}) := by decide
  rw [sink_law,he,show demand 0 = 92 by norm_num [demand,qty]; decide] at hl
  simp only [sum_empty,zero_sub,neg_inj,sum_pair (show (0 : Arc) ≠ 75 by decide)] at hl
  have ht : y p 0 + y p 75 = 92 := by exact_mod_cast hl
  have one : ∀ a ∈ allowed, ∀ b ∈ allowed, a + b = 92 → a = 92 ∨ b = 92 := by decide +kernel
  exact one _ (all_values _) _ (all_values _) ht

end Msverify.Seven
