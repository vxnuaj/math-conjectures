/- Two serial copies with heavy outlets connected to the second source.
The new light destination is private. No sink condition on old destinations. -/
import Msverify.K3.Live.EqualTop

namespace Msverify.K3.Amplify

open Finset

inductive Vertex (V : Type)
  | left (v : V)
  | right (v : V)
  | final
  deriving DecidableEq, Fintype

open Vertex

abbrev Arc (A : Type) := A ⊕ A ⊕ Fin 6
variable {A V : Type}

abbrev fst (a : A) : Arc A := .inl a
abbrev snd (a : A) : Arc A := .inr (.inl a)
abbrev gate (i : Fin 6) : Arc A := .inr (.inr i)

def dest (t : Fin 3 → V) : Fin 3 → Vertex V := ![right (t 0), right (t 1), final]
def tail (u : A → V) (s : V) (t : Fin 3 → V) : Arc A → Vertex V
  | .inl a => left (u a)
  | .inr (.inl a) => right (u a)
  | .inr (.inr i) => ![left (t 0), left (t 1), left (t 2), left (t 2), left s, right (t 2)] i

def head (v : A → V) (s : V) : Arc A → Vertex V
  | .inl a => left (v a)
  | .inr (.inl a) => right (v a)
  | .inr (.inr i) => ![right s, right s, final, right s, right s, final] i

theorem injective {t : Fin 3 → V} (ht : Function.Injective t) :
    Function.Injective (dest t) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dest,ht.eq_iff]

theorem separate (s : V) (t : Fin 3 → V) (i : Fin 3) : dest t i ≠ left s := by
  fin_cases i <;> simp [dest]

def rank (r : V → ℕ) (k : ℕ) : Vertex V → ℕ
  | .left v => r v
  | .right v => k + r v
  | .final => 2*k

theorem ranked [Fintype V] {u v : A → V} (s : V) (t : Fin 3 → V)
    (dag : IsRankedDAG u v) : IsRankedDAG (tail u s t) (head v s) := by
  obtain ⟨r,hr⟩ := dag
  let k := univ.sup r + 1
  have hk (a : V) : r a < k := Nat.lt_succ_of_le (le_sup (s := univ) (f := r) (mem_univ a))
  refine ⟨rank r k,?_⟩
  rintro (a|a|i)
  · exact hr a
  · exact Nat.add_lt_add_left (hr a) k
  · have := hk (t 0)
    have := hk (t 1)
    have := hk (t 2)
    have := hk s
    fin_cases i <;> simp [tail,head,rank] <;> omega

variable [DecidableEq V] [Fintype A] (u v : A → V) (s : V) (t : Fin 3 → V)
variable {M : Type} [AddCommGroup M] (y : Arc A → M)

theorem div_left (w : V) :
    div (tail u s t) (head v s) y (left w) =
      div u v (fun a => y (fst a)) w +
      (if w = t 0 then y (gate 0) else 0) +
      (if w = t 1 then y (gate 1) else 0) +
      (if w = t 2 then y (gate 2) + y (gate 3) else 0) +
      (if w = s then y (gate 4) else 0) := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_succ,tail,head,gate,fst,
    @eq_comm V (t 0) w,@eq_comm V (t 1) w,@eq_comm V (t 2) w,@eq_comm V s w]
  by_cases h : w = t 2 <;> simp only [h,if_true,if_false] <;> abel

def crossed (y : Arc A → M) :=
  y (gate 0) + y (gate 1) + y (gate 3) + y (gate 4)

theorem div_right (w : V) :
    div (tail u s t) (head v s) y (right w) =
      div u v (fun a => y (snd a)) w +
      (if w = t 2 then y (gate 5) else 0) -
      (if w = s then crossed y else 0) := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_succ,tail,head,gate,snd,crossed,
    @eq_comm V (t 2) w,@eq_comm V s w]
  by_cases h : w = s <;> simp only [h,if_true,if_false] <;> abel

theorem div_final :
    div (tail u s t) (head v s) y final = -(y (gate 2) + y (gate 5)) := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_succ,tail,head,gate]

noncomputable def weights (D c : ℝ) : Fin 3 → ℝ := ![D,D,c]

/-- The first copy has scale q. The second has scale one.
The new prescribed light mass is c + r. -/
noncomputable def supply (x : A → ℝ) (D c r q : ℝ) : Arc A → ℝ
  | .inl a => q * x a
  | .inr (.inl a) => x a
  | .inr (.inr i) =>
    ![q*D,q*D,r,q*c-r,r-(q-1)*(2*D+c),c] i

theorem balance {D c r q : ℝ} {x : A → ℝ}
    (hD : 0 < D) (hc : 0 < c) (hr : 0 < r) (hl : r ≤ c)
    (hq : 1 ≤ q) (hsmall : (q-1)*(2*D+c) ≤ r)
    (hx : FractionalMultiflow u v s t (weights D c) x) :
    FractionalMultiflow (tail u s t) (head v s) (left s) (dest t)
      (weights D (c+r)) (supply x D c r q) := by
  constructor
  · rintro (a|a|i)
    · exact mul_nonneg (by linarith) (hx.1 a)
    · exact hx.1 a
    · have h : 0 ≤ q * c - r := by nlinarith
      fin_cases i <;> simp [supply] <;> first | positivity | linarith
  intro w
  have hcross : crossed (supply x D c r q) = 2*D+c := by
    simp [crossed,supply]
    ring
  cases w with
  | left w =>
    rw [div_left]
    change div u v (fun a => q * x a) w + _ + _ + _ + _ = _
    rw [div_const_mul,hx.2]
    simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,weights,dest,supply]
    split_ifs <;> ring
  | right w =>
    rw [div_right,hcross]
    change div u v x w + _ - _ = _
    rw [hx.2]
    simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,weights,dest,supply]
    split_ifs <;> ring
  | final =>
    rw [div_final]
    simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,weights,dest,supply]
    ring

end Msverify.K3.Amplify
