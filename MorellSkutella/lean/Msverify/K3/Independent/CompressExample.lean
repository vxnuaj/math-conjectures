/- Two consecutive sets of parallel arcs force quadratic scale. -/
import Msverify.K3.Independent.Compress

namespace Msverify.K3.Compress.Example

open Finset

abbrev Edge (k : ℕ) := Fin (k+1) ⊕ Fin k ⊕ Fin 3
variable {k : ℕ}

theorem count (k : ℕ) : Fintype.card (Edge k) = 2*k+4 := by simp [Edge]; omega

def u : Edge k → Fin 6 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) ![2,0,2])
def v : Edge k → Fin 6 := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) ![3,4,5])
def t : Fin 3 → Fin 6 := ![3,4,5]

theorem dag (k : ℕ) : IsRankedDAG (u (k:=k)) v := by
  refine ⟨Fin.val,?_⟩
  rintro (i|j|r)
  · exact Nat.zero_lt_one
  · exact Nat.lt_succ_self 1
  fin_cases r <;> simp +decide [u,v]

theorem inj : Function.Injective t := by intro i j; fin_cases i <;> fin_cases j <;> decide
theorem sep (i) : t i ≠ 0 := by fin_cases i <;> decide

def D (k : ℕ) : ℤ := 2*k*k-1
def b (k : ℕ) : ℤ := 2*k+1
def x (k : ℕ) : Edge k → ℤ :=
  Sum.elim (fun _ => b k-1) (Sum.elim (fun _ => b k+1) ![D k,D k,b k])

theorem heavy (hk : 2 ≤ k) : 0 < b k ∧ b k ≤ D k := by
  have : (2:ℤ) ≤ k := by omega
  unfold b D
  exact ⟨by omega,by nlinarith⟩

theorem positive (hk : 2 ≤ k) (a : Edge k) : 0 < x k a := by
  have ⟨hp,h⟩ := heavy hk
  rcases a with i|j|r
  · change 0 < b k - 1; unfold b; omega
  · change 0 < b k + 1; omega
  fin_cases r <;> simp [x] <;> omega

abbrev W (q p : ℤ) := weights (2:Fin 3) (q:ℝ) p
def Valid (q p : ℤ) (z : Edge k → ℤ) : Prop :=
  FractionalMultiflow u v 0 t (W q p) (fun a => z a)

theorem valid (hk : 2 ≤ k) : Valid (D k) (b k) (x k) := by
  refine ⟨fun a => by change 0 ≤ (x k a:ℝ); exact_mod_cast (positive hk a).le,?_⟩
  intro w
  fin_cases w <;>
    simp +decide [div,sum_filter,Fintype.sum_sum_type,u,v,t,W,weights,
      Fin.sum_univ_three,multiflowBalance,realEndpointBalance,x,D,b] <;> ring

theorem totals {q p : ℤ} {z : Edge k → ℤ} (ok : Valid q p z) :
    (∑ i, z (.inl i)) = q+p ∧ (∑ j, z (.inr (.inl j))) = q+p := by
  have h0 := ok.2 0
  have h1 := ok.2 1
  have h4 := ok.2 4
  simp +decide [div,sum_filter,Fintype.sum_sum_type,u,v,t,W,weights,
    Fin.sum_univ_three,multiflowBalance,realEndpointBalance] at h0 h1 h4
  rw [h4] at h0
  constructor
  · apply Int.cast_injective (α:=ℝ)
    push_cast; linarith
  apply Int.cast_injective (α:=ℝ)
  push_cast; linarith

abbrev Routes (k : ℕ) := Routing (u (k:=k)) v 0 t

def route (i : Fin (k+1)) (j : Fin k) : Routes k
  | 0 => ⟨[.inl i,.inr (.inl j),.inr (.inr 0)],by simp,by simp,rfl,rfl,
      by simp [u,v],by simp +decide [v]⟩
  | 1 => ⟨[.inr (.inr 1)],by simp,by simp,rfl,rfl,by simp,by simp +decide [v]⟩
  | 2 => ⟨[.inl i,.inr (.inl j),.inr (.inr 2)],by simp,by simp,rfl,rfl,
    by simp [u,v],by simp +decide [v]⟩

theorem shared (i : Fin (k+1)) (j : Fin k) (q p : ℤ) :
    routingLoad u v (W q p) (route i j) (.inl i) = (q:ℝ)+p ∧
    routingLoad u v (W q p) (route i j) (.inr (.inl j)) = (q:ℝ)+p := by
  simp +decide [routingLoad,W,weights,Fin.sum_univ_three,route,DirectedPath.flow,arcListFlow]

def err (q p : ℤ) (z : Edge k → ℤ) (R : Routes k) (a : Edge k) :=
  |routingLoad u v (W q p) R a - (z a : ℝ)|

/-- Even if only the weak arm is tested, every replacement with
    the same comparisons has quadratic scale. -/
theorem lower (hk : 2 ≤ k) {q p : ℤ} {z : Edge k → ℤ}
    (ok : Valid q p z)
    (weak : ∀ R a, err q p z R a ≤ q ↔ err (D k) (b k) (x k) R a ≤ D k) :
    (k:ℤ)*k-1 ≤ q ∧
    ((∀ R a, err q p z R a < q ↔ err (D k) (b k) (x k) R a < D k) → D k ≤ q) := by
  have hD := (heavy hk).1.trans_le (heavy hk).2
  have left (i : Fin (k+1)) : z (.inl i) ≤ p-1 := by
    let j : Fin k := ⟨0,by omega⟩
    have a := weak (route i j) (.inl i)
    unfold err at a
    rw [(shared i j _ _).1,(shared i j _ _).1,
      show x k (.inl i) = b k-1 from rfl] at a
    push_cast at a
    have bad : ¬ |(q:ℝ)+p-z (.inl i)| ≤ q := by
      rw [a]; intro e; linarith [(abs_le.mp e).2]
    have b0 := (totals ok).1
    have c0 : z (.inl i) ≤ q+p := by
      rw [← b0]
      apply single_le_sum _ (mem_univ i)
      intro r _
      exact_mod_cast (show (0:ℝ) ≤ z (.inl r) from ok.1 _)
    have nn : 0 ≤ (q:ℝ)+p-z (.inl i) := sub_nonneg.mpr (by exact_mod_cast c0)
    rw [abs_of_nonneg nn] at bad
    have : (z (.inl i):ℝ) < p := by linarith
    have h : z (.inl i) < p := by exact_mod_cast this
    omega
  have right (j : Fin k) : err (D k) (b k) (x k) (route 0 j) (.inr (.inl j)) < D k := by
    unfold err
    rw [(shared 0 j _ _).2,show x k (.inr (.inl j)) = b k+1 from rfl]
    push_cast
    have h : (1:ℝ) ≤ D k := by exact_mod_cast (show 1 ≤ D k by omega)
    rw [abs_lt]
    constructor <;> linarith
  have top : q+p ≤ ((k:ℤ)+1)*(p-1) := by
    rw [← (totals ok).1]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using (sum_le_sum (s:=univ) (fun i _ => left i))
  have f (c : ℤ) (hc : ∀ j : Fin k, p+c ≤ z (.inr (.inl j))) :
      ((k:ℤ)-1)*(k+k*c+1)+k*c ≤ q := by
    have e : (k:ℤ)*(p+c) ≤ q+p := by
      rw [← (totals ok).2]
      simpa [mul_comm] using (sum_le_sum (s:=univ) (fun j _ => hc j))
    have H : (k:ℤ)+k*c+1 ≤ p := by linarith
    have K : (0:ℤ) ≤ (k:ℤ)-1 := by omega
    linarith [mul_le_mul_of_nonneg_left H K]
  constructor
  · suffices hh : ∀ j : Fin k, p+0 ≤ z (.inr (.inl j)) by linarith [f 0 hh]
    intro j
    have e := (weak _ _).mpr (right j).le
    unfold err at e
    rw [(shared 0 j _ _).2] at e
    have a : (p:ℝ) ≤ z (.inr (.inl j)) := by linarith [(abs_le.mp e).2]
    simpa using (show p ≤ z (.inr (.inl j)) by exact_mod_cast a)
  intro strong
  suffices hh : ∀ j : Fin k, p+1 ≤ z (.inr (.inl j)) by unfold D; linarith [f 1 hh]
  intro j
  have e := (strong _ _).mpr (right j)
  unfold err at e
  rw [(shared 0 j _ _).2] at e
  have a : (p:ℝ) < z (.inr (.inl j)) := by linarith [(abs_lt.mp e).2]
  have r : p < z (.inr (.inl j)) := by exact_mod_cast a
  omega

end Msverify.K3.Compress.Example
