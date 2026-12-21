module
public import PlanarCover.Negative
public import PlanarCover.WalkLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! The base-two certificates imply strict violations with real constants,
real expected cover times and natural logarithms. -/
@[expose] public section
noncomputable section
namespace Cover
open Real Heap Finset

def price (n D : ℕ) : ℝ := (n:ℝ) * (log n)^2 / log ((D:ℝ)+2)

lemma price_pos (D : ℕ) {n : ℕ} (h : 1 < n) : 0 < price n D := by
  have hn : 1 < (n:ℝ) := by exact_mod_cast h
  have p := log_pos hn
  have q : 0 < log ((D:ℝ)+2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) D])
  have np : 0 < (n:ℝ) := by linarith
  unfold price
  positivity

lemma heap_conversion {A h n l D : ℕ} {c : ℝ} (p : 0 < c)
    (hc : 1 < c * A * log 2) (hl : 0 < l) (hd : D+2 ≤ 2^l)
    (hn : 1 < n) (lo : 2^h ≤ n) :
    (n:ℝ)*h^2/(A*l:ℝ) < c*price n D := by
  have t : 0 < log 2 := log_pos (by norm_num)
  have a : 0 < (A:ℝ) := by
    have := pos_of_mul_pos_left (by linarith : 0 < c * A * log 2) t.le
    exact pos_of_mul_pos_right this p.le
  have b : 0 < (l:ℝ) := by exact_mod_cast hl
  have nl : 1 < (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have d : 1 < (D:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have u := log_le_log (by positivity : 0 < (2:ℝ)^h) (by exact_mod_cast lo : (2:ℝ)^h ≤ n)
  have v := log_le_log (by linarith : 0 < (D:ℝ)+2) (by exact_mod_cast hd : (D:ℝ)+2 ≤ 2^l)
  rw [log_pow] at u v
  have y := log_pos nl
  have z := log_pos d
  have m : (h:ℝ)^2*log ((D:ℝ)+2)*log 2 ≤ (log n)^2*l := calc
    _ ≤ (h:ℝ)^2*(l*log 2)*log 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left v (sq_nonneg _)) t.le
    _ = ((h:ℝ)*log 2)^2*l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u 2) b.le
  have f := mul_lt_mul_of_pos_right hc (by positivity : 0 < (log n)^2*l)
  unfold price
  field_simp
  apply lt_of_mul_lt_mul_right _ t.le
  linarith only [m,f]

/-- The degree is fixed before the order threshold. The same finite graph
bounds the real expectation strictly for all starts. -/
theorem heap_witness {c : ℝ} (p : 0 < c) :
    ∃ D : ℕ, 3 ≤ D ∧ ∀ n₀ : ℕ, ∃ b k : ℕ,
      let n := Fintype.card (V b k)
      n₀ ≤ n ∧ 1 < n ∧ SimpleConnected (N b k) ∧
      (∀ x, (N b k x).card ≤ D) ∧
      ∀ x, Summable (Law.tailProb (N b k) x) ∧ Law.expected (N b k) x < c*price n D := by
  have t : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨A,m⟩ := exists_nat_gt (1/(c*log 2))
  have h := (div_lt_iff₀ (by positivity : 0 < c * log 2)).mp m
  have ha : 0 < A := by
    have t : (0:ℝ) < A := lt_trans (by positivity) m
    exact_mod_cast t
  obtain ⟨D,l,good,hl,hd,r⟩ := counterexamples A ha
  refine ⟨D,good,?_⟩
  intro n₀
  obtain ⟨b,k,j,v,_,jlo,sc,cap,f⟩ := r (n₀+2)
  have u : 1 < Fintype.card (V b k) := by omega
  have y := heap_conversion p (A := A) (by linarith only [h]) hl hd u jlo
  refine ⟨b,k,by omega,u,sc,cap,?_⟩
  intro x
  have bd (i : ℕ) : (cost (N b k) i univ x : ℝ) ≤ (Fintype.card (V b k):ℝ)*j^2/(A*l:ℝ) := by
    rw [le_div_iff₀ (by positivity : 0 < (A:ℝ)*l),mul_comm]
    exact_mod_cast f x i
  have hit := Law.expectation (N b k) x bd
  exact ⟨hit.1,hit.2.trans_lt y⟩

end Cover
end
