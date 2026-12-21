/- A conditional universal bound from one strict eleven-slot test. -/
import Msverify.K3.Independent.FourteenThirteenths
import Msverify.K3.Independent.EventGapAlphabet

namespace Msverify.K3.ThirtyFive

open Game Game.Ratio C1

def Allowed (q p : ℕ) : Prop :=
  (q = 9 ∧ p = 1) ∨
  (q = 5 ∧ p = 1) ∨
  (q = 3 ∧ p = 1) ∨
  (q = 2 ∧ p = 1) ∨
  (q = 3 ∧ p = 2) ∨
  (q = 4 ∧ p = 3) ∨
  (q = 1 ∧ p = 1)

theorem select_ratio {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ q p : ℕ, Allowed q p ∧
      2 * |(q : ℝ) * t - p| < 2 + t ∧
      -(2/35) ≤ ((q : ℝ) * t - p) / (2 * q + p) ∧
      ((q : ℝ) * t - p) / (2 * q + p) ≤ 1/35 := by
  rcases le_total t (1/9) with h0|h0
  · refine ⟨9, 1, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  rcases le_total t (1/5) with h1|h1
  · refine ⟨5, 1, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  rcases le_total t (3/8) with h2|h2
  · refine ⟨3, 1, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  rcases le_total t (8/15) with h3|h3
  · refine ⟨2, 1, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  rcases le_total t (7/10) with h4|h4
  · refine ⟨3, 2, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  rcases le_total t (29/35) with h5|h5
  · refine ⟨4, 3, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  refine ⟨1, 1, by simp [Allowed], ?_⟩
  norm_num
  rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
  constructor <;> constructor <;> linarith

theorem parameters {q p : ℕ} (ha : Allowed q p) :
    0 < p ∧ p ≤ q ∧ (p = 1 ∨ 2*q = 3*p ∨ (q = 4 ∧ p = 3)) := by
  unfold Allowed at ha
  omega

theorem anchor (h : Strict (vector 4 3) 4) {q p : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (shape : p = 1 ∨ 2*q = 3*p ∨ (q = 4 ∧ p = 3)) : Strict (vector q p) q := by
  rcases shape with h1|h2|⟨rfl,rfl⟩
  · exact FourteenThirteenths.anchor hp hpq (Or.inl h1)
  · exact FourteenThirteenths.anchor hp hpq (Or.inr h2)
  exact h

theorem from_table {ι : Type} {S : ι → Stable.Pattern 3 11 → Prop}
    {t : Fin 11 → Fin 3} {i : ι} (copy : Copies t (vector 4 3))
    (closed : Stable.ClosedOn (Alphabet.small 4 3) (Alphabet.w 4 3) 4 S)
    (goal : Stable.Goal (Alphabet.w 4 3) t (S i)) :
    Strict (vector 4 3) 4 := by
  have he : vector 4 3 = Alphabet.w 4 3 := by funext i; fin_cases i <;> rfl
  apply sufficient copy
  rw [he]
  exact Alphabet.wins (by decide) rfl rfl closed goal

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

theorem middle (test : Strict (vector 4 3) 4) (u v : A → V) (s : V) (l : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (ac : Acyclic u v) (hi : Function.Injective l)
    (hn : ∀ i, l i ≠ s) (hd : ∀ i, 0 < d i) (hx : EquationOne u v s l d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) :
    ∃ r : Routing u v s l, (∀ a, |routingLoad u v d r a - x a| <
      largest d + 2*d (σ 1)/35) ∧ ∀ a, x a = 0 → ∀ i, (r i).flow a = 0 := by
  have ht : d (σ 2) / d (σ 1) ≤ 1 :=
    (div_le_one (hd _)).mpr (hs (by decide : (1:Fin 3) ≤ 2))
  obtain ⟨q,p,h,hm,hlo,hhi⟩ := select_ratio (div_pos (hd _) (hd _)) ht
  obtain ⟨hp,hpq,shape⟩ := parameters h
  have hhi' : ((q:ℝ)*(d (σ 2)/d (σ 1))-p)/(2*q+p) ≤ (2/35)/2 := by linarith
  obtain ⟨r,hr,hz⟩ := Bridge.transfer ac hi hn hd hx σ hs rfl
    (hp.trans_le hpq) (anchor test hp hpq shape) hm (show (0:ℝ)<2/35 by norm_num) hlo hhi'
  refine ⟨r,fun a => (hr a).trans_eq ?_,hz⟩
  ring

/-- Single tuple, arbitrary three positive real demands in any order,
all finite DAGs, both discrepancies strict, unused reference arcs avoided. -/
theorem universal (test : Strict (vector 4 3) 4) (u v : A → V) (s : V) (l : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (ac : Acyclic u v) (hi : Function.Injective l)
    (hn : ∀ i, l i ≠ s) (hd : ∀ i, 0 < d i) (hx : EquationOne u v s l d x) :
    ∃ r : Routing u v s l, (∀ a, |routingLoad u v d r a - x a| <
      37 * largest d / 35) ∧ ∀ a, x a = 0 → ∀ i, (r i).flow a = 0 := by
  obtain ⟨σ,hs⟩ := exists_sort d
  obtain ⟨r,hr,hz⟩ := middle test u v s l d x ac hi hn hd hx σ hs
  have hu : d (σ 1) ≤ largest d := Finset.le_sup' _ (Finset.mem_univ _)
  exact ⟨r,fun a => (hr a).trans_le (by linarith),hz⟩

end Msverify.K3.ThirtyFive
