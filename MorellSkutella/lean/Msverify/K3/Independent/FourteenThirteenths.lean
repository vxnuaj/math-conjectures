/- The strict 14/13 estimate of the independent audit, using five fixed tests. -/
import Msverify.K3.Independent.RatioBridge
import Msverify.K3.Independent.SevenSixths

namespace Msverify.K3.FourteenThirteenths

open Game Game.Ratio C1

def Allowed (q p : ℕ) : Prop :=
  (q = 6 ∧ p = 1) ∨ (q = 3 ∧ p = 1) ∨ (q = 2 ∧ p = 1) ∨
  (q = 3 ∧ p = 2) ∨ (q = 1 ∧ p = 1)

theorem select_ratio {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ q p : ℕ, Allowed q p ∧
      2 * |(q : ℝ) * t - p| < 2 + t ∧
      -(1/13) ≤ ((q : ℝ) * t - p) / (2 * q + p) ∧
      ((q : ℝ) * t - p) / (2 * q + p) ≤ 1/26 := by
  rcases le_total t (1/6) with h6|h6
  · refine ⟨6, 1, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  rcases le_total t (1/3) with h3|h3
  · refine ⟨3, 1, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  rcases le_total t (1/2) with h2|h2
  · refine ⟨2, 1, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  rcases le_total t (10/13) with h10|h10
  · refine ⟨3, 2, by simp [Allowed], ?_⟩
    norm_num
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
    constructor <;> constructor <;> linarith
  refine ⟨1, 1, by simp [Allowed], ?_⟩
  norm_num
  rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
  constructor <;> constructor <;> linarith

theorem parameters {q p : ℕ} (ha : Allowed q p) :
    0 < p ∧ p ≤ q ∧ (p = 1 ∨ 2*q = 3*p) := by
  unfold Allowed at ha
  omega

theorem anchor {q p : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (shape : p = 1 ∨ 2*q = 3*p) : Strict (vector q p) q := by
  intro V A fv fa ev ea u v s l x ac hi hn hx
  have hq := hp.trans_le hpq
  let d (i) : ℝ := vector q p i
  have hd (i) : 0 < d i := by
    fin_cases i <;> simp [d,vector,hp,hq]
  have hs : Antitone (d ∘ Equiv.refl _) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [d,vector, hpq] at hij ⊢
  have h0 : SevenSixths.loss q p ≤ 0 := by
    unfold SevenSixths.loss
    rcases shape with rfl|h
    · refine (min_le_left _ _).trans ((PriceBounds.surcharge_le
        (by norm_num : (0:ℝ) < ((1:ℕ):ℝ)) (by exact_mod_cast hpq) hq).trans ?_)
      simp [hq.ne']
    · have eq : 2*(q:ℝ) = 3*p := by exact_mod_cast h
      refine (min_le_right _ _).trans ?_
      rw [show (p:ℝ) - 2*q/3 = 0 by linarith,abs_zero]
  obtain ⟨r,hr,_⟩ := SevenSixths.by_ratio u v s l d x ac hi hn hd hx (Equiv.refl _) hs
  refine ⟨r,fun a => (hr a).trans_le ?_⟩
  rw [sorted_maximum hs]
  exact add_le_of_nonpos_right h0

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

theorem middle (u v : A → V) (s : V) (l : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (ac : Acyclic u v) (hi : Function.Injective l)
    (hn : ∀ i, l i ≠ s) (hd : ∀ i, 0 < d i) (hx : EquationOne u v s l d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) :
    ∃ r : Routing u v s l, (∀ a, |routingLoad u v d r a - x a| <
      largest d + d (σ 1)/13) ∧ ∀ a, x a = 0 → ∀ i, (r i).flow a = 0 := by
  have ht : d (σ 2) / d (σ 1) ≤ 1 :=
    (div_le_one (hd _)).mpr (hs (by decide : (1:Fin 3) ≤ 2))
  obtain ⟨q,p,h,hm,hlo,hhi⟩ := select_ratio (div_pos (hd _) (hd _)) ht
  obtain ⟨hp,hpq,shape⟩ := parameters h
  have hhi' : ((q:ℝ)*(d (σ 2)/d (σ 1))-p)/(2*q+p) ≤ (1/13)/2 := by linarith
  obtain ⟨r,hr,hz⟩ := Bridge.transfer ac hi hn hd hx σ hs rfl
    (hp.trans_le hpq) (anchor hp hpq shape) hm (show (0:ℝ)<1/13 by norm_num) hlo hhi'
  refine ⟨r,fun a => (hr a).trans_eq ?_,hz⟩
  ring

/-- Single tuple, arbitrary three positive real demands in any order,
all finite DAGs, both discrepancies strict, unused reference arcs avoided. -/
theorem universal (u v : A → V) (s : V) (l : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (ac : Acyclic u v) (hi : Function.Injective l)
    (hn : ∀ i, l i ≠ s) (hd : ∀ i, 0 < d i) (hx : EquationOne u v s l d x) :
    ∃ r : Routing u v s l, (∀ a, |routingLoad u v d r a - x a| <
      14 * largest d / 13) ∧ ∀ a, x a = 0 → ∀ i, (r i).flow a = 0 := by
  obtain ⟨σ,hs⟩ := exists_sort d
  obtain ⟨r,hr,hz⟩ := middle u v s l d x ac hi hn hd hx σ hs
  have hu : d (σ 1) ≤ largest d := Finset.le_sup' _ (Finset.mem_univ _)
  exact ⟨r,fun a => (hr a).trans_le (by linarith),hz⟩

end Msverify.K3.FourteenThirteenths
