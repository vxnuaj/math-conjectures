/-
Liu and Reis, arXiv:2511.18546v1, Theorem 1 (existence part).
The witness is built by earliest deadlines. We use a forward invariant
for each future horizon, in place of the last exceptional time in Lemma 8.
-/
import Msverify.ExternalInputs.ExternalInputs

namespace Msverify.ExternalInputs.Chairman

open Finset

variable {m n k : ℕ} {D e : ℝ}

private structure Scale (m : ℕ) (D e : ℝ) : Prop where
  rows : 1 < m
  pos : 0 < e
  eq : (2 * (m : ℝ) - 2) * e = D

private lemma Scale.total (h : Scale m D e) : m * e ≤ D := by
  have hm : 2 ≤ (m : ℝ) := by exact_mod_cast h.rows
  rw [← h.eq]
  exact mul_le_mul_of_nonneg_right (by linarith) h.pos.le

private lemma Scale.bound (h : Scale m D e) : 0 ≤ D - e := by
  have hm : 1 < (m : ℝ) := by exact_mod_cast h.rows
  exact sub_nonneg.mpr ((le_mul_of_one_le_left h.pos.le hm.le).trans h.total)

private lemma Scale.threshold (h : Scale m D e) {w : ℝ} (hw : w ≤ D) :
    w - (D - e) ≤ min (w / m) e := by
  have hm : 1 < (m : ℝ) := by exact_mod_cast h.rows
  apply le_min _ (by linarith)
  apply (le_div_iff₀ (by linarith : 0 < (m : ℝ))).mpr
  linarith [h.total, mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hm.le)]

/-- Select a row acceptable now and urgent by any horizon by which some
acceptable row is urgent. The search includes the current prefix. -/
private lemma earliest {X N : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {w B : ℝ}
    (hm : 1 < m) (hsum : ∑ i ∈ range m, X i = w)
    (hmono : ∀ i < m, ∀ a b : ℕ, a ≤ b → b ≤ n → P a i ≤ P b i) (k : ℕ) (e : ℝ) :
    ∃ r < m, min (w / m) e ≤ X r ∧
      ∀ t, k ≤ t → t ≤ n → ∀ i < m, min (w / m) e ≤ X i →
        B ≤ P t i - N i → B ≤ P t r - N r := by
  classical
  let C := fun i => i < m ∧ min (w / m) e ≤ X i
  have hc : ∃ i, C i := by
    by_contra h
    have small (i) (hi : i ∈ range m) : X i < w / m := by
      by_contra! hi'
      exact h ⟨i, mem_range.mp hi, (min_le_left _ _).trans hi'⟩
    have lt := sum_lt_sum_of_nonempty
      (show (range m).Nonempty from ⟨0, mem_range.mpr (by omega)⟩) small
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [hsum, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm'] at lt
    exact (lt_irrefl w) lt
  let U := fun t => k ≤ t ∧ t ≤ n ∧ ∃ i, C i ∧ B ≤ P t i - N i
  by_cases hu : ∃ t, U t
  · obtain ⟨_, _, r, hr, hurg⟩ := Nat.find_spec hu
    refine ⟨r, hr.1, hr.2, fun t ht htn i hi hci hui => ?_⟩
    have ht' := Nat.find_min' hu (m := t) ⟨ht, htn, i, ⟨hi, hci⟩, hui⟩
    exact hurg.trans (sub_le_sub (hmono r hr.1 _ _ ht' htn) le_rfl)
  · obtain ⟨r, hr⟩ := hc
    exact ⟨r, hr.1, hr.2, fun t ht htn i hi hci hui =>
      (hu ⟨t, ht, htn, i, ⟨hi, hci⟩, hui⟩).elim⟩

/-- X is today's discrepancy, Z the fractional total at the horizon
minus today's assigned total. -/
private def Reserve (m : ℕ) (D e : ℝ) (X Z : ℕ → ℝ) : Prop :=
  ∃ I ⊆ range m, (∀ i < m, D - e ≤ Z i → i ∈ I) ∧
    (∀ i ∈ I, -e ≤ Z i) ∧ (∑ i ∈ I, (X i + e)) ≤ D

private lemma Reserve.bound {X : ℕ → ℝ} (h : Reserve m D e X X) {i : ℕ} (hi : i < m) :
    X i ≤ D - e := by
  obtain ⟨I, _, hall, hlow, hsum⟩ := h
  by_cases hu : D - e ≤ X i
  · have nonneg (j) (hj : j ∈ I) : 0 ≤ X j + e := by linarith [hlow j hj]
    have hle := (single_le_sum nonneg (hall i hi hu)).trans hsum
    linarith
  · exact le_of_not_ge hu

private def award (r : ℕ) (w : ℝ) (i : ℕ) : ℝ := if i = r then w else 0

private lemma sum_award {r : ℕ} {I : Finset ℕ} (hr : r ∈ I) (w : ℝ) :
    ∑ i ∈ I, award r w i = w := by
  simp [award, hr]

/-- Update the reserve for a single horizon. Y records the discrepancy
after receipt of the fractional column, before assigning the whole weight. -/
private lemma Reserve.step {X Y Z : ℕ → ℝ} {r : ℕ} {w : ℝ}
    (h : Reserve m D e X Z) (scale : Scale m D e) (hr : r < m) (hw : w ≤ D)
    (hinc : ∀ i < m, X i ≤ Y i) (hsum : ∑ i ∈ range m, (Y i - X i) = w)
    (hpick : ∀ i < m, min (w / m) e ≤ Y i → D - e ≤ Z i → D - e ≤ Z r) :
    Reserve m D e (fun i => Y i - award r w i) (fun i => Z i - award r w i) := by
  by_cases hu : D - e ≤ Z r
  · obtain ⟨I, hI, hall, hlow, htotal⟩ := h
    have hrI := hall r hr hu
    refine ⟨I, hI, ?_, ?_, ?_⟩
    · intro i hi hiu
      by_cases hir : i = r
      · exact hir.symm ▸ hrI
      · exact hall i hi (by simpa [award, hir] using hiu)
    · intro i hi
      by_cases hir : i = r
      · subst i
        simp only [award, if_true]
        linarith
      · simpa [award, hir] using hlow i hi
    · have hle : (∑ i ∈ I, (Y i - X i)) ≤ w :=
        (sum_le_sum_of_subset_of_nonneg hI
          (fun i hi _ => sub_nonneg.mpr (hinc i (mem_range.mp hi)))).trans hsum.le
      rw [sum_sub_distrib] at hle
      rw [sum_add_distrib] at htotal
      rw [sum_add_distrib, sum_sub_distrib, sum_award hrI]
      linarith
  · let J := (range m).filter (fun i => D - e ≤ Z i)
    have hJ : J ⊆ range m := filter_subset _ _
    have nr : r ∉ J := fun hrJ => hu (mem_filter.mp hrJ).2
    have card : J.card < m := by
      rw [← card_range m]
      exact card_lt_card ((ssubset_iff_of_subset hJ).mpr ⟨r, mem_range.mpr hr, nr⟩)
    have ne (i) (hi : i ∈ J) : i ≠ r := fun eq => nr (eq ▸ hi)
    refine ⟨J, hJ, ?_, ?_, ?_⟩
    · intro i hi hiu
      by_cases hir : i = r
      · subst i
        simp only [award, if_true] at hiu
        have hw' : 0 ≤ w := by
          rw [← hsum]
          exact sum_nonneg (fun j hj => sub_nonneg.mpr (hinc j (mem_range.mp hj)))
        exact (hu (by linarith)).elim
      · exact mem_filter.mpr ⟨mem_range.mpr hi, by simpa [award, hir] using hiu⟩
    · intro i hi
      have hiu := (mem_filter.mp hi).2
      have hd : 0 ≤ D := by linarith [scale.bound, scale.pos]
      simp only [award, if_neg (ne i hi), sub_zero]
      linarith
    · calc
        ∑ i ∈ J, (Y i - award r w i + e) ≤ ∑ _i ∈ J, (2 * e) := by
          apply sum_le_sum
          intro i hi
          have small : Y i < min (w / m) e := lt_of_not_ge fun hci =>
            hu (hpick i (mem_range.mp (hJ hi)) hci (mem_filter.mp hi).2)
          simp only [award, if_neg (ne i hi), sub_zero]
          linarith [min_le_right (w / m) e]
        _ = (2 * J.card : ℝ) * e := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * (m : ℝ) - 2) * e := by
          have le : (J.card : ℝ) + 1 ≤ m := by exact_mod_cast card
          exact mul_le_mul_of_nonneg_right (by linarith) scale.pos.le
        _ = D := scale.eq

private noncomputable def mass (d : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (t i : ℕ) :=
  ∑ j ∈ range t, d j * x i j

/-- With exactly one selected row per column the indicator is an assignment. -/
def indicator (s : ℕ → ℕ) (i j : ℕ) : ℝ := if i = s j then 1 else 0

lemma integral {s : ℕ → ℕ} (hs : ∀ j < n, s j < m) :
    IntegralAssignment m n (indicator s) := by
  refine ⟨fun i _ j _ => ?_, fun j hj => ?_⟩
  · unfold indicator
    split <;> simp
  · simp [indicator, hs j hj]

variable {d : ℕ → ℝ} {x : ℕ → ℕ → ℝ}

private lemma mass_mono (hx : FractionalAssignment m n x) (hd : ∀ j < n, 0 < d j) :
    ∀ i < m, ∀ a b : ℕ, a ≤ b → b ≤ n → mass d x a i ≤ mass d x b i := by
  intro i hi a b hab hbn
  apply sum_le_sum_of_subset_of_nonneg (range_mono hab)
  intro j hj _
  have hjn := lt_of_lt_of_le (mem_range.mp hj) hbn
  exact mul_nonneg (hd j hjn).le (hx.1 i hi j hjn).1

private lemma mass_update (s : ℕ → ℕ) (d : ℕ → ℝ) (k r : ℕ) {t : ℕ} (ht : t ≤ k) (i : ℕ) :
    mass d (indicator (Function.update s k r)) t i = mass d (indicator s) t i := by
  apply sum_congr rfl
  intro j hj
  have ne := (lt_of_lt_of_le (mem_range.mp hj) ht).ne
  simp [indicator, Function.update_of_ne ne]

private lemma mass_next (s : ℕ → ℕ) (d : ℕ → ℝ) (k r i : ℕ) :
    mass d (indicator (Function.update s k r)) (k+1) i =
      mass d (indicator s) k i + award r (d k) i := by
  rw [← mass_update s d k r (le_refl k) i]
  simp [mass, sum_range_succ, indicator, award, mul_ite]

private structure Ready (m n k : ℕ) (D e : ℝ) (P : ℕ → ℕ → ℝ) (N : ℕ → ℝ) : Prop where
  balanced : ∑ i ∈ range m, (P k i - N i) = 0
  lower : ∀ i < m, -(D - e) ≤ P k i - N i
  reserve : ∀ t, k ≤ t → t ≤ n →
    Reserve m D e (fun i => P k i - N i) (fun i => P t i - N i)

private lemma Ready.bound {P : ℕ → ℕ → ℝ} {N : ℕ → ℝ}
    (h : Ready m n k D e P N) (hk : k ≤ n) (i : ℕ) (hi : i < m) :
    |P k i - N i| ≤ D - e :=
  abs_le.mpr ⟨h.lower i hi, (h.reserve k le_rfl hk).bound hi⟩

private lemma initial (hx : FractionalAssignment m n x) (hd : ∀ j < n, 0 < d j)
    (scale : Scale m D e) (s : ℕ → ℕ) :
    Ready m n 0 D e (mass d x) (mass d (indicator s) 0) := by
  have z (y : ℕ → ℕ → ℝ) (i) : mass d y 0 i = 0 := by simp [mass]
  constructor
  · simp [z]
  · intro i _
    rw [z, z, sub_zero]
    exact neg_nonpos.mpr scale.bound
  · intro t _ ht
    refine ⟨range m, Subset.rfl, fun i hi _ => mem_range.mpr hi, ?_, ?_⟩
    · intro i hi
      have hle := mass_mono hx hd i (mem_range.mp hi) 0 t (Nat.zero_le _) ht
      rw [z] at hle
      simp only [z, sub_zero]
      exact (neg_nonpos.mpr scale.pos.le).trans hle
    · simpa [z] using scale.total

private lemma advance {N : ℕ → ℝ}
    (hx : FractionalAssignment m n x) (hd : ∀ j < n, 0 < d j)
    (hk : k < n) (hw : d k ≤ D) (scale : Scale m D e)
    (h : Ready m n k D e (mass d x) N) :
    ∃ r < m, Ready m n (k+1) D e (mass d x) (fun i => N i + award r (d k) i) := by
  let X := fun i => mass d x k i - N i
  let Y := fun i => mass d x (k+1) i - N i
  have inc (i) (hi : i < m) : X i ≤ Y i :=
    sub_le_sub (mass_mono hx hd i hi _ _ (Nat.le_succ k) hk) le_rfl
  have hsum : ∑ i ∈ range m, (Y i - X i) = d k := by
    calc
      _ = ∑ i ∈ range m, d k * x i k := by
        apply sum_congr rfl
        intro i _
        simp only [X, Y, mass, sum_range_succ]
        ring
      _ = d k := by rw [← mul_sum, hx.2 k hk, mul_one]
  have total : ∑ i ∈ range m, Y i = d k := by
    rw [sum_sub_distrib, show ∑ i ∈ range m, X i = 0 from h.balanced, sub_zero] at hsum
    exact hsum
  obtain ⟨r, hr, hc, hpick⟩ :=
    earliest (B := D-e) (N := N) scale.rows total (mass_mono hx hd) (k+1) e
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · simp only [← sub_sub]
    rw [sum_sub_distrib, sum_award (mem_range.mpr hr), total, sub_self]
  · intro i hi
    rw [← sub_sub]
    change -(D-e) ≤ Y i - award r (d k) i
    by_cases hir : i = r
    · subst i
      rw [award, if_pos rfl]
      linarith [(scale.threshold hw).trans hc]
    · rw [award, if_neg hir, sub_zero]
      exact (h.lower i hi).trans (inc i hi)
  · intro t ht htn
    simp only [← sub_sub]
    exact (h.reserve t (by omega) htn).step scale hr hw inc hsum (hpick t ht htn)

/-- The same row choices must work at every prefix already processed. -/
private lemma partial_assignment
    (hx : FractionalAssignment m n x) (hd : ∀ j < n, 0 < d j)
    (hD : ∀ j < n, d j ≤ D) (scale : Scale m D e) (hk : k ≤ n) :
    ∃ s : ℕ → ℕ, (∀ j < k, s j < m) ∧
      Ready m n k D e (mass d x) (mass d (indicator s) k) ∧
      ∀ i < m, ∀ t ≤ k, |mass d x t i - mass d (indicator s) t i| ≤ D-e := by
  induction k with
  | zero =>
    have h := initial hx hd scale (fun _ => 0)
    refine ⟨_, fun j hj => by omega, h, fun i hi t ht => ?_⟩
    rw [Nat.eq_zero_of_le_zero ht]
    exact h.bound hk i hi
  | succ k ih =>
    obtain ⟨s, hs, h, old⟩ := ih (by omega)
    obtain ⟨r, hr, next⟩ := advance hx hd hk (hD k hk) scale h
    have hnew : Ready m n (k+1) D e (mass d x)
        (mass d (indicator (Function.update s k r)) (k+1)) := by
      rw [show mass d (indicator (Function.update s k r)) (k+1) =
        (fun i => mass d (indicator s) k i + award r (d k) i) from funext (mass_next s d k r)]
      exact next
    refine ⟨_, ?_, hnew, ?_⟩
    · intro j hj
      by_cases eq : j = k
      · simpa [eq] using hr
      · rw [Function.update_of_ne eq]
        exact hs j (by omega)
    · intro i hi t ht
      by_cases eq : t = k+1
      · subst t
        exact hnew.bound hk i hi
      · rw [mass_update s d k r (by omega)]
        exact old i hi t (by omega)

/-- A simultaneous row selection at the weighted chairman bound. -/
theorem select (hm : 1 < m) (hx : FractionalAssignment m n x)
    (hd : ∀ j < n, 0 < d j) (hD : IsMaximumOn n d D) :
    ∃ s : ℕ → ℕ, (∀ j < n, s j < m) ∧
      ∀ i < m, ∀ t ≤ n,
        |∑ j ∈ range t, d j * (x i j - indicator s i j)| ≤
          (1 - 1 / (2 * (m : ℝ) - 2)) * D := by
  let e := D / (2 * (m : ℝ) - 2)
  obtain ⟨j, hj, heq⟩ := hD.2
  have pos : 0 < D := heq ▸ hd j hj
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have den : 0 < 2 * (m : ℝ) - 2 := by linarith
  have scale : Scale m D e := ⟨hm, div_pos pos den, mul_div_cancel₀ _ den.ne'⟩
  obtain ⟨s, hs, _, good⟩ := partial_assignment hx hd hD.1 scale (le_refl n)
  refine ⟨s, hs, fun i hi t ht => ?_⟩
  have eq : (1 - 1 / (2 * (m : ℝ) - 2)) * D = D - e := by
    unfold e
    ring
  simp only [eq, mul_sub, sum_sub_distrib]
  exact good i hi t ht

end Msverify.ExternalInputs.Chairman

namespace Msverify.ExternalInputs

/-- E10, exactly the finite existential interface. No running-time claim. -/
theorem liuReis (m n : ℕ) (x : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (D : ℝ) :
    LiuReisStatement m n x d D := by
  intro hm _ hx hd hD
  obtain ⟨s, hs, h⟩ := Chairman.select hm hx hd hD
  exact ⟨Chairman.indicator s, Chairman.integral hs, h⟩

end Msverify.ExternalInputs
