/-
Multisets of labels at the ends of a series-parallel component.
See SeriesParallel.md for the scope and the strict splitting argument.
-/
import Msverify.Question

namespace Msverify.SeriesParallel

noncomputable section

variable {I : Type*} {d : I → ℝ} {D a b : ℝ} {S : Multiset I}

def mass (d : I → ℝ) (S : Multiset I) : ℝ := (S.map d).sum

@[simp]
theorem mass_zero (d : I → ℝ) : mass d 0 = 0 := by simp [mass]

@[simp]
theorem mass_cons (d : I → ℝ) (i : I) (S : Multiset I) :
    mass d (i ::ₘ S) = d i + mass d S := by simp [mass]

theorem mass_add (d : I → ℝ) (S T : Multiset I) :
    mass d (S + T) = mass d S + mass d T := by simp [mass]

theorem mass_nonneg (hd : ∀ i, 0 < d i) (S : Multiset I) : 0 ≤ mass d S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons i S ih => rw [mass_cons]; exact add_nonneg (hd i).le ih

theorem mass_eq_zero (hd : ∀ i, 0 < d i) (h : mass d S = 0) : S = 0 := by
  cases S using Multiset.induction_on with
  | empty => rfl
  | cons i S =>
    rw [mass_cons] at h
    linarith [hd i, mass_nonneg hd S]

/-- Under a strictly positive tolerance, zero flow must also get no labels.
This extra clause is needed upstream of an interior source. -/
def Fits (d : I → ℝ) (D z : ℝ) (S : Multiset I) : Prop :=
  |mass d S - z| < D ∧ (z = 0 → S = 0)

theorem fits_zero (hD : 0 < D) : Fits d D 0 0 := by simp [Fits, hD]

theorem Fits.shift (h : Fits d D a S) (ha : 0 ≤ a) (hd : ∀ i, 0 < d i)
    (T : Multiset I) : Fits d D (a + mass d T) (S + T) := by
  constructor
  · rw [mass_add, add_sub_add_right_eq_sub]
    exact h.1
  · intro hz
    have ht := mass_nonneg hd T
    rw [h.2 (by linarith), mass_eq_zero (S := T) hd (by linarith), zero_add]

/-- Stop just beyond a lower threshold. A negative threshold takes no labels. -/
theorem cross (hd : ∀ i, d i ≤ D) (S : Multiset I)
    (L : ℝ) (h : L < mass d S) :
    ∃ P Q, P + Q = S ∧ L < mass d P ∧ mass d P ≤ max 0 (L + D) := by
  induction S using Multiset.induction_on generalizing L with
  | empty =>
    refine ⟨0,0,zero_add _,h,?_⟩
    rw [mass_zero]
    exact le_max_left _ _
  | cons i S ih =>
    by_cases hn : L < 0
    · exact ⟨0,_,zero_add _, by rwa [mass_zero], by rw [mass_zero]; exact le_max_left _ _⟩
    rw [mass_cons] at h
    obtain ⟨P,Q,hpq,hp,hu⟩ := ih (L - d i) (by linarith)
    refine ⟨i ::ₘ P, Q, by rw [Multiset.cons_add, hpq], ?_, ?_⟩
    · rw [mass_cons]
      linarith
    · rw [mass_cons]
      rw [max_eq_right (by linarith [hd i] : 0 ≤ L - d i + D)] at hu
      exact le_trans (by linarith) (le_max_right _ _)

/-- Split a given multiset simultaneously within the two strict intervals. -/
theorem Fits.split (h : Fits d D (a+b) S) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : 0 < D) (hd : ∀ i, d i ≤ D) :
    ∃ P Q, P + Q = S ∧ Fits d D a P ∧ Fits d D b Q := by
  rcases ha.eq_or_lt with h0|ha
  · subst a
    rw [zero_add] at h
    exact ⟨0,S,zero_add _,fits_zero hD,h⟩
  rcases hb.eq_or_lt with h0|hb
  · subst b
    rw [add_zero] at h
    exact ⟨S,0,add_zero _,h,fits_zero hD⟩
  obtain ⟨hl,hu⟩ := abs_lt.mp h.1
  have hm : max a (mass d S - b) - D < mass d S := by
    rw [sub_lt_iff_lt_add]
    exact max_lt (by linarith) (by linarith)
  obtain ⟨P,Q,hpq,hp,hq⟩ := cross hd S _ hm
  rw [sub_add_cancel, max_eq_right (ha.le.trans (le_max_left _ _))] at hq
  have ht : mass d P + mass d Q = mass d S := by rw [← mass_add, hpq]
  refine ⟨P,Q,hpq,⟨abs_lt.mpr ?_,fun h0 => (ha.ne' h0).elim⟩,
    ⟨abs_lt.mpr ?_,fun h0 => (hb.ne' h0).elim⟩⟩
  all_goals
    rcases le_total a (mass d S - b) with h|h
    · rw [max_eq_right h] at hp hq
      constructor <;> linarith
    · rw [max_eq_left h] at hp hq
      constructor <;> linarith

variable [Fintype I] [DecidableEq I] {V : Type*} [DecidableEq V]

def atVertex (t : I → V) (v : V) : Multiset I :=
  (Finset.univ.filter fun i => t i = v).val

theorem count_atVertex (t : I → V) (v : V) (i : I) :
    ((atVertex t v).count i : ℤ) = if t i = v then 1 else 0 := by
  unfold atVertex
  rw [Multiset.count_eq_of_nodup (Finset.nodup _)]
  simp

theorem mass_count (d : I → ℝ) (S : Multiset I) :
    mass d S = ∑ i, d i * ((S.count i : ℤ) : ℝ) := by
  rw [mass, Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul, Int.cast_natCast, mul_comm _ (d _)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [Multiset.count_eq_zero.mpr (by simpa using hi)]
    simp

omit [DecidableEq I] in
theorem balance_away {s v : V} (hv : v ≠ s) (t : I → V) (d : I → ℝ) :
    multiflowBalance s t d v = -mass d (atVertex t v) := by
  change multiflowBalance s t d v = -(∑ i ∈ Finset.univ.filter (fun i => t i = v), d i)
  rw [Finset.sum_filter]
  simp [multiflowBalance, realEndpointBalance, hv, eq_comm]

end

end Msverify.SeriesParallel
