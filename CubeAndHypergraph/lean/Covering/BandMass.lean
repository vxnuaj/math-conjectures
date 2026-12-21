import Covering.TwoStage
import Covering.High

/-! A band around the mean level, of any prescribed integral radius. -/
open Finset Real Classical Covers.Law
noncomputable section
namespace Cube.Focus
variable {q d l m a : ℕ} [NeZero q]

def center (q m : ℕ) [NeZero q] := (m:ℝ) * (flat (Fin q)).avg nz
def left (q m a : ℕ) [NeZero q] := ⌊center q m⌋₊ - a
def right (q m a : ℕ) [NeZero q] := ⌊center q m⌋₊ + a

lemma exact_mean (q m : ℕ) [NeZero q] :
    center q m = m*(1-1/(q:ℝ)) := by
  have he : univ.filter (fun x : Fin q => x ≠ 0) = univ.erase (0 : Fin q) := by ext; simp
  unfold center nz
  rw [flat_indicator,he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (show 1 ≤ q from NeZero.one_le),Nat.cast_one,sub_div,div_self (by exact_mod_cast NeZero.ne q)]

lemma bounds (hq : 2 ≤ q) : (m:ℝ)/2 ≤ center q m ∧ center q m ≤ m := by
  constructor
  · simpa only [mul_one_div,center] using mul_le_mul_of_nonneg_left (nz_mean hq)
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  rw [exact_mean]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))

lemma widths (q m a : ℕ) [NeZero q] :
    left q m a ≤ right q m a ∧ right q m a-left q m a ≤ 2*a := by
  unfold left right
  omega

lemma band_words (q m a : ℕ) [NeZero q] :
    middle q m 0 (left q m a) (right q m a) =
      (univ.filter fun y : Word m q =>
        left q m a ≤ level univ (plain y) ∧ level univ (plain y) ≤ right q m a).card := by
  let T (r : ℕ) := univ.filter fun y : Word m q => (r:ℝ) ≤ Bernoulli.count nz y
  have bc := (widths q m a).1
  have sub : T (right q m a+1) ⊆ T (left q m a) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,le_trans (Nat.cast_le.mpr (by omega)) (mem_filter.mp hy).2⟩
  unfold middle
  rw [tail_words,tail_words,← card_sdiff_of_subset sub]
  congr 1
  ext y
  simp only [T,mem_sdiff,mem_filter,mem_univ,true_and,nz_level,Nat.cast_le]
  omega

lemma middle_bound_words (hq : 2 ≤ q) (ha : 0 < a) (m : ℕ) :
    (1-(m:ℝ)/a^2)*(q:ℝ)^m ≤ middle q m 0 (left q m a) (right q m a) := by
  let P := flat (Word m q)
  let A (y : Word m q) := left q m a ≤ level univ (plain y) ∧
    level univ (plain y) ≤ right q m a
  have hv : P.avg (fun y => (Bernoulli.count nz y-center q m)^2) ≤ (m:ℝ) := by
    simpa only [Fintype.card_fin,P,center] using Bernoulli.count_var (I := Fin m) (Y := nz (q := q))
      (fun x => by unfold nz; split <;> simp) (rfl : (flat (Fin q)).avg nz = _)
  have he : (a:ℝ)^2 * (1-P.avg (fun y => if A y then 1 else 0)) ≤ (m:ℝ) := by
    apply le_trans _ hv
    rw [← P.const 1,← Covers.Law.sub,← Covers.Law.smul]
    apply P.mono
    intro y
    split
    · simp [sq_nonneg]
    next h =>
      rw [sub_zero,mul_one,nz_level]
      let j := level univ (plain y)
      have h' : j+a ≤ ⌊center q m⌋₊ ∨ ⌊center q m⌋₊ + a+1 ≤ j := by
        unfold A left right at h
        unfold j
        omega
      rcases h' with x|x
      · have x' : (j:ℝ)+a ≤ center q m :=
          (show (j:ℝ)+a ≤ ⌊center q m⌋₊ by exact_mod_cast x).trans
            (Nat.floor_le (le_trans (by positivity) (bounds hq).1))
        rw [← neg_sq ((level univ (plain y):ℝ) - _)]
        gcongr
        linarith
      have x' : (⌊center q m⌋₊:ℝ) + a + 1 ≤ j := by exact_mod_cast x
      gcongr
      linarith [Nat.lt_floor_add_one (center q m)]
  have he' : 1-(m:ℝ)/a^2 ≤ P.avg (fun y => if A y then 1 else 0) := by
    rw [sub_le_comm,le_div_iff₀ (by positivity),mul_comm]
    exact he
  unfold P A at he'
  rw [flat_indicator,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow] at he'
  rw [band_words]
  have : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  exact (le_div_iff₀ (by positivity)).mp he'

theorem middle_bound (hq : 2 ≤ q) (hl : l ≤ d) (ha : 0 < a) :
    (1-(d:ℝ)/a^2)*number q d l ≤ middle q d l (left q (d-l) a) (right q (d-l) a) := by
  rw [number,middle,tail_factor q _ hl,tail_factor q _ hl,← Nat.mul_sub,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le d l)) (sq_nonneg _)) 1)
    (by positivity)) (middle_bound_words hq ha _)

end Cube.Focus
