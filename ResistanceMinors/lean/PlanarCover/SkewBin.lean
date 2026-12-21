module
public import PlanarCover.Matthews
public import PlanarCover.MeanHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Localizing the antisymmetric part of hitting times. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset Real
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}

omit [DecidableEq V] in
lemma bin (P : Finset V) (f : V → ℝ) (nn : ∀ x, 0 ≤ f x)
    {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (z : 2 * ∑ x, f x ≤ (P.card : ℝ) * b * B) :
    ∃ S ⊆ P, (P.card : ℝ) ≤ S.card * (2*(B+1)) ∧ ∀ u ∈ S, ∀ v ∈ S, f u - f v ≤ b := by
  let j (x) := ⌊f x / b⌋₊
  let m := ⌊B⌋₊+1
  let L := P.filter fun x => j x < m
  let R := P.filter fun x => ¬j x < m
  have p : B < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one B
  have step (x) : j x < m ↔ f x < b * m := by
    unfold j
    rw [Nat.floor_lt (div_nonneg (nn x) hb.le),div_lt_iff₀ hb,mul_comm]
  have hi : (R.card : ℝ)*(b*m) ≤ ∑ x, f x := calc
    _ = ∑ _x ∈ R, b*m := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ R, f x := sum_le_sum fun x hx =>
      le_of_not_gt fun h => (mem_filter.mp hx).2 ((step x).mpr h)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => nn _
  have sz : (P.card : ℝ) ≤ 2*L.card := by
    have a : (L.card : ℝ) + R.card = P.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := P) (fun x => j x < m)
    have c := mul_le_mul_of_nonneg_left p.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.card) hb.le)
    have r : 2*(R.card : ℝ) ≤ P.card := by
      apply le_of_mul_le_mul_right _ (mul_pos hb (hB.trans_lt p))
      linarith only [hi,z,c]
    linarith only [a,r]
  let D i := L.filter fun x => j x = i
  have pos : (range m).Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨i,_,mx⟩ := exists_max_image (range m) (fun i => (D i).card) pos
  have l : L.card ≤ (D i).card*m := by
    have h := card_le_mul_card_image_of_maps_to (s := L) (t := range m) (f := j)
      (fun a ha => mem_range.mpr (mem_filter.mp ha).2) (D i).card mx
    rwa [card_range] at h
  refine ⟨D i,(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · have k : (L.card : ℝ) ≤ (D i).card * (m : ℝ) := by exact_mod_cast l
    have t : (m : ℝ) ≤ B + 1 := by unfold m; push_cast; linarith [Nat.floor_le hB]
    linarith only [sz,k,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) (D i).card)]
  intro u hu v hv
  have up := Nat.lt_floor_add_one (f u / b)
  have dn := Nat.floor_le (div_nonneg (nn v) hb.le)
  change f u / b < (j u : ℝ) + 1 at up
  change (j v : ℝ) ≤ f v / b at dn
  rw [(mem_filter.mp hu).2,div_lt_iff₀ hb] at up
  rw [(mem_filter.mp hv).2,le_div_iff₀ hb] at dn
  linarith only [up,dn]

theorem separation (sc : SimpleConnected G) (n : 1 < Fintype.card V) (x : V)
    {P : Finset V} (p : P.Nonempty) {r t B : ℝ} (ht : 0 < t) (tr : t ≤ r) (hB : 0 ≤ B)
    (sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → 2*r ≤ Voltage.resistance G u v)
    (h : expected G x ≤ (P.card : ℝ) * t * B) :
    vol G * (r-t) * (log (P.card : ℝ) - log (2*(B+1)) - 1) ≤ expected G x := by
  have m := vol_pos sc n
  have q : 2*∑ y, skew G y ≤ (P.card : ℝ)*(2*vol G*t)*B := by
    linarith only [total_skew sc n x,mul_le_mul_of_nonneg_right h m.le]
  obtain ⟨S,sub,sz,hk⟩ := bin P (skew G) (skew_nn sc) (by positivity) hB q
  have a : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr p
  have y : 0 < 2*(B+1) := by linarith
  have e := pos_of_mul_pos_left (lt_of_lt_of_le a sz) y.le
  have logS := log_le_log a sz
  rw [log_mul e.ne' y.ne'] at logS
  have l := log_le_log e (show (S.card : ℝ) ≤ S.card + 1 by linarith)
  have b : S.Nonempty := card_pos.mp (by exact_mod_cast e)
  have Hs (u) (hu : u ∈ S) (v) (hv : v ∈ S) (ne : u ≠ v) :
      vol G * (r-t) ≤ H G v u := by
    have k := sep u (sub hu) v (sub hv) ne
    linarith only [commute sc n ne, direction sc n v u,hk u hu v hv,
      mul_le_mul_of_nonneg_left k m.le]
  refine le_trans ?_ (matthews sc n b Hs x)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg m.le (sub_nonneg.mpr tr))
  linarith only [logS,l,log_le S.card]

end Cover.Law
