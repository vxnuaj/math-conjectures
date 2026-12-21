module
public import PlanarCover.SkewBin
public import PlanarCover.PowerLaw
public import PlanarCover.TreeSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! From graph-distance comparison to a large resistance packing. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset Real Voltage

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    {D m : ℕ} {F r : ℝ}

lemma ball_bound (cap : ∀ x, (G x).card ≤ D) (x : V) (i : ℕ) :
    (ball G x i).card ≤ (D+2)^i := by
  classical
  induction i with
  | zero => simp [ball]
  | succ i ih =>
    let S := ball G x i
    have sub : univ.filter (adj G S) ⊆ S.biUnion G := fun v h =>
      mem_biUnion.mpr (mem_filter.mp h).2
    have step : (univ.filter (adj G S)).card ≤ S.card * D := calc
      _ ≤ ∑ u ∈ S, (G u).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _u ∈ S, D := sum_le_sum fun u _ => cap u
      _ = _ := by simp
    rw [ball.eq_2,pow_succ]
    refine (card_union_le _ _).trans ?_
    calc
      _ ≤ S.card + S.card*D := Nat.add_le_add_left step _
      _ ≤ S.card*(D+2) := by rw [Nat.mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma symmetric_R (sc : SimpleConnected G) (n : 1 < Fintype.card V) (u v : V) :
    resistance G v u = resistance G u v := by
  by_cases ne : u = v
  · rw [ne]
  apply mul_left_cancel₀ (vol_pos sc n).ne'
  rw [← commute sc n ne,← commute sc n (Ne.symm ne),add_comm]

lemma pack_ball (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (cap : ∀ x, (G x).card ≤ D) (pos : 0 < F) (cmp : Compared G F)
    (small : F*(2*r) < (m:ℝ)+1) :
    ∃ P : Finset V, Fintype.card V ≤ P.card * (D+2)^m ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → 2*r ≤ resistance G u v := by
  classical
  let A (S : Finset V) := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2*r ≤ resistance G u v
  let Z := (univ : Finset V).powerset.filter A
  have o : Z.Nonempty := ⟨∅,by simp [Z,A]⟩
  obtain ⟨P,h,mx⟩ := exists_max_image Z card o
  have a : A P := (mem_filter.mp h).2
  have sub : univ ⊆ P.biUnion (fun p => ball G p m) := by
    intro u _
    by_contra H
    have far (v) (hv : v ∈ P) : u ∉ ball G v m :=
      fun e => H (mem_biUnion.mpr ⟨v,hv,e⟩)
    have out : u ∉ P := fun hu => far u hu (center G _ _)
    have sep (v) (hv : v ∈ P) : 2*r ≤ resistance G u v := by
      have z : m+1 ≤ distance G u v := (far_iff sc).mp (far v hv)
      apply le_of_mul_le_mul_left _ pos
      exact (small.le.trans (by exact_mod_cast z : (m:ℝ)+1 ≤ distance G u v)).trans
        (cmp u v (fun e => out (e ▸ hv)))
    have good : insert u P ∈ Z := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      intro v hv w hw ne
      rcases mem_insert.mp hv with ev|av <;> rcases mem_insert.mp hw with ew|aw
      · exact (ne (ev.trans ew.symm)).elim
      · rw [ev]; exact sep _ aw
      · rw [ew,symmetric_R sc n]; exact sep _ av
      · exact a _ av _ aw ne
    have q := mx _ good
    rw [card_insert_of_notMem out] at q
    omega
  refine ⟨P,?_,a⟩
  rw [← card_univ]
  calc
    _ ≤ ∑ p ∈ P, (ball G p m).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ P, (D+2)^m := sum_le_sum fun p _ => ball_bound cap p m
    _ = _ := by simp

lemma cap_log (D : ℕ) : 0 < log ((D:ℝ)+2) :=
  log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) D])

theorem distance_packing (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (cap : ∀ x, (G x).card ≤ D) (pos : 0 < F) (cmp : Compared G F) :
    ∃ P : Finset V, exp (3 * log (Fintype.card V)/4) ≤ (P.card:ℝ) ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        2*(log (Fintype.card V)/(8*F*log ((D:ℝ)+2))) ≤ resistance G u v := by
  let L := log (Fintype.card V)
  have np : (0:ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have s := cap_log D
  have q : (0:ℝ) < D + 2 := by positivity
  let m := ⌊L/(4*log ((D:ℝ)+2))⌋₊
  have e : F * (2 * (L/(8*F*log ((D:ℝ)+2)))) = L/(4*log ((D:ℝ)+2)) := by field_simp; ring
  obtain ⟨P,z,h⟩ := pack_ball (m := m) sc n cap pos cmp
    (e.trans_lt (Nat.lt_floor_add_one _))
  refine ⟨P,?_,h⟩
  have t : (Fintype.card V:ℝ) ≤ (P.card:ℝ)*(D+2:ℝ)^m := by exact_mod_cast z
  have pp : 0 < (P.card:ℝ) := pos_of_mul_pos_left (np.trans_le t) (by positivity)
  have w := log_le_log np t
  rw [log_mul pp.ne' (pow_pos q m).ne',log_pow] at w
  have l : 0 ≤ L := log_natCast_nonneg _
  have b := (le_div_iff₀ (by positivity : 0 < 4*log ((D:ℝ)+2))).mp
    (Nat.floor_le (div_nonneg l (by positivity)))
  apply (le_log_iff_exp_le pp).mp
  change (m:ℝ) * (4*log ((D:ℝ)+2)) ≤ L at b
  unfold L at b
  linarith only [b,w]

end Cover.Law
end
