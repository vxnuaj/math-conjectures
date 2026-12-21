module
public import PlanarCover.ResistanceTail
public import PlanarCover.MinorCover

/-! Transfers to the rounding conventions of packet 06–07, statement 3.
The main proof uses a packing of size at least the real power. The
original input to the auxiliary lemma uses its floor. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset Real Voltage
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}

private lemma floor_bin {L p : ℝ} (large : 96 ≤ L) (size : exp (3*L/4) ≤ 2*p) :
    L/4 ≤ log p - log (2*(exp (L/4)*L+1)) - 1 := by
  have lp : 0 < L := by linarith
  have pp : 0 < p := by linarith only [size,exp_pos (3*L/4)]
  have logp := log_le_log (exp_pos _) size
  rw [log_exp,log_mul (by norm_num) pp.ne'] at logp
  have b : 1 ≤ exp (L/4)*L :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by linarith)) (by linarith)
  have u := log_le_log (show 0 < 2*(exp (L/4)*L+1) by positivity)
    (show 2*(exp (L/4)*L+1) ≤ 4*(exp (L/4)*L) by linarith only [b])
  have log4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,log_pow]; norm_num
  have log8 : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num,log_pow]; norm_num
  rw [log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),
    log_mul (exp_pos _).ne' lp.ne', log_exp,log4] at u
  have l := log_le_sub_one_of_pos (show 0 < L/8 by positivity)
  rw [log_div lp.ne' (by norm_num),log8] at l
  linarith only [large,logp,l,u,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem floor_packing (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (large : 96 ≤ log (Fintype.card V)) {P : Finset V}
    (size : ⌊(Fintype.card V:ℝ)^(3/4:ℝ)⌋₊ ≤ P.card) {R : ℝ}
    (sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → R ≤ resistance G u v) (x : V) :
    (Fintype.card V:ℝ)*R*log (Fintype.card V)/16 ≤ expected G x := by
  let N : ℝ := Fintype.card V
  let L := log N
  change 96 ≤ L at large
  change N*R*L/16 ≤ _
  have y : 2 ≤ N := by unfold N; exact_mod_cast (show 2 ≤ Fintype.card V from n)
  have z : 0 < N := by linarith
  have a : 0 < L := by linarith
  rcases le_or_gt R 0 with h|h
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos z.le h) a.le)
      (by norm_num)).trans ((H_nn sc x x).trans (H_le sc n x x))
  rw [rpow_def_of_pos z,show log N*(3/4) = 3*L/4 by unfold L; ring] at size
  have po : 1 ≤ P.card := (Nat.le_floor (by
    rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by linarith))).trans size
  have p : exp (3*L/4) ≤ 2*(P.card:ℝ) := by
    have i : (1:ℝ) ≤ P.card := by exact_mod_cast po
    have j : (⌊exp (3*L/4)⌋₊:ℝ) ≤ P.card := by exact_mod_cast size
    linarith only [i,j,Nat.lt_floor_add_one (exp (3*L/4))]
  rcases le_total (N*R*L/16) (expected G x) with e|e
  · exact e
  let B := exp (L/4)*L
  have lo : expected G x ≤ (P.card:ℝ)*(R/4)*B := by
    have j := mul_le_mul_of_nonneg_right p (show 0 ≤ exp (L/4) by positivity)
    rw [← exp_add,show 3*L/4+L/4=L by ring,exp_log z] at j
    unfold B
    linarith only [e,mul_le_mul_of_nonneg_right j
      (show 0 ≤ R*L by positivity),show 0 < N*R*L by positivity]
  have g := separation sc n x (card_pos.mp po) (r := R/2) (t := R/4)
    (by positivity) (by linarith) (by unfold B; positivity)
    (fun u i v j ne => by linarith only [sep u i v j ne]) lo
  have v : N ≤ vol G := by
    have m := vol_min sc x
    change 2*(N-1) ≤ vol G at m
    linarith
  refine le_trans ?_ g
  have j := mul_le_mul (mul_le_mul_of_nonneg_right v (show 0 ≤ R/4 by positivity))
    (floor_bin large p) (by positivity) (mul_nonneg (vol_pos sc n).le (by positivity))
  rw [show R/2-R/4=R/4 by ring]
  exact le_trans (le_of_eq (by ring)) j

/-- D can be any upper bound on the resistance diameter.
The volume of the graph is twice the edge count. -/
theorem diameter_time (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {D : ℝ} (d : ∀ u v, resistance G u v ≤ D) (x : V) :
    Summable (tailProb G x) ∧
    expected G x ≤ 12 * vol G * D * log (Fintype.card V) / log 2 := by
  let N : ℝ := Fintype.card V
  have z : 2 ≤ N := by unfold N; exact_mod_cast (show 2 ≤ Fintype.card V from n)
  have np : 0 < N := by linarith
  let B := vol G * D
  have hits (v u : V) : H G v u ≤ B := by
    refine le_trans (le_add_of_nonneg_right (H_nn sc u v)) ?_
    rw [commute_all sc n u v]
    exact mul_le_mul_of_nonneg_left (d u v) (vol_pos sc n).le
  have h : 1 ≤ B := hit_bound_one sc n (hits x)
  let a := ⌈B⌉₊
  let l := log N / log 2
  have q : 0 < log 2 := log_pos (by norm_num)
  have p : 1 ≤ l := (one_le_div q).mpr (log_le_log (by norm_num) z)
  let m := ⌈l⌉₊
  have size : Fintype.card V ≤ 2^m := by
    have s : log N ≤ m * log 2 := (div_le_iff₀ q).mp (Nat.le_ceil l)
    have j := exp_le_exp.mpr s
    rw [exp_log np,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)] at j
    unfold N at j
    exact_mod_cast j
  obtain ⟨u,v⟩ := mean_cover_bound sc n (m := a) (Nat.ceil_pos.mpr (by linarith : 0 < B))
    (fun y w => (hits y w).trans (Nat.le_ceil B)) size x
  have w : (a:ℝ) ≤ 2*B := by
    unfold a; linarith only [h,Nat.ceil_lt_add_one (by linarith : 0 ≤ B)]
  have e : (m:ℝ)+1 ≤ 3*l := by
    unfold m; linarith only [p,Nat.ceil_lt_add_one (by linarith : 0 ≤ l)]
  refine ⟨u,v.trans ?_⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_left w (by norm_num)) e (by positivity)
    (by linarith only [h])).trans_eq ?_
  unfold B l N
  ring

end Cover.Law
end
