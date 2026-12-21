import SmallCaps.BoundaryRoot

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

def pad {α : Type*} (f : Fin n → α) (b : α) : (m : ℕ) → Fin (n+m) → α
  | 0 => f
  | m+1 => Fin.cons b (pad f b m)

theorem pad_split {M : Type*} [AddCommMonoid M] (f : Fin (n+(m+1)) → M) :
    ∑ i, f i=f 0 + ∑ i : Fin (n+m), f i.succ := Fin.sum_univ_succ (n:=n+m) f

theorem pad_unit (β : Fin n → ℕ) (m : ℕ) :
    size (pad β 1 m)=size β+m ∧ H (pad β 1 m)=H β := by
  induction m with
  | zero => simp [pad]
  | succ m ih =>
    unfold size H excess at *
    simp [pad,pad_split,ih,show charge 1=0 by norm_num [charge]]
    omega

theorem pad_norm (w : Vec n) (b : ℝ) (m : ℕ) :
    normSq (pad w b m)=normSq w+m*b^2 := by
  induction m with
  | zero => simp [pad]
  | succ m ih =>
    unfold normSq at *
    rw [pad,pad_split]
    simp only [Fin.cons_zero,Fin.cons_succ,ih,Nat.cast_succ]
    ring

theorem pad_difference (w : Vec n) (b : ℝ) (m : ℕ) :
    normSq (fun i => pad w b m i-pad w 0 m i)=m*b^2 := by
  induction m with
  | zero => simp [pad,normSq]
  | succ m ih =>
    unfold normSq at *
    rw [pad,pad,pad_split]
    simp only [Fin.cons_zero,Fin.cons_succ,ih,Nat.cast_succ,sub_zero]
    ring

theorem pad_moment (w : Vec n) (m : ℕ) : moment (pad w 0 m)=moment w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih,moment,E_prepend]
    have he (y : Cube (n+m)) (b : Bool) :
        lin (pad w 0 (m+1)) (prepend b y)=lin (pad w 0 m) y := by
      simp [lin,pad,prepend,pad_split,X]
    simp_rw [he,← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    rfl

theorem pad_linear (β : Fin n → ℕ) (w : Vec n) (b : ℝ) (m : ℕ) :
    linearTerm (pad β 1 m) (pad w b m)=linearTerm β w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold linearTerm at *
    simp [pad,pad_split,ih]

def pairing (β : Fin n → ℕ) (w : Vec n) := ∑ i, (β i:ℝ)*w i

theorem pad_pair (β : Fin n → ℕ) (w : Vec n) (b : ℝ) (m : ℕ) :
    pairing (pad β 1 m) (pad w b m)=pairing β w+m*b := by
  induction m with
  | zero => simp [pad]
  | succ m ih =>
    unfold pairing at *
    simp [pad,pad_split,ih]
    ring

theorem moment_diff (w d : Vec n) :
    |moment w-moment d| ≤ √(normSq (fun i => w i-d i)) := by
  apply le_trans _ (moment_sq_bound _)
  rw [moment,moment,moment,← E_sub,abs_le]
  have he (x : Cube n) : lin (fun i => w i-d i) x=lin w x-lin d x := by
    simp [lin,sub_mul,sum_sub_distrib]
  constructor
  · rw [neg_le,← neg_one_mul,← E_mul]
    apply E_le
    intro x
    rw [he,neg_one_mul]
    exact (neg_le_abs _).trans (abs_abs_sub_abs_le_abs_sub _ _)
  apply E_le
  intro x
  rw [he]
  exact abs_sub_abs_le_abs_sub _ _

theorem moment_mul (a : ℝ) (w : Vec n) : moment (fun i => a*w i)=|a| *moment w := by
  simp only [moment,lin,mul_assoc,← mul_sum,abs_mul,E_mul]

theorem parity_size (hp : QI.parity o (size β)) : phaseParity o (lift β) := by
  by_contra hn
  have hh : phaseParity (!o) (lift β) := by
    cases o <;> simp_all only [phaseParity,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      if_true,if_false,Int.not_even_iff_odd,Int.not_odd_iff_even]
  have he := size_parity hh
  cases o
  · exact Nat.not_even_iff_odd.mpr he hp
  exact Nat.not_even_iff_odd.mpr hp he

end SmallCaps.Grid

