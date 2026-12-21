import SmallCaps.SharpTilt
import SmallCaps.WholeBlock

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

theorem vote_central (d : Vec n) (hs : 0 < s.card) :
    QI.Central (voteRow s d) (1/√(s.card:ℝ)) := by
  have hk : 0 < (s.card:ℝ) := by positivity
  refine ⟨by positivity,fun {t} ht => ?_⟩
  have h₄ : fourth (voteRow s d) = (s.card:ℝ) := by
    have h (i : Fin n) : voteRow s d i ^ 4 = if i ∈ s then (1:ℝ) else 0 := by
      rw [show (4:ℕ)=2*2 by rfl,pow_mul,vote_sq]
      split <;> norm_num
    simp [fourth,h]
  apply le_trans _ (QI.diss_min (voteRow s d) t)
  rw [vote_norm,h₄,one_div,div_inv_eq_mul,mul_pow,sq_sqrt hk.le]
  have hh := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hk.le (sq_nonneg t)),
    mul_nonneg hk.le (sq_nonneg t)]

theorem vote_exp_bound (d w : Vec n) (ho : Odd s.card) :
    E (fun x => exp (lin w x)*QI.bump (block s d x)) ≤ 1920*u s.card*exp (normSq w/2) := by
  have h := (vote_central d ho.pos).sharp_tilt w
  simp only [one_mul,vote_lin] at h
  have he : 1/√(s.card:ℝ) ≤ 2*u s.card := by
    rw [div_le_iff₀ (sqrt_pos_of_pos (Nat.cast_pos.mpr ho.pos))]
    linarith only [show 1/2 < √(s.card:ℝ)*u s.card from Switch.M_half ho]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [he]) (exp_pos _).le)

theorem vote_weight (hb : 1 ≤ b) : 1+b^2 ≤ 2*exp (3*(b-1)) := by
  have he : b ≤ exp (b-1) := by linarith only [add_one_le_exp (b-1)]
  have hh := pow_le_pow_left₀ (zero_le_one.trans hb) he 2
  rw [← exp_nat_mul] at hh
  have hx : exp ((2:ℕ)*(b-1)) ≤ exp (3*(b-1)) := by
    rw [exp_le_exp]; push_cast; linarith only [hb]
  linarith only [hh,hx,one_le_pow₀ hb (n:=2)]

theorem vote_tangent (ht : 4 ≤ t) (ha : 1 ≤ |a|) (hx : |x| ≤ 2) (y : ℝ) :
    exp t * ((1-t)*(|a| * |x|)+x*y) ≤
      4*(exp y*QI.bump a + exp (-y)*QI.bump a) := by
  have h := add_one_le_exp (|y|-t-3*(|a|-1))
  have h1 : (1-t)*|a|+|y| ≤ exp (|y|-t-3*(|a|-1)) := by
    linarith only [h,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha)]
  have h2 : (1-t)*(|a| * |x|)+x*y ≤ 2*exp (|y|-t-3*(|a|-1)) := by
    have hxy : x*y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
    linarith only [hxy,(mul_le_mul_of_nonneg_left h1 (abs_nonneg x)).trans
      (mul_le_mul_of_nonneg_right hx (exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans
  rw [← add_mul,QI.bump,← mul_assoc 4,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have h3 := vote_weight ha
  rw [sq_abs] at h3
  have he : exp |y| ≤ exp y + exp (-y) := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hy]; exact le_add_of_nonneg_left (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left h3 (by positivity :
    0 ≤ exp t * (2*exp (|y|-t-3*(|a|-1))))).trans
  rw [show exp t * (2*exp (|y|-t-3*(|a|-1))) * (2*exp (3*(|a|-1))) =
        4*exp |y| by
    rw [show ∀ a b c : ℝ, a*(2*b)*(2*c) = 4*(a*b*c) by intros; ring,
        ← exp_add,← exp_add,show t+(|y|-t-3*(|a|-1))+3*(|a|-1)=|y| by ring]]
  linarith only [he]


/-- A level-one estimate relative to the cost of misclassifying an odd vote.
The cube and vote may have very different dimensions. -/
theorem weighted_entropy (ho : Odd s.card) (d : Vec n) (hf : ∀ x, |f x| ≤ 2)
    (ha : E (fun x => |block s d x| * |f x|) = a) (hp : 0 < a)
    (hu : a ≤ 2*u s.card) :
    W f ≤ 2*a^2*log (16000*u s.card/a) := by
  let w : Vec n := fun i => coeff f i / a
  let T := normSq w
  have hn : T = W f / a^2 := by simp only [T,normSq,w,W,div_pow,sum_div]
  have ht : T*a = E (fun x => f x*lin w x) := by
    rw [hn,support_identity,W,normSq,div_mul_eq_mul_div,sum_mul,sum_div]
    apply sum_congr rfl
    intro i _
    unfold w
    field_simp
  have h : exp (T/2) ≤ 16000*u s.card/a := by
    rw [le_div_iff₀ hp]
    rcases le_total T 4 with hT|hT
    · have he : exp (T/2) ≤ 9 := by
        apply (exp_le_exp.mpr (show T/2 ≤ 1+1 by linarith only [hT])).trans
        rw [exp_add]
        have h1 : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
        linarith only [mul_self_le_mul_self (exp_pos _).le h1]
      linarith only [mul_le_mul_of_nonneg_right he hp.le, hu,hp]
    have he := E_le (fun x => vote_tangent hT (block_gap ho d x) (hf x) (lin w x))
    rw [E_mul,E_add,E_mul,ha,← ht,E_mul,E_add,
      show (1-T)*a+T*a=a by ring] at he
    have h₁ := vote_exp_bound d w ho
    have h₂ := vote_exp_bound d (-w) ho
    simp only [show ∀ x, lin (-w) x = -lin w x by simp [lin,neg_mul,sum_neg_distrib],
      show normSq (-w)=T by simp [T,normSq]] at h₂
    change _ ≤ 1920*u s.card*exp (T/2) at h₁
    apply le_of_mul_le_mul_right _ (exp_pos (T/2))
    rw [mul_right_comm (exp _),← exp_add,add_halves]
    linarith only [he,h₁,h₂,mul_pos (u_pos ho.pos) (exp_pos (T/2))]
  have hlog := log_le_log (exp_pos _) h
  rw [log_exp,hn] at hlog
  field_simp at hlog
  linarith only [hlog]

theorem vote_entropy (ho : Odd s.card) (hf : bounded f)
    (hp : 0 < voteCost f s d) (hu : voteCost f s d ≤ 2*u s.card) :
    2*u s.card*voteCost f s d -
      2*voteCost f s d^2*log (16000*u s.card/voteCost f s d) ≤ V s.card - W f := by
  rw [voteCost_identity ho hf d]
  apply sub_le_sub_left (weighted_entropy ho d _ rfl hp hu) _
  exact fun x => (abs_sub _ _).trans (by linarith only [hf x,sg_bound (block s d x)])

end SmallCaps

