/-
Q1-06, 06a–e. Independent endpoint choices for the third frame
and each entry row, with both mandatory upper-box repairs.
-/
import Msverify.K3.Q1.Earlier.Skeleton
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

variable {s : Finset (Fin n)}

def wt (p : Parameters) (high : Bool) : ℝ := if high then d p else 1

theorem wt_pos (p : Parameters) (h : Bool) : 0 < wt p h := by
  cases h <;> simp [wt,d_pos]

def repairs (p : Parameters) (x : Letter) (high large : Bool) : Buy :=
  let m := wt p large
  let δ := wt p high
  if out x then ⟨1,0,max (δ-1) 0⟩
  else if x = z then ⟨0,0,0⟩
  else ⟨m,if A x then max (m-1) 0 else 0,max (m-δ) 0⟩

def window (p : Parameters) (w : Fin n → Letter) (s : Finset (Fin n))
    (h : Bool) (m : Fin n → Bool) :=
  plus (slots p w s fun i => repairs p (w i) h (m i))
    (frame w s 1 (wt p h) (1*D p+wt p h))

theorem window_rows (hs : Span w s) (h : Bool) (m : Fin n → Bool) :
    Rows p w (window p w s h m) := by
  refine .add (.localWeights ?_) (.window hs zero_le_one (wt_pos p h).le)
  intro i _
  simp only [repairs,Buy.ok]
  split_ifs <;> simp [(wt_pos p (m i)).le]

theorem repairs_cols (p : Parameters) (x : Letter) (h m : Bool) :
    let c := (repairs p x h m).cell p x
    0 ≤ c.u + sign x ∧ 0 ≤ c.v + sign x * wt p h := by
  have hd := d_pos p
  have h1 : 1 ≤ d p := by unfold d; linarith [p.beta_pos]
  have hb := sub_nonneg.mpr h1
  have hn := sub_nonpos.mpr h1
  cases x <;> cases h <;> cases m <;>
    simp [repairs,wt,Buy.cell,localRow,sign,out,A,B,max_eq_left hb,max_eq_right hn,
      hd.le] <;>
    try constructor
  all_goals first | linarith | (field_simp; linarith)

theorem window_cols (s : Finset (Fin n)) (h : Bool) (m : Fin n → Bool) :
    (window p w s h m).cols := by
  intro i
  by_cases hi : i ∈ s
  · simpa [window,plus,frame,slots,hi] using repairs_cols p (w i) h (m i)
  simp [window,plus,frame,slots,hi]

def price (p : Parameters) (x : Letter) (h m : Bool) : ℝ :=
  let r := wt p m
  let δ := wt p h
  if A x then -r*((t x : ℝ)+p.alpha) + max (r-1) 0 * D p + max (r-δ) 0
  else if B x then -r*(t x : ℝ) + max (r-δ) 0
  else if out x then 1 + (km x : ℝ)*d p + max (δ-1) 0
  else 0

theorem local_price (p : Parameters) (x : Letter) (h m : Bool) :
    rhsSlot p x (repairs p x h m) = price p x h m := by
  cases x <;> simp [price,rhsSlot,repairs,Buy.cell,localRow,out,A,B] <;> ring

theorem window_rhs (h : Bool) (m : Fin n → Bool) :
    (window p w s h m).rhs = D p + wt p h + ∑ i ∈ s, price p (w i) h (m i) := by
  simp [window,local_price,add_comm]

theorem window_iff (h : Bool) (m : Fin n → Bool) :
    (window p w s h m).pass ↔ D p + wt p h + ∑ i ∈ s, price p (w i) h (m i) < 0 := by
  rw [Table.pass,and_iff_right (window_cols s h m),window_rhs]

theorem ferry_gain {x : Letter} (hb : B x = true) :
    price p x false false - price p x false true = p.beta*((t x : ℝ)-1) := by
  cases x <;> simp [B] at hb
  all_goals
    simp [price,wt,A,B,d,max_eq_left p.beta_nonneg]
    ring

def G (p : Parameters) := 2*p.beta-p.alpha+p.beta^2

theorem high_price (p : Parameters) (x : Letter) :
    price p x true true = -d p*((ta x : ℝ)+(tf x : ℝ)-(ex x : ℝ)-(km x : ℝ))
      + G p*(na x : ℝ) := by
  cases x <;> norm_num [price,wt,ta,tf,na,ex,km,A,B,t,out,bit,G,d,D,
    max_eq_left p.beta_nonneg] <;> ring

def allHigh (p : Parameters) (w : Fin n → Letter) (s : Finset (Fin n)) :=
  window p w s true (fun _ => true)

/-- T2′, T4′ and the all-high T5 use this common formula. -/
theorem high_rhs :
    (allHigh p w s).rhs = D p+d p-d p*bal w s+G p*cnt w s na := by
  simp only [allHigh,window_rhs,wt,if_true,high_price,sum_add_distrib,← mul_sum,
    bal,cnt,sum_sub_distrib]
  ring

theorem high_iff :
    (allHigh p w s).pass ↔ G p*cnt w s na < d p*bal w s-D p-d p := by
  unfold Table.pass
  have hc : (allHigh p w s).cols := window_cols _ _ _
  rw [and_iff_right hc,high_rhs]
  constructor <;> intro <;> linarith

theorem D_lt_three (p : Parameters) : D p / d p < 3 := by
  rw [div_lt_iff₀ (d_pos p)]
  unfold D d
  linarith [p.alpha_lt_one,p.beta_pos]

theorem high_sufficient (hv : 4 ≤ bal w s)
    (hg : G p * cnt w s na < 1+2*p.beta-p.alpha) : (allHigh p w s).pass := by
  apply high_iff.mpr
  have h := mul_le_mul_of_nonneg_left hv (d_pos p).le
  unfold d D at *
  linarith

theorem cheap_anchors (hv : 4 ≤ bal w s) (h : 2*p.beta+p.beta^2 ≤ p.alpha) :
    (allHigh p w s).pass := by
  apply high_sufficient hv
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (show G p ≤ 0 by unfold G; linarith) (cnt_nonneg w s na)
  linarith [p.beta_pos,p.alpha_lt_one]

theorem few_anchors (hv : 4 ≤ bal w s) (hg : 0 < G p)
    (h : cnt w s na < (1+2*p.beta-p.alpha)/G p) : (allHigh p w s).pass :=
  high_sufficient hv (by rw [mul_comm]; exact (lt_div_iff₀ hg).mp h)

theorem no_anchors_iff (hn : cnt w s na = 0) :
    (allHigh p w s).pass ↔ D p / d p + 1 < bal w s := by
  rw [high_iff,hn,mul_zero,← lt_sub_iff_add_lt,div_lt_iff₀ (d_pos p)]
  constructor <;> intro <;> linarith

theorem no_anchors (hn : cnt w s na = 0) (hv : 4 ≤ bal w s) :
    (allHigh p w s).pass :=
  (no_anchors_iff hn).mpr (by linarith [D_lt_three p])

/-- For a full violating word end at the last positive entry.
Omitted exits only improve the resulting balance. -/
theorem no_anchors_word (p : Parameters) (hn : cnt w univ na = 0)
    (hv : 4 ≤ bal w univ) :
    ∃ b, 0 < t (w b) ∧ Rows p w (allHigh p w (Iic b)) ∧ (allHigh p w (Iic b)).pass := by
  have ht : 0 < cnt w univ t := by
    rw [target_eq]
    unfold bal at hv
    linarith [cnt_nonneg w univ ex,cnt_nonneg w univ km]
  obtain ⟨b,_,hb,hl⟩ := last_of_positive w univ ht
  have eq : cnt w (Iic b) t = cnt w univ t := by
    apply sum_subset (subset_univ _)
    intro i hi hni
    have hz : t (w i) = 0 := Nat.eq_zero_of_not_pos fun hp => hni (mem_Iic.mpr (hl i hi hp))
    simp [hz]
  rw [target_eq,target_eq] at eq
  refine ⟨b,hb,window_rows (leftSpan (entry_of_target hb)) _ _,no_anchors ?_ ?_⟩
  · exact le_antisymm ((cnt_mono (subset_univ _) w na).trans hn.le) (cnt_nonneg _ _ _)
  unfold bal at *
  linarith [cnt_mono (subset_univ (Iic b)) w ex,cnt_mono (subset_univ (Iic b)) w km]

theorem single_anchor (hn : cnt w s na = 1) (he : ∀ i ∈ s, out (w i) = false) :
    (allHigh p w s).rhs = d p*(3+p.beta-cnt w s t) ∧
    ((allHigh p w s).pass ↔ 4 ≤ cnt w s t) := by
  have hx : cnt w s ex = 0 := sum_eq_zero fun i hi => by simp [ex,bit,he i hi]
  have hm : cnt w s km = 0 := by
    apply sum_eq_zero
    intro i hi
    have h := he i hi
    cases hw : w i <;> simp [hw,out,km,bit] at h ⊢
  have hr : (allHigh p w s).rhs = d p*(3+p.beta-cnt w s t) := by
    rw [high_rhs,hn,bal,hx,hm,target_eq]
    unfold D d G
    ring
  have hc : (allHigh p w s).cols := window_cols _ _ _
  refine ⟨hr,?_⟩
  rw [Table.pass,and_iff_right hc,hr,← mul_zero (d p),mul_lt_mul_iff_right₀ (d_pos p)]
  constructor
  · intro h
    rcases target_integral w s with ht | ht
    · linarith [p.beta_pos]
    exact ht
  intro h
  linarith [p.beta_lt_one]

def t3 (p : Parameters) (w : Fin n → Letter) :=
  plus (slots p w univ fun _ => plain) (frame w univ (1/d p) 1 ((1/d p)*D p+1))

theorem pure_B (p : Parameters) (hb : ∀ i, B (w i) = true) (hv : 4 ≤ cnt w univ t) :
    Rows p w (t3 p w) ∧ (t3 p w).pass ∧ (t3 p w).rhs = 1+D p/d p-cnt w univ t ∧
      ∀ i, ((t3 p w).atSlot i).u = 0 ∧ ((t3 p w).atSlot i).v = 0 := by
  have hr : (t3 p w).rhs = 1+D p/d p-cnt w univ t := by
    have hx (i) : rhsSlot p (w i) plain = -(t (w i) : ℝ) := by
      have h := hb i
      cases hi : w i <;> simp [hi,B,rhsSlot,Buy.cell,plain,localRow,A] at h ⊢
    rw [t3,plus_rhs,slots_rhs,frame_rhs]
    simp only [hx,sum_neg_distrib,cnt]
    ring
  have hc (i) : ((t3 p w).atSlot i).u = 0 ∧ ((t3 p w).atSlot i).v = 0 := by
    have h := hb i
    cases hi : w i <;> simp [hi,B,t3,slots,plus,frame,Buy.cell,plain,localRow,A,sign,out,neg_div] at h ⊢
  refine ⟨.add (.localWeights ?_) (.conservation _ _),⟨?_,?_⟩,hr,hc⟩
  · intro _ _; norm_num [Buy.ok,plain]
  · intro i; rw [(hc i).1,(hc i).2]; simp
  rw [hr]
  linarith [D_lt_three p]

end
end Msverify.K3.Q1.Earlier
