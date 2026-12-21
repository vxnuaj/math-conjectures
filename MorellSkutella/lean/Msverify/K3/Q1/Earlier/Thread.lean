/-
Q1-04. The original full-word thread spends one beta per ferry
and repairs only the exits strictly between first and last ferry.
-/
import Msverify.K3.Q1.Earlier.Skeleton
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

variable {l e f g : Fin n}

structure Ends (w : Fin n → Letter) (l e f g : Fin n) : Prop where
  last : LastEntry w l
  exit : out (w e) = true
  first : ∀ i, out (w i) = true → e ≤ i
  left : B (w f) = true
  right : B (w g) = true
  bound : ∀ i, B (w i) = true → f ≤ i ∧ i ≤ g

def C1 (w : Fin n → Letter) (e : Fin n) :=
  ∀ i, B (w i) = true → e < i
def C2 (w : Fin n → Letter) (e g : Fin n) :=
  ∀ i, A (w i) = true → i < e → i ≤ g
def C3 (w : Fin n → Letter) (e f : Fin n) :=
  ∀ i, out (w i) = true → e < i → ¬ i < f

theorem B_entry {x : Letter} (h : B x = true) : out x = false := by
  cases x <;> simp [B,out] at h ⊢

theorem Ends.pivot (h : Ends w l e f g) : f ≤ g ∧ g ≤ l :=
  ⟨(h.bound g h.right).1,h.last.2 g (B_entry h.right)⟩

theorem Ends.c2 (h : Ends w l e f g) (hc : C1 w e) : C2 w e g :=
  fun _ _ hi => (hi.trans (hc g h.right)).le

def threadBuy (p : Parameters) (x : Letter) (inside : Bool) : Buy :=
  ⟨if B x then p.beta else 0,0,if inside && out x then p.beta else 0⟩

def t1 (p : Parameters) (w : Fin n → Letter) (l e f g : Fin n) :=
  plus (t0 p w l) (plus (slots p w univ fun i => threadBuy p (w i) (decide (i ∈ Ioo f g)))
    (plus (frame w (Iic g) 0 p.beta (0*D p+p.beta))
      (frame w (Iic e) (-0) (-p.beta) 0)))

def star (p : Parameters) (w : Fin n → Letter) (f g : Fin n) :=
  p.beta*(cnt w univ km + cnt w (Ioo f g) ex + 2 - cnt w univ tf) <
    1 + p.alpha*(cnt w univ na - 1) + (bal w univ - 4)

theorem t1_rows (h : Ends w l e f g) : Rows p w (t1 p w l e f g) := by
  apply Rows.add (t0_rows h.last)
  refine .add (.localWeights ?_) (.add (.window (leftSpan (B_entry h.right)) le_rfl p.beta_nonneg)
    (.restart (.inr ⟨e,h.exit,rfl⟩) le_rfl p.beta_nonneg))
  intro i _
  simp only [threadBuy,Buy.ok]
  split_ifs <;> simp [p.beta_nonneg]

theorem thread_price (p : Parameters) (x : Letter) (inside : Bool) :
    rhsSlot p x (threadBuy p x inside) =
      p.beta*((if inside then (ex x : ℝ) else 0) - (tf x : ℝ)) := by
  cases inside <;> cases x <;>
    norm_num [rhsSlot,threadBuy,Buy.cell,localRow,ex,tf,A,B,t,bit,out]

theorem t1_rhs :
    (t1 p w l e f g).rhs = R0 p w univ +
      p.beta*(1+cnt w (Ioo f g) ex-cnt w univ tf) := by
  simp only [t1,plus_rhs,slots_rhs,frame_rhs,t0_rhs,thread_price,← mul_sum,sum_sub_distrib,cnt,
    decide_eq_true_eq, ← sum_filter, filter_mem_eq_inter,univ_inter]
  ring

theorem t1_price : (t1 p w l e f g).rhs < 0 ↔ star p w f g := by
  rw [t1_rhs]
  unfold R0 star
  constructor <;> intro <;> linarith

theorem t1_pair (i : Fin n) :
    (t1 p w l e f g |>.atSlot i).u = ((t0 p w l).atSlot i).u -
      (if B (w i) then p.beta / d p else 0) := by
  simp only [t1,plus,slots,frame,mem_univ,if_true,threadBuy,Buy.cell,neg_zero,mul_zero,ite_self]
  cases w i <;> simp [localRow,A,B] <;> ring

theorem t1_third (i : Fin n) :
    (t1 p w l e f g |>.atSlot i).v = ((t0 p w l).atSlot i).v -
      (if B (w i) then p.beta else 0) +
      (if (f < i ∧ i < g) ∧ out (w i) = true then p.beta else 0) +
      (if i ≤ g then sign (w i)*p.beta else 0) -
      (if i ≤ e then sign (w i)*p.beta else 0) := by
  simp [t1,plus,slots,frame,threadBuy,Buy.cell]
  cases w i <;> simp [localRow,A,B,out] <;> split_ifs <;> ring

theorem t0_entry {i : Fin n} (h : LastEntry w l) (hi : out (w i) = false) :
    ((t0 p w l).atSlot i).u =
      (if w i = z then 1 else 0) + (if B (w i) then p.beta/d p else 0) ∧
    ((t0 p w l).atSlot i).v = if w i = z then 1 else 0 := by
  simpa [t0,base,plus,slots,frame,h.2 i hi] using plain_cols p (w i)

theorem t0_exit {i : Fin n} (hi : out (w i) = true) (hi' : i ≤ l) :
    ((t0 p w l).atSlot i).v = 0 := by
  cases hx : w i <;> simp [hx,out] at hi
  all_goals simp [t0,base,plus,slots,frame,hx,hi',plain,Buy.cell,localRow,A,B,sign,out]

theorem t1_needs_first (h : Ends w l e f g) (hc : (t1 p w l e f g).cols) :
    C1 w e := by
  intro i hb
  by_contra! hi
  have ho := B_entry hb
  have hz : w i ≠ z := fun h' => by simp [h',B] at hb
  have ht := (hc i).2
  rw [t1_third,(t0_entry h.last ho).2] at ht
  simp [hz,hb,ho,(h.bound i hb).2,hi,sign] at ht
  linarith [p.beta_pos]

theorem t1_hole (h : Ends w l e f g) {i : Fin n} (hx : out (w i) = true)
    (hl : e < i) (hr : i < f) : ((t1 p w l e f g).atSlot i).v = -p.beta := by
  have hb : B (w i) = false := by cases hi : w i <;> simp [hi,out,B] at hx ⊢
  have hg := hr.le.trans h.pivot.1
  rw [t1_third,t0_exit hx (hg.trans h.pivot.2)]
  simp [hb,not_lt.mpr hr.le,hg,not_le.mpr hl,sign,hx]

theorem t1_needs_gap (h : Ends w l e f g) (hc : (t1 p w l e f g).cols) :
    C3 w e f := by
  intro i hx hl hr
  have hh := (hc i).2
  rw [t1_hole h hx hl hr] at hh
  linarith [p.beta_pos]

theorem t1_cols (h : Ends w l e f g) (h1 : C1 w e) (h3 : C3 w e f) :
    (t1 p w l e f g).cols := by
  intro i
  obtain ⟨hu,hv⟩ := t0_cols (p := p) h.last i
  have heg := h1 g h.right
  have hp := p.beta_pos
  constructor
  · rw [t1_pair]
    by_cases hb : B (w i) = true
    · rw [(t0_entry h.last (B_entry hb)).1]
      split_ifs <;> linarith
    simp [hb,hu]
  rw [t1_third]
  cases ho : out (w i)
  · have hie : i ≠ e := fun he => by rw [he,h.exit] at ho; contradiction
    by_cases hb : B (w i) = true
    · simp [hb,ho,sign,(h.bound i hb).2,not_le.mpr (h1 i hb),hv]
    simp [hb,ho,sign]
    split_ifs <;> first | linarith | omega
  · have hb : B (w i) = false := by cases hi : w i <;> simp [hi,out,B] at ho ⊢
    have hif : i ≠ f := fun he => by rw [he,B_entry h.left] at ho; contradiction
    have hig : i ≠ g := fun he => by rw [he,B_entry h.right] at ho; contradiction
    have hn := h3 i ho
    simp [hb,ho,sign]
    split_ifs <;> first | linarith | omega

/-- Active thread, at least one ferry. The derivation does not
need a violation or a mid exit once these weights are specified. -/
theorem t1_iff (h : Ends w l e f g) :
    (t1 p w l e f g).pass ↔ C1 w e ∧ C2 w e g ∧ C3 w e f ∧ star p w f g := by
  rw [Table.pass,t1_price]
  constructor
  · rintro ⟨hc,hr⟩
    have h1 := t1_needs_first h hc
    exact ⟨h1,h.c2 h1,t1_needs_gap h hc,hr⟩
  rintro ⟨h1,_,h3,hr⟩
  exact ⟨t1_cols h h1 h3,hr⟩

theorem Ends.exit_count (h : Ends w l e f g) (h1 : C1 w e) :
    cnt w (Ioo f g) ex + 1 ≤ cnt w univ ex := by
  have he : e ∉ Ioo f g := fun hi =>
    (not_lt_of_ge (h1 f h.left).le) (mem_Ioo.mp hi).1
  have hm := cnt_mono (subset_univ (insert e (Ioo f g))) w ex
  rw [cnt,sum_insert he] at hm
  simpa [ex,bit,h.exit,add_comm,cnt] using hm

theorem t1_small (h : Ends w l e f g) (h1 : C1 w e) (h3 : C3 w e f)
    (hv : 4 ≤ bal w univ) (hn : cnt w univ na ≤ 1) : (t1 p w l e f g).pass := by
  refine (t1_iff h).mpr ⟨h1,h.c2 h1,h3,?_⟩
  have hs : cnt w univ km + cnt w (Ioo f g) ex + 2 - cnt w univ tf ≤ 0 := by
    unfold bal at hv
    linarith [h.exit_count h1,ta_le w univ]
  unfold star
  have hz := mul_nonpos_of_nonneg_of_nonpos p.beta_nonneg hs
  linarith [p.alpha_lt_one,mul_nonneg p.alpha_nonneg (cnt_nonneg w univ na)]

theorem t1_extremal (h : Ends w l e f g) (h1 : C1 w e) (h3 : C3 w e f)
    (hv : bal w univ = 4) (hn : cnt w univ na = 2)
    (hk : cnt w univ km + cnt w (Ioo f g) ex + 2 - cnt w univ tf = 2) :
    (t1 p w l e f g).pass := by
  refine (t1_iff h).mpr ⟨h1,h.c2 h1,h3,?_⟩
  rw [star,hk,hn,hv]
  linarith [p.beta_lt_one,p.beta_le_alpha]

end
end Msverify.K3.Q1.Earlier
