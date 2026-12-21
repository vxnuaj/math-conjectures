/-
Q1-10/11. Incremental blocks on the full T0 skeleton.
-/
import Msverify.K3.Q1.Earlier.Skeleton
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

variable {l : Fin n} {s : Finset (Fin n)}

def active (x : Letter) := B x || x == a3

def upgrade (p : Parameters) (x : Letter) : Buy :=
  ⟨if active x then p.beta else 0, if x = a3 then p.beta else 0, if out x then p.beta else 0⟩

def inc (p : Parameters) (w : Fin n → Letter) (s : Finset (Fin n)) :=
  plus (slots p w s fun i => upgrade p (w i))
    (frame w s 0 p.beta (0*D p+p.beta))

def master (p : Parameters) (w : Fin n → Letter) (l : Fin n) (s : Finset (Fin n)) :=
  plus (t0 p w l) (inc p w s)

def Covers (w : Fin n → Letter) (s : Finset (Fin n)) :=
  ∀ i, B (w i) = true → i ∈ s

theorem inc_rows (hs : Span w s) : Rows p w (inc p w s) := by
  refine .add (.localWeights ?_) (.window hs le_rfl p.beta_nonneg)
  intro i _
  simp only [upgrade,Buy.ok]
  split_ifs <;> simp [p.beta_nonneg]

theorem master_rows (hl : LastEntry w l) (hs : Span w s) : Rows p w (master p w l s) :=
  .add (t0_rows hl) (inc_rows hs)

def charge (p : Parameters) (x : Letter) :=
  p.beta*((ex x : ℝ)-(tf x : ℝ)) - p.beta*(1-p.beta)*(n3 x : ℝ)

theorem inc_price (p : Parameters) (x : Letter) :
    rhsSlot p x (upgrade p x) = charge p x := by
  cases x <;> simp [upgrade,active,charge,ex,tf,n3,t,bit,rhsSlot,Buy.cell,D,localRow,A,B,out]
  ring

theorem inc_sum :
    (inc p w s).rhs = p.beta + ∑ i ∈ s, charge p (w i) := by
  simp [inc,inc_price,add_comm]

theorem inc_rhs :
    (inc p w s).rhs = p.beta*(1+cnt w s ex-cnt w s tf) -
      p.beta*(1-p.beta)*cnt w s n3 := by
  simp only [inc_sum,charge,cnt,sum_sub_distrib,← mul_sum]
  ring

theorem inc_outside {i : Fin n} (hi : i ∉ s) :
    ((inc p w s).atSlot i).u = 0 ∧ ((inc p w s).atSlot i).v = 0 := by
  simp [inc,plus,slots,frame,hi]

theorem inc_inside {i : Fin n} (hi : i ∈ s) :
    ((inc p w s).atSlot i).u = -(if B (w i) then p.beta / d p else 0) ∧
    ((inc p w s).atSlot i).v =
      (if out (w i) || active (w i) then 0 else p.beta) := by
  cases hx : w i <;> simp [inc,plus,slots,frame,upgrade,active,sign,hx,hi,
    Buy.cell,localRow,A,B,out] <;> ring

theorem inc_pair (hl : LastEntry w l) {i : Fin n} (hi : i ∈ s) :
    0 ≤ ((t0 p w l).atSlot i).u + ((inc p w s).atSlot i).u := by
  rw [(inc_inside hi).1]
  cases h : B (w i)
  · simpa using (t0_cols (p := p) hl i).1
  have he : out (w i) = false := by cases hx : w i <;> simp [hx,B,out] at h ⊢
  have hz : w i ≠ z := fun hj => by simp [hj,B] at h
  have hc : ((t0 p w l).atSlot i).u = p.beta / d p := by
    simpa [t0,base,slots,frame,plus,hl.2 i he,h,hz] using (plain_cols p (w i)).1
  simp [hc]

theorem master_cols (hl : LastEntry w l) : (master p w l s).cols := by
  intro i
  have ht := t0_cols (p := p) hl i
  simp only [master,plus]
  by_cases hi : i ∈ s
  · refine ⟨inc_pair hl hi,add_nonneg ht.2 ?_⟩
    rw [(inc_inside hi).2]
    split <;> simp [p.beta_nonneg]
  simpa [(inc_outside hi).1,(inc_outside hi).2] using ht

theorem Covers.mass (hs : Covers w s) : cnt w s tf = cnt w univ tf := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  have hb : B (w i) = false := Bool.eq_false_iff.mpr fun h => hi (hs i h)
  simp [tf,hb]

theorem master_rhs (hs : Covers w s) :
    (master p w l s).rhs = R0 p w univ + p.beta*(1+cnt w s ex-cnt w univ tf) -
      p.beta*(1-p.beta)*cnt w s n3 := by
  rw [master,plus_rhs,t0_rhs,inc_rhs,hs.mass]
  ring

theorem master_iff (hl : LastEntry w l) (hs : Covers w s) :
    (master p w l s).pass ↔
      p.beta*(cnt w univ km + cnt w s ex + 2) <
        1 + (bal w univ - 4) + p.alpha*(cnt w univ na-1) +
          p.beta*cnt w univ tf + p.beta*(1-p.beta)*cnt w s n3 := by
  rw [Table.pass,and_iff_right (master_cols hl),master_rhs hs,R0]
  constructor <;> intro <;> linarith

theorem master_extremal (hl : LastEntry w l) (hs : Covers w s)
    (hv : bal w univ = 4) (hn : cnt w univ na = 2)
    (hk : cnt w univ km + cnt w s ex + 2 - cnt w univ tf = 2) :
    (master p w l s).pass := by
  rw [master_iff hl hs,hv,hn]
  have ht := mul_nonneg (mul_nonneg p.beta_nonneg p.one_sub_beta_pos.le) (cnt_nonneg w s n3)
  linarith [congrArg (fun a => p.beta*a) hk,p.beta_lt_one,p.beta_le_alpha]

theorem master_failure (hl : LastEntry w l) (hs : Covers w s)
    (hf : ¬ (master p w l s).pass) :
    1+2*p.beta-p.alpha + p.alpha*cnt w univ na +
      (bal w univ-4)*(1+p.beta) + p.beta*(1-p.beta)*cnt w s n3 ≤
        p.beta*cnt w univ ta := by
  rw [master_iff hl hs,not_lt] at hf
  have hk := mul_le_mul_of_nonneg_left (cnt_mono (subset_univ s) w ex) p.beta_nonneg
  unfold bal at *
  linarith

/-- The weak boundary already follows from one failed all-ferry span. -/
theorem core_weak (hl : LastEntry w l) (hs : Covers w s)
    (hv : 4 ≤ bal w univ) (hf : ¬ (master p w l s).pass) :
    1+2*p.beta-p.alpha ≤ cnt w univ na*(3*p.beta-p.alpha) := by
  have h := master_failure hl hs hf
  have ht := mul_le_mul_of_nonneg_left (ta_le w univ) p.beta_nonneg
  have hn := mul_nonneg (mul_nonneg p.beta_nonneg p.one_sub_beta_pos.le) (cnt_nonneg w s n3)
  have hd := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1+p.beta by linarith [p.beta_pos])
  linarith

/-- For the full prefix through the last positive target, the
additional A3 credit makes equality impossible. -/
theorem core_strict (hl : LastEntry w l) (hv : 4 ≤ bal w univ)
    (hf : ∀ s, Span w s → Covers w s → (∃ i ∈ s, 0 < t (w i) ∧ ∀ j ∈ s, j ≤ i) →
      ¬ (master p w l s).pass) :
    1+2*p.beta-p.alpha < cnt w univ na*(3*p.beta-p.alpha) := by
  have ht : 0 < cnt w univ t := by
    rw [target_eq]
    unfold bal at hv
    linarith [cnt_nonneg w univ ex,cnt_nonneg w univ km]
  obtain ⟨b,_,hb,hm⟩ := last_of_positive _ _ ht
  have hs : Covers w (Iic b) := by
    intro i hi
    apply mem_Iic.mpr
    apply hm i (mem_univ i)
    cases h : w i <;> simp [h,B,t] at hi ⊢
  have hn : cnt w (Iic b) n3 = cnt w univ n3 := by
    apply sum_subset (subset_univ _)
    intro i hi hi'
    have hz : w i ≠ a3 := fun he => hi' (mem_Iic.mpr (hm i hi (by simp [he,t])))
    simp [n3,bit,hz]
  have h := master_failure hl hs
    (hf _ (leftSpan (entry_of_target hb)) hs ⟨b,mem_Iic.mpr le_rfl,hb,fun _ hj => mem_Iic.mp hj⟩)
  rw [hn] at h
  have hd := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1+p.beta by linarith [p.beta_pos])
  have hu := mul_le_mul_of_nonneg_left (ta_le w univ) p.beta_nonneg
  rcases (cnt_nonneg w univ n3).eq_or_lt with hz | hp
  · have h2 : cnt w univ ta ≤ 2*cnt w univ na + cnt w univ n3 := by
      unfold cnt
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      cases w i <;> norm_num [ta,t,na,bit,n3,A]
    rw [← hz, mul_zero] at h
    rw [← hz, add_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 p.beta_nonneg
    have ha : 0 < cnt w univ na := by
      by_contra! ha
      have hz' := le_antisymm ha (cnt_nonneg w univ na)
      rw [hz'] at h hu
      linarith [p.beta_pos,p.alpha_lt_one]
    linarith [mul_pos p.beta_pos ha]
  linarith [mul_pos (mul_pos p.beta_pos p.one_sub_beta_pos) hp]

end
end Msverify.K3.Q1.Earlier
