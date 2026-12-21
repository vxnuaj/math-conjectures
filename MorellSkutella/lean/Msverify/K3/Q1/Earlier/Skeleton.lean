/-
Q1-03 and the T0 part of Q1-06e. The full-word template counts
all exits, including those beyond its last-entry pivot.
-/
import Msverify.K3.Q1.Earlier.Rows
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}


def LastEntry (w : Fin n → Letter) (l : Fin n) :=
  out (w l) = false ∧ ∀ i, out (w i) = false → i ≤ l

theorem leftSpan {b : Fin n} (hb : out (w b) = false) : Span w (Iic b) :=
  ⟨b,∅,hb,.inl rfl,empty_subset _,by simp⟩

theorem last_of_positive (w : Fin n → Letter) (s : Finset (Fin n)) (h : 0 < cnt w s t) :
    ∃ b ∈ s, 0 < t (w b) ∧ ∀ i ∈ s, 0 < t (w i) → i ≤ b := by
  let r := s.filter (fun i => 0 < t (w i))
  have hn : r.Nonempty := by
    by_contra hn
    apply h.not_ge
    apply sum_nonpos
    intro i hi
    have ht : t (w i) = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hn ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩
    simp [ht]
  have hb := mem_filter.mp (max'_mem r hn)
  exact ⟨_,hb.1,hb.2,fun i hi ht => le_max' _ _ (mem_filter.mpr ⟨hi,ht⟩)⟩

theorem entry_of_target {x : Letter} (h : 0 < t x) : out x = false := by
  cases x <;> simp [t,out] at h ⊢

theorem exists_last (h : 4 ≤ bal w univ) : ∃ l, LastEntry w l := by
  have ht : 0 < cnt w univ t := by
    rw [target_eq]
    unfold bal at h
    linarith [cnt_nonneg w univ ex,cnt_nonneg w univ km]
  obtain ⟨b,_,hb,_⟩ := last_of_positive w _ ht
  let r := univ.filter fun i => out (w i) = false
  have hn : r.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,entry_of_target hb⟩⟩
  exact ⟨_,(mem_filter.mp (max'_mem r hn)).2,
    fun i hi => le_max' r i (mem_filter.mpr ⟨mem_univ i,hi⟩)⟩

def plain : Buy := ⟨1,0,0⟩

def base (p : Parameters) (w : Fin n → Letter) (s r : Finset (Fin n)) :=
  plus (slots p w s (fun _ => plain)) (frame w r 1 1 (1*D p+1))

def t0 (p : Parameters) (w : Fin n → Letter) (l : Fin n) := base p w univ (Iic l)

def R0 (p : Parameters) (w : Fin n → Letter) (s : Finset (Fin n)) :=
  p.beta*(cnt w s km+1) - (1+p.alpha*(cnt w s na-1)+(bal w s-4))

theorem base_rows {s r} (hs : Span w r) : Rows p w (base p w s r) :=
  .add (.localWeights (by intro i _; norm_num [plain,Buy.ok]))
    (.window hs zero_le_one zero_le_one)

theorem plain_price (p : Parameters) (x : Letter) :
    rhsSlot p x plain =
      -(ta x : ℝ) - (tf x : ℝ) - p.alpha*(na x : ℝ) + (ex x : ℝ) + d p*(km x : ℝ) := by
  cases x <;> norm_num [rhsSlot,plain,Buy.cell,localRow,A,B,t,ta,tf,na,km,ex,out,bit] <;> ring

theorem base_rhs (s r : Finset (Fin n)) : (base p w s r).rhs = R0 p w s := by
  simp only [base,plus_rhs,frame_rhs,slots_rhs,plain_price,sum_add_distrib,sum_sub_distrib,
    sum_neg_distrib,← mul_sum,R0,bal,cnt,D,d]
  ring

theorem plain_cols (p : Parameters) (x : Letter) :
    let c := plain.cell p x
    c.u + sign x =
      (if x = z then 1 else 0) + (if B x then p.beta / d p else 0) ∧
    c.v + sign x = if x = z then 1 else 0 := by
  have hd := (d_pos p).ne'
  cases x <;> norm_num [plain,Buy.cell,localRow,A,B,out,sign] <;>
    try field_simp
  all_goals simp [d]

theorem base_cols {s r} (hr : r ⊆ s) (hs : ∀ i ∈ s, out (w i) = false → i ∈ r) :
    (base p w s r).cols := by
  intro i
  by_cases h : i ∈ r
  · simp only [base,plus,slots,frame,if_pos h,if_pos (hr h),mul_one]
    rw [(plain_cols p (w i)).1,(plain_cols p (w i)).2]
    have hb := div_nonneg p.beta_nonneg (d_pos p).le
    split_ifs <;> constructor <;> linarith
  by_cases hi : i ∈ s
  · have hx : out (w i) = true := Bool.eq_true_of_not_eq_false fun he => h (hs i hi he)
    simp only [base,plus,slots,frame,if_pos hi,if_neg h]
    cases hx' : w i <;> simp [hx',out,plain,Buy.cell,localRow,A,B] at hx ⊢
  simp [base,plus,slots,frame,h,hi]

variable {l : Fin n}

theorem t0_rows (hl : LastEntry w l) : Rows p w (t0 p w l) :=
  base_rows (leftSpan hl.1)

theorem t0_rhs : (t0 p w l).rhs = R0 p w univ := base_rhs _ _

theorem t0_cols (hl : LastEntry w l) : (t0 p w l).cols :=
  base_cols (subset_univ _) (fun i _ hi => mem_Iic.mpr (hl.2 i hi))

theorem t0_iff (hl : LastEntry w l) :
    (t0 p w l).pass ↔ p.beta*(cnt w univ km+1) <
      1+p.alpha*(cnt w univ na-1)+(bal w univ-4) := by
  rw [Table.pass,and_iff_right (t0_cols hl),t0_rhs,R0,sub_neg]

/-- For windowed T0 the pivot range and local range coincide. -/
theorem windowed_iff {s} (hs : Span w s) :
    Rows p w (base p w s s) ∧ ((base p w s s).pass ↔ R0 p w s < 0) := by
  have hc : (base p w s s).cols := base_cols (Subset.refl _) fun _ h _ => h
  exact ⟨base_rows hs,by rw [Table.pass,and_iff_right hc,base_rhs]⟩

end
end Msverify.K3.Q1.Earlier
