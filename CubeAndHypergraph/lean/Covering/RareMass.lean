import Covering.RareShift
import Covering.Precision

/-! Each free position uses an active letter in at most an a/q
fraction of the row. Only a first moment is needed. -/
noncomputable section
open Finset Classical
namespace Cube.Rare
variable {I : Type} [DecidableEq I] [Fintype I] {q d a b l r : ℕ} [NeZero q]
    {P : Cell I q} {D : Finset I} {x : I → Fin q} {i : I}

omit [NeZero q] in
lemma replacement (hp : P ∈ row D x l) (hi : i ∉ stars P) :
    Function.update P i (some (x i)) ∈ row (D.erase i) x l := by
  have he : stars (Function.update P i (some (x i))) = stars P := by
    ext j
    by_cases h : j=i
    · subst j
      simp [star.not.mp hi]
    simp [h]
  refine mem_row.mpr ⟨he ▸ (mem_row.mp hp).1,?_⟩
  intro j hj
  by_cases h : j=i
  · simp [h]
  rw [Function.update_of_ne h]
  exact (mem_row.mp hp).2 j (fun h' => hj (mem_erase.mpr ⟨h,h'⟩))

lemma active_at (ha : a < q) (hi : i ∈ D) (x : I → Fin q) (l : ℕ) :
    ((row D x l).filter fun P => i ∈ bottom (plain a P)).card ≤
      a*number q (D.card-1) l := by
  have e : ((Ico (q-a) q) ×ˢ row (D.erase i) x l).card = a*number q (D.card-1) l := by
    rw [card_product,Nat.card_Ico,row_card,card_erase_of_mem hi]
    congr 1
    omega
  rw [← e]
  have hstar (P : Cell I q) (h : i ∈ bottom (plain a P)) : i ∉ stars P := by
    simpa only [stars_plain] using (mem_sdiff.mp h).2
  apply card_le_card_of_injOn (fun P => ((read P i).val,Function.update P i (some (x i))))
  · intro P h
    obtain ⟨hp,hb⟩ := mem_filter.mp h
    have hs := hstar P hb
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨(on_iff ha hs).mp (mem_sdiff.mp hb).1,
      (read P i).isLt⟩,replacement hp hs⟩
  intro P hP Q hQ he
  funext j
  by_cases hj : j=i
  · subst j
    rw [← some_read (hstar P (mem_filter.mp hP).2),← some_read (hstar Q (mem_filter.mp hQ).2)]
    exact congrArg some (Fin.ext (congrArg Prod.fst he))
  have h : Function.update P i (some (x i)) j = Function.update Q i (some (x i)) j :=
    congrFun (congrArg Prod.snd he) j
  simpa [hj] using h

lemma total_level (ha : a < q) (D : Finset I) (x : I → Fin q) (l : ℕ) :
    ∑ P ∈ row D x l, level D (plain a P) ≤ D.card*(a*number q (D.card-1) l) := by
  have h (P : Cell I q) : level D (plain a P) =
      (D.filter fun i => i ∈ bottom (plain a P)).card := by
    simp only [level,filter_mem_eq_inter]
  simp_rw [h,card_filter]
  rw [sum_comm]
  apply le_trans _ (sum_const_nat (s:=D) (f:=fun _ => a*number q (D.card-1) l)
    (by intros; rfl)).le
  exact sum_le_sum fun _ hi => by simpa only [card_filter] using active_at ha hi x l

lemma smaller_row (q : ℕ) (hl : l < d) :
    q*number q (d-1) l ≤ number q d l := by
  rw [number,number,mul_left_comm,← pow_succ',show d-1-l+1=d-l by omega]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))

lemma central_count (ha : a < q) (hl : l < D.card) (hr : 64 ≤ r)
    (hb : r*D.card*a ≤ (b+1)*q) (x : I → Fin q) :
    (1-err r)*(number q D.card l:ℝ) ≤ (central a b false D x l).card := by
  let A := (row D x l).filter fun P => ¬level D (plain a P) ≤ b
  have h1 : A.card*(b+1) ≤ D.card*(a*number q (D.card-1) l) := by
    apply le_trans _ (total_level ha D x l)
    apply le_trans _ (sum_le_sum_of_subset (show A ⊆ row D x l from filter_subset ..))
    apply (sum_const_nat (s:=A) (f:=fun _ => b+1) (by intros; rfl)).symm.le.trans
    exact sum_le_sum fun _ hp => lt_of_not_ge (mem_filter.mp hp).2
  have he : r*A.card ≤ number q D.card l := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b+1 by omega)
    calc
      _ = r*(A.card*(b+1)) := by ring
      _ ≤ r*(D.card*(a*number q (D.card-1) l)) := Nat.mul_le_mul_left _ h1
      _ = r*D.card*a*number q (D.card-1) l := by ring
      _ ≤ (b+1)*q*number q (D.card-1) l := Nat.mul_le_mul_right _ hb
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (smaller_row q hl)
  have ht : (central a b false D x l).card + A.card = number q D.card l := by
    have hh : Idle.hits false D x l = row D x l := by ext P; simp [Idle.hits,Idle.Good]
    rw [central,hh]
    exact (card_filter_add_card_filter_not _).trans (row_card ..)
  have hh : ((central a b false D x l).card:ℝ) + A.card = number q D.card l := by
    exact_mod_cast ht
  have h : (r:ℝ)*A.card ≤ number q D.card l := by exact_mod_cast he
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  rw [sub_mul,one_mul,err,one_div,inv_mul_eq_div,sub_le_comm,le_div_iff₀ rp]
  rw [← hh,add_sub_cancel_left,mul_comm]
  exact h.trans_eq hh.symm

end Cube.Rare
