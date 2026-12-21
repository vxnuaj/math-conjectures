import Covering.SparseTail

/-! First moment estimate for deleting all indices lying in short triples. -/
noncomputable section
open Finset Classical
namespace Covers.Partite
open Law Lower
variable {T I : Type} [Fintype T] [Fintype I] {n r m : ℕ} {ε : ℝ}

lemma union_estimate (P : Law T) (R : T → Prop) (E : I → T → Prop) (b : ℝ)
    (h : ∀ t, R t → ∃ i, E i t) (hb : ∀ i, P.avg (fun t => flag (E i t)) ≤ b) :
    P.avg (fun t => flag (R t)) ≤ Fintype.card I * b := by
  have hh (t : T) : flag (R t) ≤ ∑ i, flag (E i t) := by
    by_cases he : R t
    · obtain ⟨i,hi⟩ := h t he
      exact le_trans (by simp [flag,he,hi] : flag (R t) ≤ flag (E i t))
        (single_le_sum (f:=fun i => flag (E i t)) (fun i _ => flag_nn _) (mem_univ i))
    rw [flag,if_neg he]
    exact sum_nonneg fun _ _ => flag_nn _
  apply (P.mono hh).trans
  rw [P.sum_avg]
  exact (sum_le_sum fun i _ => hb i).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

lemma three_events (P : Law T) (A : T → Prop) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (copies m P).avg (fun w => flag (A (w i) ∧ A (w j) ∧ A (w k))) =
      (P.avg fun a => flag (A a))^3 := by
  let Y (a : T) := flag (A a)
  have h (w : Fin m → T) : flag (A (w i) ∧ A (w j) ∧ A (w k)) =
      Y (w i) * (Y (w j) * Y (w k)) := by
    by_cases hi : A (w i) <;> by_cases hj : A (w j) <;> simp [hi,hj,Y,flag]
  let Q := fun _ : Fin m => P
  simp_rw [h]
  unfold copies
  rw [factor (Ω:=fun _ => T) Q i Y (fun w => Y (w j) * Y (w k)) (by simp [hij.symm,hik.symm]),
    factor (Ω:=fun _ => T) Q j Y (fun w => Y (w k)) (by simp [hjk.symm]),
    marginal (Ω:=fun _ => T) Q k Y]
  change P.avg Y * (P.avg Y * P.avg Y) = (P.avg Y)^3
  ring

abbrev Draw (n r m : ℕ) := Fin m → SubsetOf n r

def flaw (i j k : Fin m) (w : Draw n r m) := i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ((w i).val ∪ (w j).val ∪ (w k).val).card ≤ 2*r

def ruined (w : Draw n r m) (i : Fin m) := ∃ j k, flaw i j k w

def waste (w : Draw n r m) := ((univ.filter fun i => ruined w i).card:ℝ)

lemma safe_wide (w : Draw n r m) :
    wide (fun i : ↥(univ.filter fun i => ¬ruined w i) => (w i.val).val) r := by
  intro i j k hij hik hjk
  by_contra! h
  apply (mem_filter.mp i.property).2
  exact ⟨j.val,k.val,mt Subtype.ext hij,mt Subtype.ext hik,mt Subtype.ext hjk,h⟩

variable [Nonempty (SubsetOf n r)]

lemma flaw_mean (hr : 0 < r) (hn : 2*r ≤ n) (he : (r:ℝ)^2 ≤ ε*n) (hs : ε ≤ 1/2)
    (i j k : Fin m) :
    (copies m (flat (SubsetOf n r))).avg (fun w => flag (flaw i j k w)) ≤
      (scale r)^3 / (n:ℝ)^r := by
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have sp : 0 ≤ scale r := by unfold scale; positivity
  by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
  swap
  · have h (w : Draw n r m) : ¬flaw i j k w := fun h => hd ⟨h.1,h.2.1,h.2.2.1⟩
    simp only [flag,h,if_false,Law.const]
    positivity
  let A := fun (S : SubsetOf n (2*r)) (a : SubsetOf n r) => a.val ⊆ S.val
  let E := fun (S : SubsetOf n (2*r)) (w : Draw n r m) => A S (w i) ∧ A S (w j) ∧ A S (w k)
  have he' (w : Draw n r m) (h : flaw i j k w) : ∃ S, E S w := by
    obtain ⟨S,hS,hc⟩ := exists_superset_card_eq h.2.2.2 (by rwa [Fintype.card_fin])
    refine ⟨⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,?_⟩
    rw [union_subset_iff,union_subset_iff] at hS
    exact ⟨hS.1.1,hS.1.2,hS.2⟩
  have hl (S : SubsetOf n (2*r)) :
      (copies m (flat (SubsetOf n r))).avg (fun w => flag (E S w)) ≤ (scale r/(n:ℝ)^r)^3 := by
    rw [show (fun w => flag (E S w)) = (fun w =>
      flag (A S (w i) ∧ A S (w j) ∧ A S (w k))) from rfl]
    rw [three_events _ _ hd.1 hd.2.1 hd.2.2]
    exact pow_le_pow_left₀ (Law.nn _ fun _ => flag_nn _)
      (inside_prob hr (by omega) he hs S.val (subset_size S)) 3
  apply (union_estimate _ _ E _ he' hl).trans
  rw [card_subsets,mul_comm 2]
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (Nat.choose_le_pow n (2*r))
  rw [Nat.cast_pow,mul_comm 2,pow_mul] at hb
  apply (mul_le_mul_of_nonneg_right hb (show 0 ≤ (scale r/(n:ℝ)^r)^3 by positivity)).trans
  exact le_of_eq (by field_simp)

lemma waste_mean (hr : 0 < r) (hn : 2*r ≤ n) (he : (r:ℝ)^2 ≤ ε*n) (hs : ε ≤ 1/2)
    (m : ℕ) : (copies m (flat (SubsetOf n r))).avg waste ≤ (m:ℝ)^3 * scale r^3 / (n:ℝ)^r := by
  have h (w : Draw n r m) : waste w = ∑ i, flag (ruined w i) := (sum_flag (ruined w)).symm
  rw [funext h,Law.sum_avg]
  let b := scale r ^ 3 / (n:ℝ)^r
  have hi (i : Fin m) : (copies m (flat (SubsetOf n r))).avg (fun w => flag (ruined w i)) ≤
      Fintype.card (Fin m × Fin m) * b := by
    apply union_estimate _ _ (fun jk : Fin m × Fin m => flaw i jk.1 jk.2) b
    · rintro w ⟨j,k,hjk⟩
      exact ⟨(j,k),hjk⟩
    exact fun jk => flaw_mean hr hn he hs i jk.1 jk.2
  apply (sum_le_sum (fun i _ => hi i)).trans
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  unfold b
  exact le_of_eq (by ring)

end Covers.Partite
