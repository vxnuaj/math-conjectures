import Covering.Single
import Covering.Protection
import Covering.Law

/-! No single repetition-free image can carry much mass if many factors
have no proper coloring with just one edge image. The same argument
works for arbitrary families of nonconstant multiset-valued functions. -/
open Finset Real
noncomputable section
namespace Covers.Blocks
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

omit [Fintype I] [∀ i, Fintype (E i)] [DecidableEq C] [∀ i, Nonempty (E i)] in
lemma patch_split (A : ∀ i, E i → Multiset C) {S D : Finset I} (hs : S ⊆ D)
    (w e : ∀ i, E i) :
    part A D (patch S w e) = part A S w + part A (D \ S) e := by
  unfold part
  conv_lhs => rw [← union_sdiff_of_subset hs, sum_union disjoint_sdiff_self_right]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [patch, hi]
  exact sum_congr rfl fun i hi => by simp [patch, (mem_sdiff.mp hi).2]

omit [Fintype I] [∀ i, Nonempty (E i)] in
private lemma recover_part (A : ∀ i, E i → Multiset C) {D : Finset I} {i : I} (hi : i ∈ D)
    (h : ∀ w, (part A D w).Nodup) (e : ∀ i, E i) :
    (part A D e).filter (fun c => ∃ j, c ∈ A i j) = A i (e i) := by
  unfold part
  rw [← add_sum_erase _ _ hi, Multiset.filter_add]
  rw [Multiset.filter_eq_self.mpr (fun _ hc => ⟨e i,hc⟩), Multiset.filter_eq_nil.mpr, add_zero]
  intro c hc he
  obtain ⟨j,hj⟩ := he
  obtain ⟨k,hk,hc⟩ := Multiset.mem_sum.mp hc
  have hh := h (Function.update e i j)
  unfold part at hh
  rw [← add_sum_erase _ _ hi, Multiset.nodup_add, Function.update_self] at hh
  exact Multiset.disjoint_left.mp hh.2.2 hj
    (Multiset.mem_sum.mpr ⟨k,hk,by rwa [Function.update_of_ne (mem_erase.mp hk).1]⟩)

variable (A : ∀ i, E i → Multiset C)

def varied (i : I) : Prop := ∀ x : Multiset C, x.Nodup → ∃ j, A i j ≠ x

omit [Fintype I] in
private theorem forbidden {D : Finset I} {i : I} (hi : i ∈ D) (hv : varied A i)
    {x : Multiset C} (hx : x.Nodup) :
    ∃ (S : Finset I) (w : ∀ i, E i), S ⊆ D ∧ S.Nonempty ∧ S.card ≤ 2 ∧
      ∀ e, sub S e = sub S w → part A D e ≠ x := by
  by_cases h : ∀ w, (part A D w).Nodup
  · obtain ⟨j,hj⟩ := hv (x.filter (fun c => ∃ j, c ∈ A i j)) (hx.filter _)
    let w := Function.update (Classical.arbitrary (∀ i, E i)) i j
    refine ⟨{i},w,singleton_subset_iff.mpr hi,singleton_nonempty _,by simp,?_⟩
    intro e he he'
    have eq : e i = j := by
      simpa [sub,w] using congrFun he ⟨i,mem_singleton_self _⟩
    exact hj (by rw [← he', recover_part A hi h, eq])
  push Not at h
  obtain ⟨w,hw⟩ := h
  obtain ⟨S,hs,hn,hl,hb⟩ := witness A D w hw
  refine ⟨S,w,hs,hn,hl,?_⟩
  intro e he h'
  have ee : patch S e e = e := funext fun _ => by simp [patch]
  have hn' := hx
  rw [← h', ← ee, patch_split A hs, Multiset.nodup_add] at hn'
  have hb' := hn'.1
  rw [part_eq A _ e w he] at hb'
  have hc := Multiset.toFinset_card_eq_card_iff_nodup.mpr hb'
  unfold defect at hb
  omega

omit [∀ i, Nonempty (E i)] in
lemma sum_patch (S : Finset I) (f : (∀ i, E i) → ℝ) :
    (∑ w, ∑ e, f (patch S w e)) = (Fintype.card (∀ i, E i) : ℝ) * ∑ e, f e := by
  let T := (∀ i, E i) × (∀ i, E i)
  let swap : T → T := fun u => (patch S u.2 u.1, patch S u.1 u.2)
  have hs : Function.Involutive swap := by
    intro u
    ext i <;> by_cases hi : i ∈ S <;> simp [swap,patch,hi]
  have hh := Equiv.sum_comp hs.toPerm (fun u : T => f u.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  change (∑ w, ∑ e, f (patch S w e)) = ∑ _ : (∀ i, E i), ∑ e, f e at hh
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  exact hh

def atom (D : Finset I) (x : Multiset C) :=
  ((univ.filter fun e => part A D e = x).card : ℝ)

omit [∀ i, Nonempty (E i)] in
lemma atom_sum (D : Finset I) (x : Multiset C) :
    atom A D x = ∑ e, if part A D e = x then (1:ℝ) else 0 := by
  simp [atom]

def gap (b : ℕ) : ℝ := 1 / (2*(b:ℝ)^2)

lemma gap_pos {b : ℕ} (hb : 1 ≤ b) : 0 < gap b := by unfold gap; positivity

private lemma decay_step {b s d d' : ℕ} (hb : 1 ≤ b) (hs : s ≤ 2) (hd : d ≤ s + d') :
    (1 - 1 / (b:ℝ)^2) * exp (-(gap b * d')) ≤ exp (-(gap b * d)) := by
  have h' : (d : ℝ) ≤ 2 + d' := by exact_mod_cast (hd.trans (Nat.add_le_add_right hs _))
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b from hb)
  have he : 1 / (b:ℝ)^2 = 2 * gap b := by unfold gap; field_simp
  rw [he]
  have h := add_one_le_exp (-(2 * gap b))
  apply (mul_le_mul_of_nonneg_right (by linarith : 1-2*gap b ≤ exp (-(2*gap b)))
    (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h' (gap_pos hb).le]

/-- Every active factor is nonconstant on simple targets. Each attempted
realization of a fixed simple sum loses at least one assignment per pair. -/
theorem atom_bound {b : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (D U : Finset I) (hu : U ⊆ D) (ha : ∀ i ∈ U, varied A i)
    {x : Multiset C} (hx : x.Nodup) :
    atom A D x ≤ Fintype.card (∀ i, E i) * exp (-(gap b * U.card)) := by
  induction D using Finset.strongInductionOn generalizing U x with
  | _ D ih =>
    let N := (Fintype.card (∀ i, E i) : ℝ)
    have hp : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
    rcases U.eq_empty_or_nonempty with h|⟨i,hi⟩
    · subst U
      simp only [atom, card_empty, Nat.cast_zero, mul_zero, neg_zero, exp_zero, mul_one]
      exact_mod_cast card_le_univ _
    obtain ⟨S,w,hS,hn,hc,hf⟩ := forbidden A (hu hi) (ha i hi) hx
    have hlt : D \ S ⊂ D := by
      obtain ⟨j,hj⟩ := hn
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hS hj))).2 hj⟩
    let c := N * exp (-(gap b * (U \ S).card))
    have hc' : 0 ≤ c := mul_nonneg hp.le (exp_pos _).le
    let f := fun e => if part A D e = x then (1:ℝ) else 0
    let bad := fun q => sub S q = sub S w
    have step (q) : (∑ e, f (patch S q e)) ≤ c - (if bad q then c else 0) := by
      split
      next h =>
        rw [sub_self]
        apply sum_nonpos
        intro e _
        have he : sub S (patch S q e) = sub S w := by
          rw [← (show sub S q = sub S w from h)]
          exact funext fun j => by simp [sub,patch,j.property]
        simp [f, hf _ he]
      rw [sub_zero]
      by_cases h : ∃ r, part A D (patch S q r) = x
      · obtain ⟨r,hr⟩ := h
        rw [patch_split A hS] at hr
        have hy : (part A (D \ S) r).Nodup :=
          (Multiset.nodup_add.mp (hr.symm ▸ hx : (part A S q + part A (D \ S) r).Nodup)).2.1
        apply le_trans _ (ih (D \ S) hlt (U \ S) (sdiff_subset_sdiff hu (by rfl))
          (fun j hj => ha j (mem_sdiff.mp hj).1) hy)
        rw [atom_sum]
        apply sum_le_sum
        intro e _
        unfold f
        simp [patch_split A hS, ← hr, add_right_inj]
      push Not at h
      simpa [f,h] using hc'
    let L := (univ.filter bad).card
    have frac : N ≤ (b:ℝ)^2 * L := by
      have hh : Fintype.card (∀ i, E i) ≤ b^2 * L :=
        (count_patch S bound w).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hc))
      unfold N
      exact_mod_cast hh
    have hfrac : N - L ≤ N * (1 - 1 / (b:ℝ)^2) := by
      rw [mul_sub, mul_one, sub_le_sub_iff_left, ← mul_div_assoc, mul_one,
        div_le_iff₀ (by positivity), mul_comm]
      exact frac
    have sz : U.card ≤ S.card + (U \ S).card := by
      have hh := card_le_card (show U ⊆ S ∪ (U \ S) by
        intro j hj; by_cases h : j ∈ S
        · exact mem_union_left _ h
        exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩))
      exact hh.trans (card_union_le ..)
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = ∑ q, ∑ e, f (patch S q e) := by rw [sum_patch, atom_sum]
      _ ≤ ∑ q, (c - if bad q then c else 0) := sum_le_sum fun q _ => step q
      _ = (N-L)*c := by
        rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul,
          nsmul_eq_mul, sub_mul]
      _ ≤ N * (1 - 1 / (b:ℝ)^2) * c := mul_le_mul_of_nonneg_right hfrac hc'
      _ = N * (N * ((1 - 1 / (b:ℝ)^2) * exp (-(gap b * (U \ S).card)))) := by
        dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (decay_step hb hc sz) hp.le) hp.le

end Covers.Blocks

namespace Covers.Product
open Blocks
variable {I W C : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [DecidableEq W]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  (A : ∀ i, E i → Finset W)

theorem simple_fiber {b : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (U : Finset I) (hu : ∀ i ∈ U, 2 ≤ homNumber (A i)) (f : I × W → C)
    {x : Multiset C} (hx : x.Nodup) :
    ((Cap.fiber (lab A f) x).card : ℝ) ≤
      Fintype.card (∀ i, E i) * exp (-(gap b * U.card)) := by
  apply atom_bound (localLabel A f) hb bound univ U (subset_univ _) _ hx
  intro i hi y hy
  by_contra! h
  have hh : (univ.image (localLabel A f i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    exact (h j).trans (h k).symm
  have h2 : 2 ≤ (univ.image (localLabel A f i)).card :=
    (hu i hi).trans (hom_bound (A i) C (fun w => f (i,w)) (fun j => by
      change (localLabel A f i j).Nodup; rw [h]; exact hy))
  omega
end Covers.Product
