import Covering.Sampling

/-! A local statistic for marking shared labels. A filling with a unique
label uses its sampled bit. Other fillings receive their mean. Thus
only the unique labels need independent samples, while the reference
mass for the lower tail is the mass of all fillings. -/
noncomputable section
open Finset Real Classical Covers.Sample
namespace Cube

variable {X Y : Type} [Fintype Y] [DecidableEq Y]
    {C p u r : ℝ}

def solo (F : Finset X) (a : X → Y) (i : X) := ∀ j ∈ F, a j = a i → j = i

def bit (s : Y → Bool) (y : Y) : ℝ := if s y then 1 else 0

def pay (F : Finset X) (a : X → Y) (p : ℝ) (s : Y → Bool) (i : X) :=
  if solo F a i then bit s (a i) else p

def bill (F : Finset X) (a : X → Y) (w : X → ℝ) (p : ℝ) (s : Y → Bool) :=
  ∑ i ∈ F, w i * pay F a p s i

def failBound (u r p C M : ℝ) := exp ((u*r-(1-u)*u*p*M)/C)

theorem bill_tail (F : Finset X) (a : X → Y) (w : X → ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : 0 < C)
    (hw : ∀ i ∈ F, w i ∈ Set.Icc (0:ℝ) C) (hu : 0 ≤ u) :
    risk (fun _ : Y => p) (fun s => bill F a w p s < r) ≤
      failBound u r p C (∑ i ∈ F, w i) := by
  let G := F.filter (solo F a)
  let N := F.filter (fun i => ¬solo F a i)
  let A : Y → ℝ := fun y => (∑ i ∈ G with a i = y, w i)/C
  have ha : ∀ y, A y ∈ Set.Icc (0:ℝ) 1 := by
    intro y
    by_cases he : (G.filter fun i => a i = y).Nonempty
    · obtain ⟨i,hi⟩ := he
      obtain ⟨hi',he⟩ := mem_filter.mp hi
      obtain ⟨hf,hs⟩ := mem_filter.mp hi'
      have hh : (G.filter fun i => a i = y) = {i} := by
        apply eq_singleton_iff_unique_mem.mpr
        exact ⟨hi,fun j hj => hs j (mem_filter.mp (mem_filter.mp hj).1).1
          ((mem_filter.mp hj).2.trans he.symm)⟩
      simp only [A,hh,sum_singleton]
      exact ⟨div_nonneg (hw _ hf).1 hc.le,(div_le_one hc).mpr (hw _ hf).2⟩
    simp [A,not_nonempty_iff_eq_empty.mp he]
  have hm : mean A (fun _ => p) = p * (∑ i ∈ G, w i) / C := by
    unfold mean A
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,← sum_mul,sum_fiberwise]; ring
  have hv (s : Y → Bool) :
      value A s = (∑ i ∈ G, w i * bit s (a i)) / C := by
    rw [← sum_fiberwise G a (fun i => w i * bit s (a i)), div_eq_mul_inv, sum_mul,value]
    refine sum_congr rfl fun y _ => ?_
    have h : (∑ i ∈ G with a i = y, w i * bit s (a i)) =
        (∑ i ∈ G with a i = y, w i) * bit s y := by
      rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [h]; cases he : s y <;> simp [A,bit,he,div_eq_mul_inv]
  let M := ∑ i ∈ N, w i
  have hn : 0 ≤ M := sum_nonneg fun i hi => (hw i (mem_filter.mp hi).1).1
  have he : (∑ i ∈ F, w i) = (∑ i ∈ G, w i) + M :=
    (sum_filter_add_sum_filter_not F (solo F a) w).symm
  have hh (s : Y → Bool) :
      bill F a w p s = (∑ i ∈ G, w i * bit s (a i)) + p*M := by
    rw [bill,← sum_filter_add_sum_filter_not F (solo F a)]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun i hi => by rw [pay,if_pos (mem_filter.mp hi).2]
    unfold M
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [pay,if_neg (mem_filter.mp hi).2,mul_comm]
  apply (lowerTail (fun _ => p) A (fun _ => hp) ha hu (r := (r-p*M)/C) _ ?_).trans
  · rw [failBound,exp_le_exp,hm,he]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg u) (mul_nonneg hp.1 hn)]
  intro s _ hs
  rw [hv]
  rw [hh] at hs
  exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hs.le) hc.le

end Cube
