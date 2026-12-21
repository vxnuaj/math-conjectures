import Covering.MiddleRows
import Covering.Shift

/-! Both stages can be run on the same block of bottom levels. -/
open Finset Real Classical
noncomputable section
namespace Cube.Focus
variable {I : Type} [Fintype I] [DecidableEq I]
    {q d l t h h' b c L e z k : ℕ} [NeZero q] {p p' Q Q' : ℝ}

def width (q l c L z : ℕ) := L+l+c+1+z+(Nat.log 2 q+1)

def core (I : Type) [Fintype I] [DecidableEq I] (q d l L k b c : ℕ) [NeZero q] :=
  (band I q d l L k).filter fun A =>
    k+b < (bottom A).card + L ∧ (bottom A).card ≤ k+c

def extra (p' : ℝ) (z e : ℕ) := p' * (1/2^z) + 3/2^e

def enough (q d l t h h' b c L z e : ℕ) (p p' Q Q' : ℝ) :=
  2 ≤ q ∧ b ≤ c ∧
  quota q d l t h b (width q l c L z) e p Q ∧
  quota q d l t h' b (width q l c L z + d + e) e p' Q' ∧
  Q + (Q' + ((t-1:ℕ):ℝ)*(d-l+1:ℕ))*(d-l+1:ℕ) < (middle q d l b c:ℝ)

omit [DecidableEq I] [NeZero q] in
lemma small_row {A B G R : Finset (Cell I q)}
    (low : ((A ∪ B ∪ G) ∩ R).card < t) :
    (A ∩ R).card < t ∧ (B ∩ R).card < t ∧ (G ∩ R).card ≤ t-1 := by
  have le (U) (h : U ⊆ A ∪ B ∪ G) : (U ∩ R).card < t :=
    (card_le_card (inter_subset_inter h (Subset.refl R))).trans_lt low
  exact ⟨le A (subset_union_left.trans subset_union_left),
    le B (subset_union_right.trans subset_union_left),
    Nat.le_sub_one_of_lt (le G subset_union_right)⟩

theorem block (I : Type) [Fintype I] [DecidableEq I]
    (he : enough q d l t h h' b c L z e p p' Q Q') (k : ℕ) :
    ∃ T ⊆ band I q d l L k,
      (T.card:ℝ) ≤ p * (core I q d l L k b c).card +
        extra p' z e * (band I q d l L k).card ∧
      ∀ D : Finset I, D.card = d → ∀ x : I → Fin q, (base D x).card ≤ k →
        k < (base D x).card + L → t ≤ (T ∩ row D x l).card := by
  obtain ⟨hq,bc,q1,q2,goal⟩ := he
  let S := band I q d l L k
  let F := S.filter fun A => (bottom A).card ≤ k+c+1
  let r := k + c + 1 + l + z
  have hs (A) (hA : A ∈ S) : (live A).card + e ≤ r+(d+e) := by
    have := (mem_filter.mp hA).2.2
    unfold r; omega
  have hf (A) (hA : A ∈ F) : (live A).card + z ≤ r := by
    obtain ⟨ha,nb⟩ := mem_filter.mp hA
    have hc := bottom_card A
    rw [mem_layer.mp (mem_filter.mp ha).1] at hc
    unfold r; omega
  obtain ⟨w,hw⟩ := coupled S F q2.pos.le hs hf
  obtain ⟨A,asub,ac,ha⟩ := sample (short w) (normal k L b c) S q1 (by
    intro P hP hi
    apply pool_pow hi (bits_card r)
    have := (mem_filter.mp hP).2.1
    unfold width r; omega)
  obtain ⟨B,bsub,bcost,hb⟩ := sample w (special k c) S q2 (by
    intro P hP hi
    apply pool_pow hi (r := r+(d+e)) (by rw [Fintype.card_prod,bits_card,bits_card,← pow_add])
    have := (mem_filter.mp hP).2.1
    unfold width r; omega)
  let G := S.filter fun P => ¬Indep w (live P)
  refine ⟨A ∪ B ∪ G,union_subset (union_subset asub bsub) (filter_subset ..),?_,?_⟩
  · have le : (S.filter (eligible w (special k c))).card ≤
        (F.filter (fun P => ¬Indep (short w) (live P))).card := by
      apply card_le_card
      intro P hP
      obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hP
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,h₁⟩,exception_bad h₂⟩
    have le' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) q2.pos.le
    have tle := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show F.card ≤ S.card from
      card_filter_le ..)) (show 0 ≤ p'*(1/(2:ℝ)^z) from mul_nonneg q2.pos.le (by positivity))
    have eq : S.filter (eligible (short w) (normal k L b c)) = core I q d l L k b c := by
      ext; simp [core,S,eligible,normal]
    rw [eq] at ac
    have hu : ((A ∪ B ∪ G).card:ℝ) ≤ (A.card:ℝ)+B.card+G.card := by
      exact_mod_cast (card_union_le (A ∪ B) G).trans (Nat.add_le_add_right (card_union_le A B) _)
    change (G.card:ℝ) + p'*_ ≤ _ at hw
    change _ ≤ p * (core I q d l L k b c).card + extra p' z e * S.card
    unfold extra
    unfold countDep at hw
    rw [show (3:ℝ)/2^e = 3*(1/2^e) by ring]
    linarith only [le',tle,ac,hu,hw,bcost]
  intro D hd x lo hi
  have sub : row D x l ⊆ S := by
    subst d
    exact band_sub lo hi
  by_contra! low
  obtain ⟨la,lb,lg⟩ := small_row low
  have a := ha D hd x sub la
  have a' := hb D hd x sub lb
  have g : (bad w D x l).card ≤ t-1 := by
    apply le_trans _ lg
    apply card_le_card
    intro P hP
    obtain ⟨hr,hv⟩ := mem_filter.mp hP
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub hr,hv⟩,hr⟩
  subst d
  apply goal.not_ge
  apply le_trans (Nat.cast_le.mpr (comparison w hq bc lo hi l))
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  exact add_le_add a (mul_le_mul_of_nonneg_right
    (add_le_add a' (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _))

end Cube.Focus
