import Covering.EdgeLaw
import Covering.Sandwich

/-! Independent laws on the factors multiply the edge loads. -/
open Finset Classical
noncomputable section
namespace Covers.Transfer.EdgeLaw
open Lower Law Product
variable {I W V : Type} [Fintype I] [DecidableEq I]
    {X E J : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (E i)] [∀ i, Fintype (J i)]
    {A : ∀ i, E i → Finset W} {B : ∀ i, J i → Finset V}
    (D : ∀ i, EdgeLaw (X i) (A i) (B i))

def tensor : EdgeLaw (∀ i, X i) (tag A) (tag B) where
  law := joint fun i => (D i).law
  vertex x y := (y.1,(D y.1).vertex (x y.1) y.2)
  edge x e i := (D i).edge (x i) (e i)
  image x e := by
    rw [tag_map]
    change _ = lab B id _
    apply sum_congr rfl
    intro i _
    exact (Multiset.map_map (Prod.mk i) ((D i).vertex (x i)) _).symm.trans
      (congrArg (Multiset.map (Prod.mk i)) ((D i).image (x i) (e i)))

omit [∀ i, Fintype (E i)] [∀ i, Fintype (J i)] in
lemma tensor_entry (e : ∀ i, E i) (j : ∀ i, J i) :
    (tensor D).law.avg (fun x => flag ((tensor D).edge x e = j)) =
      ∏ i, (D i).law.avg (fun x => flag ((D i).edge x (e i) = j i)) := by
  rw [avg]
  simp only [Law.avg]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  apply congrArg (_ * ·)
  simp only [flag]
  rw [@Fintype.prod_boole I ℝ _ _ (fun i => (D i).edge (x i) (e i) = j i)
    (fun _ => Classical.propDecidable _)]
  simp [funext_iff,tensor]

omit [∀ i, Fintype (J i)] in
theorem tensor_load (j : ∀ i, J i) :
    (tensor D).load j = ∏ i, (D i).load (j i) := by
  unfold load
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun e _ => tensor_entry D e j

theorem tensor_balanced (h : ∀ i, (D i).balanced) : (tensor D).balanced := by
  intro j
  rw [tensor_load]
  simp_rw [fun i => h i (j i)]
  rw [prod_div_distrib,Fintype.card_pi,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod]

end Covers.Transfer.EdgeLaw
