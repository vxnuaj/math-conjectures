import Covering.Coarse

/-! Small, exact certificates. The list has one entry per original edge. -/
open Real Finset
noncomputable section
namespace Covers.Product
open Law Tilt

variable {W J : Type} [Fintype J] [DecidableEq W] (G : J → Finset W)
def counts (f : W → W) (i : J) :=
  (Cap.fiber (fun j => (G j).val.map f) ((G i).val.map f)).card

lemma counts_mono {g h} (H : refines g h) (j : J) : counts G g j ≤ counts G h j := by
  apply card_le_card
  intro k hk
  rw [Cap.mem_fiber] at hk ⊢
  exact coarser G H k j hk

lemma counts_pos (f : W → W) (i : J) : 0 < counts G f i :=
  pos_fiber (fun j => (G j).val.map f) i

variable {n : ℕ} (T : Fin n → Finset W) (f : W → W)
def table := List.ofFn (counts T f)

lemma sum_table (g : ℕ → ℝ) : ∑ i, g (counts T f i) = ((table T f).map g).sum := by
  rw [table,List.map_ofFn,List.sum_ofFn]
  rfl

lemma sum_logs (g : ℝ → ℝ) : ∑ i, g (logMultiplicity T f i) =
    ((table T f).map fun i : ℕ => g (log i)).sum :=
  sum_table T f (fun i => g (log i))

lemma Z_table (z : ℝ) : Z (logMultiplicity T f) z =
    ((table T f).map fun i : ℕ => exp ((z-1)*log i)).sum :=
  sum_logs T f (fun y => exp ((z-1)*y))

variable [NeZero n]

lemma mean_table : mProfile T f =
    (1 / (n:ℝ)) * ((table T f).map fun i : ℕ => log i).sum := by
  unfold mProfile avg
  simp only [flat,Fintype.card_fin,← mul_sum]
  exact congrArg _ (sum_logs T f id)

lemma var_table : vProfile T f =
    (1 / (n:ℝ)) * ((table T f).map fun i : ℕ => (log i-mProfile T f)^2).sum := by
  unfold vProfile avg
  simp only [flat,Fintype.card_fin,← mul_sum]
  exact congrArg _ (sum_logs T f (fun y => (y-mProfile T f)^2))

end Covers.Product
