import Covering.LocalCompare

/-! A finite law on edge-preserving maps. A load is the expected
number of edges mapping to one specified target edge. -/
open Finset Classical
noncomputable section
namespace Covers.Transfer
open Lower Law

variable {W V X E J : Type} [Fintype X] [Fintype E] [Fintype J]
    {A : E → Finset W} {B : J → Finset V}

/-- The indexing of outcomes and the induced maps on edges are explicit. -/
structure EdgeLaw (X : Type) [Fintype X] (A : E → Finset W) (B : J → Finset V) where
  law : Law X
  vertex : X → W → V
  edge : X → E → J
  image : ∀ x e, (A e).val.map (vertex x) = (B (edge x e)).val

namespace EdgeLaw
variable (D : EdgeLaw X A B)

def load (j : J) : ℝ := ∑ e, D.law.avg (fun x => flag (D.edge x e = j))

def balanced : Prop := ∀ j, D.load j = (Fintype.card E:ℝ) / Fintype.card J

omit [Fintype J] in
lemma nonneg (j : J) : 0 ≤ D.load j :=
  sum_nonneg fun _ _ => D.law.nn fun _ => flag_nn _

lemma evaluate (w : J → ℝ) :
    D.law.avg (fun x => ∑ e, w (D.edge x e)) = ∑ j, D.load j * w j := by
  simp only [load,sum_mul,← D.law.mul]
  rw [sum_comm,D.law.sum_avg]
  refine sum_congr rfl fun e _ => ?_
  rw [← D.law.sum_avg (fun j x => flag (D.edge x e = j) * w j)]
  apply D.law.congr
  intro x
  simp [flag]

lemma expected (P : J → Prop) :
    D.law.avg (fun x => ((univ.filter fun e => P (D.edge x e)).card:ℝ)) =
      ∑ j ∈ univ.filter P, D.load j := by
  rw [show (∑ j ∈ univ.filter P, D.load j) = ∑ j, D.load j * flag (P j) by
    rw [sum_filter];simp [flag],← D.evaluate]
  apply D.law.congr
  intro x
  rw [card_filter,Nat.cast_sum]
  simp [flag]

variable [DecidableEq V] [DecidableEq W]

lemma lands (x : X) : into (univ.image A) (univ.image B) (D.vertex x) := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := mem_image.mp ha
  exact ⟨_,mem_image_of_mem B (mem_univ _),D.image x e⟩

theorem force (hA : Function.Injective A) (hB : Function.Injective B)
    {t u : ℕ} {c : ℝ} (hb : ∀ j, D.load j ≤ c)
    (h : ∀ k : ℕ, (t:ℝ) ≤ c*k → u ≤ k) :
    forces (univ.image A) t (univ.image B) u := by
  intro P hp
  let S := fun j => P (B j).val
  have hh (x : X) : (t:ℝ) ≤ ((univ.filter fun e => S (D.edge x e)).card:ℝ) := by
    have ha := hp _ (D.lands x)
    unfold accepted at ha
    rw [filter_image,card_image_of_injective _ hA] at ha
    simpa only [S,D.image] using (Nat.cast_le (α:=ℝ)).mpr ha
  have he := D.law.ge hh
  rw [D.expected] at he
  rw [filter_image,card_image_of_injective _ hB]
  apply h
  apply he.trans
  apply (sum_le_sum fun j _ => hb j).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_comm]

omit [Fintype J] [DecidableEq W] [DecidableEq V] in
lemma literal (P : W → V) (Q : E → J) (h : ∀ e, (A e).val.map P = (B (Q e)).val)
    (c : ℝ) (hc : ∀ j, ((univ.filter fun e => Q e = j).card:ℝ) = c) :
    ∃ D : EdgeLaw Unit A B, ∀ j, D.load j = c := by
  refine ⟨⟨flat Unit,fun _ => P,fun _ => Q,fun _ => h⟩,fun j => ?_⟩
  rw [← hc j,card_filter,Nat.cast_sum]
  simp [load,flag,Law.avg,flat]

end EdgeLaw
end Covers.Transfer
