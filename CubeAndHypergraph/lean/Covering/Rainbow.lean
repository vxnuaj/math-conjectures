import Covering.LocalCompare
import Mathlib.Data.Fintype.CardEmbedding

/-! Maximum partite subgraphs. Edges may have indices, so that the
same statement covers nonnegative integer edge weights. -/
open Finset Classical
noncomputable section
namespace Covers.Partite
open Law Lower

variable {W E C : Type} [Fintype W] [Fintype E] {r : ℕ}

def units [DecidableEq C] (G : E → Finset W) (f : W → C) :=
  (univ.filter fun e => ((G e).val.map f).Nodup).card

def best (G : E → Finset W) (r : ℕ) :=
  (univ : Finset (W → Fin r)).sup (units G)

lemma bound (G : E → Finset W) (f : W → Fin r) : units G f ≤ best G r :=
  le_sup (f:=units G) (mem_univ f)

lemma best_le {G : E → Finset W} {a : ℕ} (h : ∀ f : W → Fin r, units G f ≤ a) :
    best G r ≤ a := Finset.sup_le fun f _ => h f

lemma best_card (G : E → Finset W) (r : ℕ) : best G r ≤ Fintype.card E :=
  best_le fun _ => (card_filter_le ..).trans_eq card_univ

lemma attain (G : E → Finset W) (hr : 0 < r) :
    ∃ f : W → Fin r, units G f = best G r := by
  haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  obtain ⟨f,_,hf⟩ := exists_mem_eq_sup univ univ_nonempty (units (C:=Fin r) G)
  exact ⟨f,hf.symm⟩

def chance (r : ℕ) : ℝ := r.factorial / (r:ℝ)^r

lemma chance_pos (hr : 0 < r) : 0 < chance r := by
  have := Nat.factorial_pos r
  unfold chance
  positivity

lemma chance_half (hr : 2 ≤ r) : chance r ≤ 1/2 := by
  have ht : 2*r.factorial ≤ r^r := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← add_assoc,Nat.factorial_succ,pow_succ',mul_left_comm]
      exact Nat.mul_le_mul_left _ ((ih (by omega)).trans (Nat.pow_le_pow_left (by omega) _))
  have hp : 0 < r := by omega
  rw [chance,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm _ (2:ℝ)]
  exact_mod_cast ht

omit [Fintype E] in
lemma lower [DecidableEq W] (a : Finset W) (ha : a.card = r) :
    r.factorial * r^(Fintype.card W-r) ≤ count (fun f : W → Fin r => (a.val.map f).Nodup) := by
  let T := (↥a ↪ Fin r) × ({i // i ∉ a} → Fin r)
  let f (x : T) (i : W) := if h : i ∈ a then x.1 ⟨i,h⟩ else x.2 ⟨i,h⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Prod.ext
    · apply Function.Embedding.ext; intro i
      simpa [f,i.property] using congrFun h i.val
    funext i
    simpa [f,i.property] using congrFun h i.val
  have hg (x : T) : (a.val.map (f x)).Nodup := by
    apply (Multiset.nodup_map_iff_inj_on a.nodup).mpr
    intro i hi j hj e
    change i ∈ a at hi
    change j ∈ a at hj
    simp only [f,dif_pos hi,dif_pos hj] at e
    exact congrArg Subtype.val (x.1.injective e)
  rw [count_eq]
  have h : Fintype.card T = r.factorial * r^(Fintype.card W-r) := by
    unfold T
    rw [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,
      Fintype.card_subtype_compl (· ∈ a),Fintype.card_coe,ha,Fintype.card_fin,Nat.descFactorial_self]
  rw [← h,← card_univ]
  exact card_le_card_of_injOn f (fun x _ => mem_filter.mpr ⟨mem_univ _,hg x⟩) hf.injOn

omit [Fintype E] in
lemma probability [DecidableEq W] [Nonempty (Fin r)] (a : Finset W) (ha : a.card = r) :
    chance r ≤ (flat (W → Fin r)).avg (fun f => flag (a.val.map f).Nodup) := by
  have hr := Fin.pos_iff_nonempty.mpr (inferInstance : Nonempty (Fin r))
  have hs : r ≤ Fintype.card W := ha ▸ card_le_univ a
  rw [flat_flag,chance,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : r.factorial * Fintype.card (W → Fin r) ≤
      count (fun f : W → Fin r => (a.val.map f).Nodup)*r^r := by
    apply le_trans _ (Nat.mul_le_mul_right _ (lower a ha))
    rw [Fintype.card_fun,Fintype.card_fin,mul_assoc,← pow_add,Nat.sub_add_cancel hs]
  exact_mod_cast hh

end Covers.Partite
