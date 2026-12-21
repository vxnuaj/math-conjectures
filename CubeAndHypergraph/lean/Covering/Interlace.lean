import Covering.Crossings

/-! A genuine corner between each pair of prescribed neighboring tilts.
Only two candidate partitions are needed. -/
open Real Filter Finset Topology
noncomputable section
namespace Covers.Product.Column

variable {n : ℕ} (z : Fin (n+1) → ℝ) (q : Fin n → ℚ)
def interlaces := ∀ i, X (z i.castSucc) < q i ∧ (q i:ℝ) < X (z i.succ)

lemma interlace_exists (hz : StrictMono z) : ∃ q, interlaces z q := by
  choose q h h' using fun i : Fin n => exists_rat_btwn (X_strict (hz (Fin.castSucc_lt_succ (i := i))))
  exact ⟨q,fun i => ⟨h i,h' i⟩⟩

lemma q_strict (hz : StrictMono z) (hq : interlaces z q) : StrictMono q := by
  intro i j hij
  have h := (hq i).2.trans_le ((X_strict.comp hz).monotone (Fin.succ_le_castSucc_iff.mpr hij))
  exact_mod_cast h.trans (hq j).1

lemma different (hz : StrictMono z) (hq : interlaces z q)
    (k : Fin (n+1)) (i : Fin n) : X (z k) ≠ q i := by
  rcases le_or_gt k i.castSucc with h|h
  · exact (((X_strict.comp hz).monotone h).trans_lt (hq i).1).ne
  exact ((hq i).2.trans_le
    ((X_strict.comp hz).monotone (Fin.castSucc_lt_iff_succ_le.mp h))).ne'

lemma pick_letter (hz : StrictMono z) (hq : interlaces z q) (k : Fin (n+1)) :
    ∃ b : Bool, ∀ d, d ≠ b →
      value (cutPoly q d) (X (z k)) < value (cutPoly q b) (X (z k)) := by
  have h : value (cutPoly q true) (X (z k)) ≠ value (cutPoly q false) (X (z k)) := by
    rw [(cut q _).1,(cut q _).2]
    exact prod_ne_zero_iff.mpr fun i _ => factor_ne _ _ (different z q hz hq _ i)
  rcases h.lt_or_gt with h|h
  · exact ⟨false,by rintro (_|_) hd; exact (hd rfl).elim; exact h⟩
  exact ⟨true,by rintro (_|_) hd; exact h; exact (hd rfl).elim⟩

def between (G : TripleSystem Bool) (t u : ℝ) :=
  ∃ a b, a < u ∧ u < b ∧ optimal G.G t a ∧ optimal G.G t b

def split (G : TripleSystem Bool) (q : Fin n → ℚ) (u r : Fin n → ℝ) :=
  (∀ t, spectrum G false t - spectrum G true t =
      (2-X t) * (value (cutPoly q true) (X t) - value (cutPoly q false) (X t))) ∧
  StrictMono r ∧ ∀ i,
    u i ∈ Set.Ioo (0:ℝ) 1 ∧ X (u i) = q i ∧
    (∀ t, ¬ optimal G.G t (u i)) ∧
    r i ∈ Set.Ioo 0 (log (Fintype.card G.J)) ∧ corner G.G (r i) ∧ between G (r i) (u i)

theorem interlacing (hz : StrictMono z) (hi : ∀ i, z i ∈ Set.Ioo (0:ℝ) 1)
    (hq : interlaces z q) :
    ∃ (M : TripleSystem Bool) (u r : Fin n → ℝ), split M q u r := by
  choose w hw using pick_letter z q hz hq
  obtain ⟨M,τ,H,he⟩ := poly_words z w hz hi hw
  have ht (i : Fin n) : ∃ a ∈ Set.Ioo (z i.castSucc) (z i.succ), X a = q i := by
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc (hz (Fin.castSucc_lt_succ (i := i))).le
      X_cont.continuousOn (show (q i : ℝ) ∈ Set.Icc _ _ from ⟨(hq i).1.le,(hq i).2.le⟩)
    exact ⟨a,⟨X_strict.lt_iff_lt.mp ((hq i).1.trans_eq he.symm),
      X_strict.lt_iff_lt.mp (he.trans_lt (hq i).2)⟩,he⟩
  choose u hu hu' using ht
  have hm (i) : u i ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨(hi _).1.trans (hu i).1,(hu i).2.trans (hi _).2⟩
  have skip (i) := cut_skip M q (q_strict z q hz hq).injective (he false true) (hm i) i (hu' i)
  have hr (i : Fin n) := skipped (H.2 i.castSucc).2.1 (H.2 i.succ).2.1 (hu i).1 (hu i).2 (skip i)
  choose r hτ hc hb using hr
  refine ⟨M,u,r,he false true,?_,fun i => ⟨hm i,hu' i,skip i,?_,hc i,hb i⟩⟩
  · intro i j hij
    exact ((hτ i).2.trans_le (H.1.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hτ j).1
  · exact ⟨(H.2 _).1.1.trans (hτ i).1,(hτ i).2.trans (H.2 _).1.2⟩

end Covers.Product.Column
