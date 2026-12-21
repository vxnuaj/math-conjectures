import Completion.GraphBridge

/-! Sharp strictness in graph terminology. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Bipartite
open Article
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Nonempty A] [Nonempty B]

theorem isolate_zero (E : Finset (A × B)) (h : ¬Live E) :
    count E = 0 ∧
    (∏ a, (graph E).degree (.inl a)) * (∏ b, (graph E).degree (.inr b)) = 0 := by
  haveI : Nontrivial (A ⊕ B) :=
    ⟨Sum.inl (Classical.arbitrary A),Sum.inr (Classical.arbitrary B),by simp⟩
  have hd : ¬ (graph E).Connected :=
    fun c => h (fun v => c.preconnected.degree_pos_of_nontrivial v)
  exact ⟨count_zero hd,by simpa [count_zero hd] using
    ((ordinary_ferrers E).2.mpr (Or.inl h)).symm⟩

theorem strict_iff (E : Finset (A × B)) (h : Live E) :
    ferrersRatio E < 1 ↔ ¬NestedRows E := by
  have hh := weighted_stability (fun _ => one_pos) (fun _ => one_pos) E h
  rw [weighted_one] at hh
  have nn := distance_nn (fun _ => one_pos) (fun _ => one_pos) E
  have le := hh.1.trans (hh.2.1.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  rw [lt_iff_le_and_ne, and_iff_right le,Ne,hh.2.2]

variable [Nontrivial A] [Nontrivial B]

def gapValue (A B : Type) [Fintype A] [Fintype B] :=
  1 - 1 / (((Fintype.card A:ℝ)-1)^2 * ((Fintype.card B:ℝ)-1)^2)

omit [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] [Nontrivial A] [Nontrivial B] in
theorem gap_identity :
    (1 - ∏ i, 1 / ((Fintype.card (Label A B i) : ℝ) - 1)^2) = gapValue A B := by
  rw [Fintype.prod_bool,mul_comm,div_mul_div_comm,one_mul]
  rfl

/-- Exactly the maximum over non-Ferrers graphs without isolates. -/
theorem graph_maximum :
    IsGreatest {r : ℝ | ∃ E : Finset (A × B),
      Live E ∧ ¬NestedRows E ∧ ferrersRatio E = r} (gapValue A B) := by
  let e := Fintype.equivFin Bool
  have h := uniform_maximum (V := Label A B) e
  dsimp only at h
  rw [gap_identity] at h
  constructor
  · obtain ⟨S,hp,lt,eq⟩ := h.1
    obtain ⟨D,rfl⟩ := all_omitted S
    rw [unit_ratio] at eq lt
    rw [unit_active] at hp
    exact ⟨D,hp,(strict_iff D hp).mp lt,eq⟩
  rintro _ ⟨E,hp,hn,rfl⟩
  apply h.2
  exact ⟨omitted E, (unit_active E).mpr hp,
    (unit_ratio E e).trans_lt ((strict_iff E hp).mpr hn),unit_ratio E e⟩

/-- Every choice of two disjoint deleted edges attains the maximum. -/
theorem disjoint_deletions (a c : A) (b d : B) (hac : a ≠ c) (hbd : b ≠ d) :
    let E := ({(a,b),(c,d)} : Finset (A × B))ᶜ
    Live E ∧ ¬NestedRows E ∧ ferrersRatio E = gapValue A B := by
  intro E
  let e := Fintype.equivFin Bool
  let u := points A B (a,b)
  let v := points A B (c,d)
  have h : ∀ i, u i ≠ v i := by rintro (_|_);exact hac;exact hbd
  have z : Signed.twoPoints u v = omitted E := by
    funext p
    obtain ⟨⟨i,j⟩,rfl⟩ := (points A B).surjective p
    simp [Signed.twoPoints,u,v,omitted,E]
    tauto
  have hm := attainment e (fun _ _ => 1) (fun _ _ => one_pos) u v h (fun i =>
    (Enumeration.uniform_odds (Label A B) i (u i) (v i)).trans
      (Enumeration.uniform_gamma (Label A B) i).symm)
  dsimp only at hm
  simp_rw [z,unit_active,unit_ratio,Enumeration.uniform_gamma,gap_identity] at hm
  exact ⟨hm.1,(strict_iff E hm.1).mp hm.2.2,hm.2.1⟩

end Ferrers.Bipartite
