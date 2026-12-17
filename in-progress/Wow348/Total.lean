import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Choose

/-! Written on the Wall II, 348. Count directed edges, without assuming minimality
of the total dominating set or even acyclicity until the last step. -/
namespace Wow348
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def boundary : Finset V :=
  univ.filter fun b => G.degree b ≠ 2 ∧ ∃ a, G.degree a = 2 ∧ G.Adj b a

def Total (D : Finset V) : Prop := ∀ v, ∃ d ∈ D, G.Adj v d

noncomputable def totalDominationNumber : ℕ :=
  sInf {k | ∃ D : Finset V, Total G D ∧ D.card = k}

private lemma uniqueOutside {D : Finset V} (hD : Total G D)
    {a b c : V} (ha : G.degree a = 2) (hb : b ∉ D) (hc : c ∉ D)
    (hab : G.Adj b a) (hac : G.Adj c a) : b = c := by
  obtain ⟨d, hd, had⟩ := hD a
  by_contra h
  have hbd : b ≠ d := by rintro rfl; contradiction
  have hcd : c ≠ d := by rintro rfl; contradiction
  have hsub : ({b,c,d} : Finset V) ⊆ G.neighborFinset a := by
    intro v hv
    rw [mem_neighborFinset]
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hab.symm
    · exact hac.symm
    · exact had
  have hh := card_le_card hsub
  simp [h, hbd, hcd, ha] at hh

theorem incidence_bound (D : Finset V) (hD : Total G D) :
    2 * (boundary G).card + 2 * Fintype.card V ≤ 3 * D.card + 2 * G.edgeFinset.card := by
  classical
  by_cases hV : Nonempty V
  · letI := hV
    choose d hd had using fun v => hD v
    let X := (boundary G) \ D
    have hX (b) (hb : b ∈ X) :
        G.degree b ≠ 2 ∧ ∃ a, G.degree a = 2 ∧ G.Adj b a :=
      (mem_filter.mp (mem_sdiff.mp hb).1).2
    choose! a ha hba using fun b hb => (hX b hb).2
    let R := X.filter (fun b => a b ∉ D)
    have h1 : (X.filter (fun b => a b ∈ D)).card ≤
        (D.filter (fun v => G.degree v = 2)).card := by
      apply card_le_card_of_injOn a
      · intro b hb
        obtain ⟨hx, hi⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨hi, ha b hx⟩
      · intro b hb c hc he
        have bx := (mem_filter.mp hb).1
        have cx := (mem_filter.mp hc).1
        exact uniqueOutside G hD (ha b bx) (mem_sdiff.mp bx).2
          (mem_sdiff.mp cx).2 (hba b bx) (he.symm ▸ hba c cx : G.Adj c (a b))
    have h2 : (boundary G ∩ D).card ≤ (D.filter (fun v => ¬G.degree v = 2)).card := by
      apply card_le_card
      intro b hb
      obtain ⟨h, hd'⟩ := mem_inter.mp hb
      exact mem_filter.mpr ⟨hd', (mem_filter.mp h).2.1⟩
    have hB : (boundary G).card ≤ D.card + R.card := by
      have h := card_sdiff_add_card_inter (boundary G) D
      have hx := card_filter_add_card_filter_not (s := X) (fun b => a b ∈ D)
      have hy := card_filter_add_card_filter_not (s := D) (fun b => G.degree b = 2)
      unfold R
      unfold X at *
      omega
    -- First use all arcs ending in D, then those from D to its complement.
    let E := univ.filter fun e : V × V => G.Adj e.1 e.2
    let F := E.filter fun e => e.2 ∉ D
    let H := F.filter fun e => e.1 ∉ D
    have e1 : (univ : Finset V).card ≤ (E.filter fun e => e.2 ∈ D).card := by
      apply card_le_card_of_injOn (fun v => (v,d v))
      · intro b _
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, had b⟩, hd b⟩
      · exact fun _ _ _ _ h => congrArg Prod.fst h
    have e2 : (Dᶜ).card ≤ (F.filter fun e => e.1 ∈ D).card := by
      apply card_le_card_of_injOn (fun v => (d v,v))
      · intro b hb
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _, (had b).symm⟩, mem_compl.mp hb⟩, hd b⟩
      · exact fun _ _ _ _ h => congrArg Prod.snd h
    -- Each residual vertex supplies two more arcs, distinguished by tail degree.
    have e3 : R.card ≤ (H.filter fun e => G.degree e.1 = 2).card := by
      apply card_le_card_of_injOn (fun b => (a b,b))
      · intro b hb
        obtain ⟨hx, ho⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _, (hba b hx).symm⟩, (mem_sdiff.mp hx).2⟩, ho⟩, ha b hx⟩
      · exact fun _ _ _ _ h => congrArg Prod.snd h
    have e4 : R.card ≤ (H.filter fun e => ¬G.degree e.1 = 2).card := by
      apply card_le_card_of_injOn (fun b => (b,a b))
      · intro b hb
        obtain ⟨hx, ho⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _, hba b hx⟩, ho⟩, (mem_sdiff.mp hx).2⟩, (hX b hx).1⟩
      · exact fun _ _ _ _ h => congrArg Prod.fst h
    have hn := card_filter_add_card_filter_not (s := H) (fun e => G.degree e.1 = 2)
    have hf := card_filter_add_card_filter_not (s := F) (fun e => e.1 ∈ D)
    have he := card_filter_add_card_filter_not (s := E) (fun e => e.2 ∈ D)
    have heq : 2 * G.edgeFinset.card = E.card := G.two_mul_card_edgeFinset
    have hdle := card_le_univ D
    rw [card_univ] at e1
    rw [card_compl] at e2
    unfold H at *
    unfold F at *
    omega
  · haveI := not_nonempty_iff.mp hV
    have h := card_le_univ (boundary G)
    rw [Fintype.card_eq_zero] at h ⊢
    omega

theorem strong_every_set (hT : G.IsTree) (D : Finset V) (hD : Total G D) :
    2 * (boundary G).card + 2 ≤ 3 * D.card := by
  have := incidence_bound G D hD
  have := hT.card_edgeFinset
  omega

theorem strong (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    2 * (boundary G).card + 2 ≤ 3 * totalDominationNumber G := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h : Total G univ := by
    intro v
    obtain ⟨u, hu⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    exact ⟨u, mem_univ _, hu⟩
  have hex : {k | ∃ D : Finset V, Total G D ∧ D.card = k}.Nonempty :=
    ⟨_, univ, h, rfl⟩
  obtain ⟨D, hD, he⟩ := Nat.sInf_mem hex
  unfold totalDominationNumber
  rw [← he]
  exact strong_every_set G hT D hD

theorem wowii348 (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    2 * (boundary G).card ≤ 3 * totalDominationNumber G := by
  have := strong G hT hn
  omega
end Wow348
