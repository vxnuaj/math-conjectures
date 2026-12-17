/-
# ChainLemma.lean — Stage 3 / K25

This is the exact, reusable core of the historical chain argument.  It
proves only that arcs used by exactly two of three simple directed paths
form a strict total order under directed precedence.  It does not assert
the open chain-riding application K26.
-/
import Msverify.K3.Core.DistinctThinExits

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}

/-- Arc `a` precedes arc `b` when the head of `a` can reach the tail of
`b`.  Reflexive vertex reachability correctly includes consecutive arcs. -/
def ArcPrecedes (tail head : A → V) (a b : A) : Prop :=
  CanReach tail head (head a) (tail b)

/-- Along a chained arc list, the head of the first arc reaches the tail of
every later arc. -/
theorem arcPrecedes_first_of_mem_tail
    (first : A) (rest : List A)
    (hchain :
      (first :: rest).IsChain fun a b => head a = tail b)
    {b : A} (hb : b ∈ rest) :
    ArcPrecedes tail head first b := by
  induction rest generalizing first with
  | nil =>
      simp at hb
  | cons second more ih =>
      have hrel : head first = tail second := hchain.rel
      rcases List.mem_cons.mp hb with hsecond | hmore
      · subst b
        unfold ArcPrecedes
        rw [hrel]
        exact Relation.ReflTransGen.refl
      · have hrec :=
          ih second hchain.tail hmore
        have hstep :
            ArcAdj tail head (head first) (head second) := by
          exact ⟨second, hrel.symm, rfl⟩
        exact hrec.head hstep

/-- Any two distinct members of a directed arc chain are comparable by
directed precedence. -/
theorem arcPrecedes_comparable_of_chain
    (arcs : List A)
    (hchain : arcs.IsChain fun a b => head a = tail b)
    {a b : A} (ha : a ∈ arcs) (hb : b ∈ arcs)
    (hne : a ≠ b) :
    ArcPrecedes tail head a b ∨ ArcPrecedes tail head b a := by
  induction arcs with
  | nil =>
      simp at ha
  | cons first rest ih =>
      rcases List.mem_cons.mp ha with hfirstA | haRest
      · subst a
        rcases List.mem_cons.mp hb with hfirstB | hbRest
        · subst b
          exact (hne rfl).elim
        · exact Or.inl
            (arcPrecedes_first_of_mem_tail
              first rest hchain hbRest)
      · rcases List.mem_cons.mp hb with hfirstB | hbRest
        · subst b
          exact Or.inr
            (arcPrecedes_first_of_mem_tail
              first rest hchain haRest)
        · exact ih hchain.tail haRest hbRest

/-- Path specialization of chain comparability. -/
theorem DirectedPath.arcPrecedes_comparable
    {s t : V}
    (P : DirectedPath tail head s t)
    {a b : A} (ha : a ∈ P.arcs) (hb : b ∈ P.arcs)
    (hne : a ≠ b) :
    ArcPrecedes tail head a b ∨ ArcPrecedes tail head b a :=
  arcPrecedes_comparable_of_chain P.arcs P.chain ha hb hne

/-- A topological rank is weakly increasing along reflexive directed
reachability. -/
theorem rank_le_of_canReach
    (rank : V → ℕ)
    (hrank : ∀ a, rank (tail a) < rank (head a))
    {u v : V}
    (hreach : CanReach tail head u v) :
    rank u ≤ rank v := by
  induction hreach with
  | refl =>
      exact le_rfl
  | tail hreach hstep ih =>
      obtain ⟨a, htail, hhead⟩ := hstep
      have ha := hrank a
      rw [htail, hhead] at ha
      omega

/-- Directed arc precedence is irreflexive in a ranked DAG. -/
theorem arcPrecedes_irrefl
    (hdag : IsRankedDAG tail head) :
    ∀ a, ¬ArcPrecedes tail head a a := by
  obtain ⟨rank, hrank⟩ := hdag
  intro a haa
  have hback :
      rank (head a) ≤ rank (tail a) :=
    rank_le_of_canReach rank hrank haa
  have hforward := hrank a
  omega

/-- Directed arc precedence is transitive: the intervening arc supplies
the step from its tail to its head. -/
theorem arcPrecedes_trans :
    ∀ a b c,
      ArcPrecedes tail head a b →
      ArcPrecedes tail head b c →
      ArcPrecedes tail head a c := by
  intro a b c hab hbc
  have hstep :
      ArcAdj tail head (tail b) (head b) :=
    ⟨b, rfl, rfl⟩
  exact hab.trans (hbc.head hstep)

/-- Aggregate multiplicity of three unit paths. -/
def threePathMultiplicity
    {s₁ t₁ s₂ t₂ s₃ t₃ : V}
    (P₁ : DirectedPath tail head s₁ t₁)
    (P₂ : DirectedPath tail head s₂ t₂)
    (P₃ : DirectedPath tail head s₃ t₃)
    (a : A) : ℤ :=
  P₁.flow a + P₂.flow a + P₃.flow a

/-- Two arcs of multiplicity two share at least one of the three paths. -/
theorem loadTwo_arcs_share_path
    {s₁ t₁ s₂ t₂ s₃ t₃ : V}
    (P₁ : DirectedPath tail head s₁ t₁)
    (P₂ : DirectedPath tail head s₂ t₂)
    (P₃ : DirectedPath tail head s₃ t₃)
    {a b : A}
    (ha : threePathMultiplicity P₁ P₂ P₃ a = 2)
    (hb : threePathMultiplicity P₁ P₂ P₃ b = 2) :
    (P₁.flow a = 1 ∧ P₁.flow b = 1) ∨
    (P₂.flow a = 1 ∧ P₂.flow b = 1) ∨
    (P₃.flow a = 1 ∧ P₃.flow b = 1) := by
  rcases P₁.flow_eq_zero_or_one a with h1a | h1a <;>
    rcases P₂.flow_eq_zero_or_one a with h2a | h2a <;>
    rcases P₃.flow_eq_zero_or_one a with h3a | h3a <;>
    rcases P₁.flow_eq_zero_or_one b with h1b | h1b <;>
    rcases P₂.flow_eq_zero_or_one b with h2b | h2b <;>
    rcases P₃.flow_eq_zero_or_one b with h3b | h3b <;>
    simp_all [threePathMultiplicity] <;> omega

/-- Load-two arcs are pairwise comparable in the exact reachability
relation used by the paper. -/
theorem loadTwo_arcs_comparable
    {s₁ t₁ s₂ t₂ s₃ t₃ : V}
    (P₁ : DirectedPath tail head s₁ t₁)
    (P₂ : DirectedPath tail head s₂ t₂)
    (P₃ : DirectedPath tail head s₃ t₃)
    {a b : A}
    (ha : threePathMultiplicity P₁ P₂ P₃ a = 2)
    (hb : threePathMultiplicity P₁ P₂ P₃ b = 2)
    (hne : a ≠ b) :
    ArcPrecedes tail head a b ∨ ArcPrecedes tail head b a := by
  rcases loadTwo_arcs_share_path P₁ P₂ P₃ ha hb with
      h₁ | h₂ | h₃
  · exact P₁.arcPrecedes_comparable
      ((P₁.flow_eq_one_iff_mem a).mp h₁.1)
      ((P₁.flow_eq_one_iff_mem b).mp h₁.2) hne
  · exact P₂.arcPrecedes_comparable
      ((P₂.flow_eq_one_iff_mem a).mp h₂.1)
      ((P₂.flow_eq_one_iff_mem b).mp h₂.2) hne
  · exact P₃.arcPrecedes_comparable
      ((P₃.flow_eq_one_iff_mem a).mp h₃.1)
      ((P₃.flow_eq_one_iff_mem b).mp h₃.2) hne

/-- **K25 / CH.**  The reachability relation is a strict total order on
the arcs of multiplicity two: irreflexive, transitive, and total on
distinct load-two arcs. -/
theorem loadTwo_arcs_form_strictTotalOrder
    (hdag : IsRankedDAG tail head)
    {s₁ t₁ s₂ t₂ s₃ t₃ : V}
    (P₁ : DirectedPath tail head s₁ t₁)
    (P₂ : DirectedPath tail head s₂ t₂)
    (P₃ : DirectedPath tail head s₃ t₃) :
    (∀ a, ¬ArcPrecedes tail head a a) ∧
    (∀ a b c,
      ArcPrecedes tail head a b →
      ArcPrecedes tail head b c →
      ArcPrecedes tail head a c) ∧
    (∀ a b,
      threePathMultiplicity P₁ P₂ P₃ a = 2 →
      threePathMultiplicity P₁ P₂ P₃ b = 2 →
      a ≠ b →
      ArcPrecedes tail head a b ∨
        ArcPrecedes tail head b a) := by
  exact ⟨arcPrecedes_irrefl hdag, arcPrecedes_trans,
    fun _ _ => loadTwo_arcs_comparable P₁ P₂ P₃⟩

end Msverify
