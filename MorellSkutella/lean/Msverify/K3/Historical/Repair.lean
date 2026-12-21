/- H19, including the termination argument and the transshipment step.
No compatibility of path labels is assumed or obtained. -/
import Msverify.K3.Historical.Proofs

namespace Msverify.K3.Historical.H19

variable {C A : Type*} [Fintype C] [DecidableEq A]
variable (base : C → ℤ) (exit : C → Finset A)

def Rule (raised : Finset A) (a : A) : Prop :=
  ∃ c, 0 < deficit base exit raised c ∧ a ∈ exit c \ raised

def potential (raised : Finset A) : ℕ :=
  ∑ c, (deficit base exit raised c).toNat

omit [Fintype C] in
theorem invariant (count : ∀ c, 0 < base c → base c ≤ (exit c).card)
    (raised : Finset A) (c : C) (hc : 0 < deficit base exit raised c) :
    deficit base exit raised c ≤ (exit c \ raised).card := by
  unfold deficit at hc ⊢
  have h := Finset.card_sdiff_add_card_inter (exit c) raised
  have h' := count c (by omega)
  omega

omit [Fintype C] in
theorem progress (count : ∀ c, 0 < base c → base c ≤ (exit c).card)
    (raised : Finset A) (c : C) (hc : 0 < deficit base exit raised c) :
    ∃ a, Rule base exit raised a := by
  have h := invariant base exit count raised c hc
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (exit c \ raised).card by omega)
  exact ⟨a,c,hc,ha⟩

theorem decreases {raised : Finset A} {a : A} (h : Rule base exit raised a) :
    potential base exit (insert a raised) < potential base exit raised := by
  obtain ⟨c,hc,ha⟩ := h
  obtain ⟨he,hr⟩ := Finset.mem_sdiff.mp ha
  apply Finset.sum_lt_sum
  · intro d _
    by_cases hd : a ∈ exit d
    · rw [deficit_insert base exit raised d a hd hr]
      omega
    · simp [deficit, hd]
  · exact ⟨c, Finset.mem_univ c, by rw [deficit_insert base exit raised c a he hr]; omega⟩

/-- Finite terminal sets of raises, without requiring a choice of cut order. -/
inductive Run : Finset A → Finset A → Prop
  | stop {s} (closed : ∀ c, deficit base exit s c ≤ 0) : Run s s
  | step {s t a} (legal : Rule base exit s a) (later : Run (insert a s) t) : Run s t

theorem finish (count : ∀ c, 0 < base c → base c ≤ (exit c).card)
    (s : Finset A) :
    ∃ t, Run base exit s t ∧ ∀ c, deficit base exit t c ≤ 0 := by
  generalize hh : potential base exit s = m
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
  by_cases h : ∀ c, deficit base exit s c ≤ 0
  · exact ⟨s,.stop h,h⟩
  push Not at h
  obtain ⟨c,hc⟩ := h
  obtain ⟨a,ha⟩ := progress base exit count s c hc
  obtain ⟨t,ht,hclose⟩ := ih _ ((decreases base exit ha).trans_eq hh) (insert a s) rfl
  exact ⟨t,.step ha ht,hclose⟩

variable {V : Type*} [Fintype A] [Fintype V] [DecidableEq V]
variable (tail head : A → V) (b : V → ℤ) (lo hi : A → ℤ) (E : Finset A)

def initial (S : Finset V) : ℤ :=
  (∑ v ∈ S, b v) - ((∑ a ∈ outCut tail head S, hi a) - ∑ a ∈ inCut tail head S, lo a)

def exits (S : Finset V) := outCut tail head S ∩ E

def upper (t : Finset A) (a : A) := hi a + if a ∈ E ∩ t then (1:ℤ) else 0

omit [Fintype V] in
theorem sum_upper (t : Finset A) (S : Finset V) :
    (∑ a ∈ outCut tail head S, upper hi E t a) =
      (∑ a ∈ outCut tail head S, hi a) + ((exits tail head E S ∩ t).card : ℤ) := by
  unfold upper exits
  rw [Finset.sum_add_distrib, Finset.inter_assoc, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter]
  simp

theorem repaired (hb : (∑ v, b v) = 0) (hbox : ∀ a, lo a ≤ hi a)
    (count : ∀ S, 0 < initial tail head b lo hi S →
      initial tail head b lo hi S ≤ (exits tail head E S).card) :
    ∃ t, Run (initial tail head b lo hi) (exits tail head E) ∅ t ∧
      ∃ f : A → ℤ, (∀ a, lo a ≤ f a ∧ f a ≤ upper hi E t a) ∧
        ∀ v, div tail head f v = b v := by
  obtain ⟨t,ht,hc⟩ := finish _ _ count ∅
  refine ⟨t,ht,boundedTransshipment_of_cut tail head ?_ hb ?_⟩
  · intro a
    unfold upper
    split <;> linarith [hbox a]
  · intro S
    rw [sum_upper]
    have h := hc S
    unfold deficit initial at h
    omega

end Msverify.K3.Historical.H19
