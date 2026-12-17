import Msverify.K3.Independent.FiniteGame

namespace Msverify.K3.Game

open Finset

abbrev State (k n : ℕ) := Finset (Fin k → Fin n)

variable {k n : ℕ} (d : Fin k → ℕ) (R : ℕ)

def next (S : State k n) (E : Finset (Fin n)) : State k n :=
  univ.filter fun g => ∃ f ∈ S, |weight d E f - (E.card : ℤ)| < (R : ℤ) ∧
    ∀ i, f i = g i ∨ f i ∈ E ∧ g i ∈ E

def possible : List (Finset (Fin n)) → State k n
  | [] => univ
  | E::L => next d R (possible L) E

theorem possible_iff {L : List (Finset (Fin n))} {g : Fin k → Fin n} :
    g ∈ possible d R L ↔ Run d R L g := by
  induction L generalizing g with
  | nil => exact ⟨fun _ => .free _,fun _ => mem_univ _⟩
  | cons E L ih =>
    rw [possible,next,mem_filter]
    constructor
    · rintro ⟨_,f,hf,h,m⟩
      exact .step (ih.mp hf) h m
    intro h
    cases h with
    | step prior fit move => exact ⟨mem_univ _,_,ih.mpr prior,fit,move⟩

def expand (T : Finset (State k n)) : Finset (State k n) :=
  T ∪ T.biUnion fun S => univ.image (next d R S)

def reach (n : ℕ) : ℕ → Finset (State k n)
  | 0 => {univ}
  | m+1 => expand d R (reach n m)

theorem reachable (S : State k n) (m : ℕ) :
    S ∈ reach d R n m ↔
      ∃ L : List (Finset (Fin n)), L.length ≤ m ∧ possible d R L = S := by
  induction m generalizing S with
  | zero =>
    simp [reach,possible,eq_comm]
  | succ m ih =>
    simp only [reach,expand,mem_union,mem_biUnion,mem_image,mem_univ,true_and]
    constructor
    · rintro (old|⟨T,ht,E,rfl⟩)
      · obtain ⟨L,hL,hs⟩ := (ih S).mp old
        exact ⟨L,hL.step,hs⟩
      obtain ⟨L,hL,rfl⟩ := (ih T).mp ht
      exact ⟨E::L,Nat.succ_le_succ hL,rfl⟩
    rintro ⟨L,hL,rfl⟩
    cases L with
    | nil => exact Or.inl ((ih _).mpr ⟨[],Nat.zero_le _,rfl⟩)
    | cons E L => exact Or.inr ⟨_,(ih _).mpr ⟨L,Nat.le_of_succ_le_succ hL,rfl⟩,E,rfl⟩

theorem grows (n m : ℕ) :
    reach d R n (m+1) = reach d R n m ∨ m+1 ≤ (reach d R n m).card := by
  induction m with
  | zero => right; simp [reach]
  | succ m ih =>
    rcases ih with he|hl
    · left
      exact congrArg (expand d R) he
    by_cases h : reach d R n (m+1) = reach d R n m
    · left; exact congrArg (expand d R) h
    have hs : reach d R n m ⊆ reach d R n (m+1) := subset_union_left
    have ht := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm h⟩)
    right
    omega

def limit (k n : ℕ) : ℕ := 2^(n^k)

theorem closed (n : ℕ) : expand d R (reach d R n (limit k n)) = reach d R n (limit k n) := by
  rcases grows d R n (limit k n) with h|h
  · exact h
  have bound : (reach d R n (limit k n)).card ≤ limit k n := by
    have hl := card_le_univ (reach d R n (limit k n))
    simpa [limit,State,Fintype.card_finset,Fintype.card_fun] using hl
  omega

theorem included (L : List (Finset (Fin n))) :
    possible d R L ∈ reach d R n (limit k n) := by
  induction L with
  | nil => exact (reachable d R _ _).mpr ⟨[],Nat.zero_le _,rfl⟩
  | cons E L ih =>
    rw [← closed]
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,ih,mem_image.mpr ⟨E,mem_univ _,rfl⟩⟩)

/-- A finite Boolean, with an explicit state bound independent of graph size. -/
def test (t : Fin n → Fin k) (d : Fin k → ℕ) (R : ℕ) : Bool :=
  decide (∀ S ∈ reach d R n (limit k n), ∃ f ∈ S, ∀ i, t (f i) = i)

theorem test_iff (t : Fin n → Fin k) : test t d R = true ↔ Wins t d R := by
  rw [test, decide_eq_true_eq]
  constructor
  · intro h L
    obtain ⟨f,hf,ht⟩ := h _ (included d R L)
    exact ⟨f,ht,(possible_iff d R).mp hf⟩
  intro h S hs
  obtain ⟨L,_,rfl⟩ := (reachable d R _ _).mp hs
  obtain ⟨f,ht,hf⟩ := h L
  exact ⟨f,(possible_iff d R).mpr hf,ht⟩

theorem cutoff (t : Fin n → Fin k) :
    Wins t d R ↔ ∀ L : List (Finset (Fin n)), L.length ≤ limit k n →
      ∃ f, (∀ i, t (f i) = i) ∧ Run d R L f := by
  refine ⟨fun h L _ => h L,fun h L => ?_⟩
  obtain ⟨M,hm,he⟩ := (reachable d R _ _).mp (included d R L)
  obtain ⟨f,ht,hf⟩ := h M hm
  exact ⟨f,ht,(possible_iff d R).mp (he ▸ (possible_iff d R).mpr hf)⟩


/-- Every demand vector has a labeling of exactly its total number of slots. -/
theorem labeling (d : Fin k → ℕ) : ∃ t : Fin (∑ i, d i) → Fin k, Copies t d := by
  let S := Σ i : Fin k, Fin (d i)
  have size : Fintype.card S = ∑ i, d i := by simp [S,Fintype.card_sigma]
  let e := Fintype.equivFinOfCardEq size
  let t := fun a => (e.symm a).1
  refine ⟨t,fun i => ?_⟩
  let f := fun j : Fin (d i) => e ⟨i,j⟩
  have inj : Function.Injective f := by
    intro j l he
    have h : (⟨i,j⟩ : S) = ⟨i,l⟩ := e.injective he
    simpa using h
  have eq : (univ.filter fun a => t a = i) = univ.image f := by
    ext a
    simp only [mem_filter,mem_image,mem_univ,true_and,t,f]
    constructor
    · intro h
      have ex : ∀ s : S, s.1 = i → ∃ j, (⟨i,j⟩ : S) = s := by
        rintro ⟨x,y⟩ hx
        change x = i at hx
        subst x
        exact ⟨y,rfl⟩
      obtain ⟨j,hj⟩ := ex (e.symm a) h
      exact ⟨j,by rw [hj,Equiv.apply_symm_apply]⟩
    rintro ⟨j,rfl⟩
    rw [Equiv.symm_apply_apply]
  rw [eq,card_image_of_injective _ inj,card_fin]

/-- A version requiring only the integer demands and radius as input.
Enumeration of all labelings is dispensable by the fixed-label theorem. -/
def checkVector (d : Fin k → ℕ) (R : ℕ) : Bool :=
  decide (∃ t : Fin (∑ i, d i) → Fin k,
    (∀ i, (univ.filter fun a => t a = i).card = d i) ∧ test t d R = true)

theorem vector_iff (d : Fin k → ℕ) (R : ℕ) :
    checkVector d R = true ↔
      ∃ t : Fin (∑ i, d i) → Fin k, Copies t d ∧ Wins t d R := by
  simp only [checkVector,decide_eq_true_eq,test_iff,Copies]


/-- With one slot and one token, both events have zero error.
Requiring strict error below zero must therefore reject a nonempty list. -/
theorem one_slot : checkVector (fun _ : Fin 1 => 1) 1 = true ∧
    checkVector (fun _ : Fin 1 => 1) 0 = false := by
  decide +kernel

end Msverify.K3.Game
