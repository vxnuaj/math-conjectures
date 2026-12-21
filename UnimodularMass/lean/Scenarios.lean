import TableTransport
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {α : Type} [DecidableEq α] {n r : ℕ} {A : Mat r n}
  {T : Finset α} {μ : α → ℝ} {a d : α → Vec n} {b : α → Vec r}
  {l u : Vec n} {c : Vec r}

def scenarios (A : Mat r n) (T : Finset α) (a d : α → Vec n) (b : α → Vec r) :=
  T.biUnion fun t => (fiber A (Icc (a t) (d t)) (b t)).image (Prod.mk t)

theorem inScenarios {x : α × Vec n} :
    x ∈ scenarios A T a d b ↔ x.1 ∈ T ∧ x.2 ∈ fiber A (Icc (a x.1) (d x.1)) (b x.1) := by
  rcases x with ⟨t,z⟩
  simp [scenarios]

theorem scenarioSum (w : Fin n → ℤ → ℝ) (t : α) (ht : t ∈ T) :
    push (scenarios A T a d b) (wt w ∘ Prod.snd) Prod.fst t =
      count A (a t) (d t) w (b t) := by
  have e : ((scenarios A T a d b).filter fun x => x.1 = t) =
      (fiber A (Icc (a t) (d t)) (b t)).image (Prod.mk t) := by
    ext ⟨s,y⟩
    simp only [mem_filter,inScenarios,mem_image,Prod.mk.injEq]
    by_cases z : s = t
    · subst s; simp [ht]
    · simp [z,Ne.symm z]
  rw [push,e,sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).2)]
  rfl

theorem scenarioSub (ne : ∀ t ∈ T, (fiber A (Icc (a t) (d t)) (b t)).Nonempty) :
    T ⊆ (scenarios A T a d b).image Prod.fst := by
  intro t ht
  obtain ⟨x,hx⟩ := ne t ht
  exact mem_image.mpr ⟨(t,x),inScenarios.mpr ⟨ht,hx⟩,rfl⟩

theorem scenarioBox (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) {p : α × Vec n → ℝ}
    (hp : Block.Valid (scenarios A T a d b) p Prod.fst μ) :
    expected (scenarios A T a d b) p Prod.snd ∈ boxFiber A l u c := by
  let B := scenarios A T a d b
  have e (y : α → Vec n) (i) :
      expected T μ y i = ∑ x ∈ B, p x * (y x.1 i : ℝ) :=
    sumLaw hp.law hm hp.demand (fun t => (y t i:ℝ))
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
  · rw [← hl,e]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (Int.cast_le.mpr
      ((mem_Icc.mp (mem_filter.mp (inScenarios.mp hx).2).1).1 i)) (hp.law.nn x)
  · rw [← hu,e]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (Int.cast_le.mpr
      ((mem_Icc.mp (mem_filter.mp (inScenarios.mp hx).2).1).2 i)) (hp.law.nn x)
  change liftA A *ᵥ expected B p Prod.snd = liftV c
  rw [← hb]
  ext j
  have t (x : α × Vec n) (hx : x ∈ B) : (b x.1 j : ℝ) =
      ∑ i, liftA A j i * (x.2 i : ℝ) := by
    rw [← (mem_filter.mp (inScenarios.mp hx).2).2]
    simp [liftA,mulVec,dotProduct]
  rw [show expected T μ b j = ∑ x ∈ B, p x * (b x.1 j:ℝ) from
    sumLaw hp.law hm hp.demand (fun y => (b y j:ℝ))]
  rw [sum_congr rfl (fun x hx => congrArg (p x * ·) (t x hx))]
  simp only [expected,mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq α] in
theorem scenarioLimits (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    {lo hi : Vec n} (wide : ∀ t ∈ T, lo ≤ a t ∧ d t ≤ hi) :
    lo ≤ l ∧ u ≤ hi := by
  constructor
  · intro i
    apply (Int.cast_le (R := ℝ)).mp
    change (lo i:ℝ) ≤ liftV l i
    rw [← hl]
    have m := sum_le_sum (s := T) (fun t ht =>
      mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((wide t ht).1 i) : (lo i:ℝ) ≤ a t i)
        (hm.nn t))
    rw [← sum_mul,hm.norm,one_mul] at m
    exact m
  intro i
  apply (Int.cast_le (R := ℝ)).mp
  change liftV u i ≤ (hi i:ℝ)
  rw [← hu]
  have m := sum_le_sum (s := T) (fun t ht =>
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((wide t ht).2 i) : (d t i:ℝ) ≤ hi i)
      (hm.nn t))
  rw [← sum_mul,hm.norm,one_mul] at m
  exact m
end Mass.Tables
