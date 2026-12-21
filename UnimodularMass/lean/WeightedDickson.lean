import WeightedSeries
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {I : Fin n → Set ℤ} {w : Fin n → ℤ → ℝ} {a b : Vec r}

/-- Finite lower cover of any image in a well quasi ordered partial order. -/
theorem lowerCover {α β : Type} [PartialOrder β] [WellQuasiOrderedLE β]
    (S : Set α) (f : α → β) :
    ∃ T : Finset α, (∀ x ∈ T, x ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ T, f y ≤ f x := by
  classical
  let D := f '' S
  let M := {u | Minimal (· ∈ D) u}
  have ant : IsAntichain (· ≤ ·) M :=
    fun _ hu _ hv ne le => ne (le_antisymm le (hv.2 hu.1 le))
  have fin := WellQuasiOrderedLE.finite_of_isAntichain ant
  letI := fin.fintype
  choose g good eq using fun y : M => Set.mem_image _ _ _ |>.mp y.property.1
  refine ⟨univ.image g,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact good i
  obtain ⟨v,le,h⟩ := (Set.isPWO_of_wellQuasiOrderedLE D).exists_le_minimal
    (Set.mem_image_of_mem f hx)
  exact ⟨g ⟨v,h⟩,mem_image_of_mem _ (mem_univ _),(eq _).trans_le le⟩

theorem compress {f : ℤ → ℝ} {x y z : ℤ} (s : Site f (min x y) (max x y))
    (lo : min x y ≤ z) (hi : z ≤ max x y) : f x * f y ≤ f z * f (x+y-z) := by
  let L := max (min x y) (x+y-max x y)
  let g (a) := f a * f (x+y-a)
  have P := s.profile (x+y)
  have inc (a : ℤ) (h : L ≤ a) (u : a ≤ x+y-a) : g L ≤ g a := by
    induction a, h using Int.leInduction with
    | base => exact le_rfl
    | succ i h ih =>
      apply (ih (by omega)).trans
      have t := P.inc (i+1) (show L < i+1 by omega) (by omega)
      rw [add_sub_cancel_right] at t
      exact t
  have e : f x * f y = g L := by
    unfold g L
    rcases le_total x y with le|le
    · rw [show max (min x y) (x+y-max x y) = x by omega,show x+y-x = y by omega]
    rw [show max (min x y) (x+y-max x y) = y by omega,show x+y-y = x by omega,mul_comm]
  rw [e]
  rcases le_total z (x+y-z) with h|h
  · exact inc z (by unfold L; omega) h
  have t := inc (x+y-z) (by unfold L; omega) (by omega)
  unfold g at *
  rwa [sub_sub_cancel,mul_comm (f (x+y-z))] at t

theorem sitePositive (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    {x : Vec n} (hx : ∀ i, x i ∈ I i) : 0 < wt w x :=
  prod_pos fun i _ => (s i (x i) (x i) (by simpa using hx i)).pos _ le_rfl le_rfl

theorem termNN (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (y : Vec r) (x : Vec n) : 0 ≤ term A I w y x := by
  unfold term
  split
  · rename_i h; exact (sitePositive s h.1).le
  exact le_rfl

/-- Transfer of summability needs no matrix hypothesis. -/
theorem transferWeight (box : ∀ i, (I i).OrdConnected)
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (fin : Summable (term A I w a)) (ne : (points A I a).Nonempty) (b : Vec r) :
    Summable (term A I w b) := by
  classical
  obtain ⟨u,hu,eq⟩ := ne
  let d (x : Vec n) (i : Fin n) := ((x i-u i).toNat,(u i-x i).toNat)
  obtain ⟨T,sub,cover⟩ := lowerCover (points A I b) d
  let move (z x : Vec n) := u + (x-z)
  let g (z x : Vec n) := wt w z / wt w u * term A I w a (move z x)
  have pos := sitePositive s hu
  have nn (z) (hz : z ∈ T) (x) : 0 ≤ g z x :=
    mul_nonneg (div_nonneg (sitePositive s (sub z hz).1).le pos.le) (termNN s _ _)
  have sum : Summable (fun x => ∑ z ∈ T, g z x) := by
    apply summable_sum
    intro z _
    have inj : Function.Injective (move z) :=
      fun _ _ h => sub_left_inj.mp (add_left_cancel h)
    exact (fin.comp_injective inj).mul_left _
  apply sum.of_nonneg_of_le (termNN s _)
  intro x
  by_cases hx : x ∈ points A I b
  · obtain ⟨z,hz,h⟩ := cover x hx
    refine le_trans ?_ (single_le_sum (f := fun v => g v x) (fun v hv => nn v hv x) hz)
    have inI (i) : Set.Icc (min (x i) (u i)) (max (x i) (u i)) ⊆ I i :=
      by
        rcases le_total (x i) (u i) with h|h
        · rw [min_eq_left h,max_eq_right h]; exact (box i).out (hx.1 i) (hu i)
        rw [min_eq_right h,max_eq_left h]; exact (box i).out (hu i) (hx.1 i)
    have between (i) : min (x i) (u i) ≤ z i ∧ z i ≤ max (x i) (u i) := by
      have l := (h i).1
      have r := (h i).2
      simp only [d] at l r
      omega
    have my : move z x ∈ points A I a := by
      refine ⟨fun i => inI i ?_,?_⟩
      · have := between i
        simp only [move,Pi.add_apply,Pi.sub_apply,Set.mem_Icc]; omega
      rw [show move z x = u + (x-z) from rfl,mulVec_add,mulVec_sub,eq,hx.2,
        (sub _ hz).2,sub_self,add_zero]
    unfold g term
    rw [if_pos hx,if_pos my,div_mul_eq_mul_div,le_div_iff₀ pos]
    unfold wt
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod
    · intro i _
      have P := s i _ _ (inI i)
      exact mul_nonneg (P.pos _ (by omega) (by omega)).le (P.pos _ (by omega) (by omega)).le
    intro i _
    rw [show move z x i = x i + u i - z i by simp only [move,Pi.add_apply,Pi.sub_apply]; omega]
    exact compress (s i _ _ (inI i)) (between i).1 (between i).2
  rw [term,if_neg hx]
  exact sum_nonneg fun z hz => nn z hz x

/-- The input hypotheses alone imply finiteness even on unobserved demands. -/
theorem intervalJensen (tu : A.IsTotallyUnimodular) (box : ∀ i, (I i).OrdConnected)
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ne : ∀ y, 0 < p y → (points A I y).Nonempty ∧ Summable (term A I w y)) :
    ∃ Z : Vec r → ℝ, (∀ y, HasSum (term A I w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v →
        exp v ≤ (2*√constant)^(liftA A).rank * Z b := by
  have ex : ∃ y, 0 < p y := by
    by_contra! neg
    have h : p = 0 := funext fun y => le_antisymm (neg y) (pos y)
    have e := norm.tsum_eq
    simp [h] at e
  obtain ⟨a,ha⟩ := ex
  have sm := transferWeight box s (ne a ha).2 (ne a ha).1
  refine ⟨fun y => ∑' x, term A I w y x,fun y => (sm y).hasSum,
    weightedSeries tu box s p pos norm b mean _ (sm b).hasSum (fun y hy => ⟨?_,(sm y).hasSum⟩)⟩
  obtain ⟨x,hx⟩ := (ne _ hy).1
  refine lt_of_lt_of_le ?_ ((sm y).le_tsum x (fun i _ => termNN s _ _))
  rw [term,if_pos hx]
  exact sitePositive s hx.1
end Mass.Counting
