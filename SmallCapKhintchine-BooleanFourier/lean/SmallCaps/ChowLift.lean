import SmallCaps.ChowStep

noncomputable section
namespace SmallCaps.Chow
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {i : Fin n} {p q c L ρ : ℝ} {w : Fin n → ℤ} {g : Cube n → ℝ}

theorem almost (ho : Odd m) (hf : bounded f) (he : 0 < ε) :
    ∃ w : Fin n → ℤ, ∀ i : Fin n,
      |coeff (gate m w) (i.castAdd m)-coeff f i| ≤ u m + ε := by
  let F := fun w => cell m w (coeff f)
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := exists_lt_of_csInf_lt (Set.range_nonempty F)
    (lt_add_of_pos_right _ he)
  have hb : BddBelow (Set.range F) := ⟨0,by rintro _ ⟨w,rfl⟩;exact lift_lower hf m w⟩
  refine ⟨w,fun i => ?_⟩
  have hz (j : ℤ) (hj : j=1 ∨ j= -1) :
      cell m w (coeff f) < cell m w (coeff f) +
        2*j*(coeff (gate m w) (i.castAdd m)-coeff f i) + 2*u m + ε :=
    hw.trans_le (add_le_add (le_trans (csInf_le hb ⟨_,rfl⟩) (move_price ho w i hj _)) le_rfl)
  have hh := hz 1 (Or.inl rfl)
  have hu := hz (-1) (Or.inr rfl)
  norm_num only [Int.cast_neg,Int.cast_one] at hh hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem finite_gates (n m : ℕ) : (Set.range (gate (n:=n) m)).Finite := by
  let lift := fun (g : Cube (n+m) → Bool) (x : Cube (n+m)) => if g x then (1:ℝ) else -1
  apply (Set.finite_range lift).subset
  rintro _ ⟨w,rfl⟩
  refine ⟨fun x => decide (0 ≤ lin (weights m w) x),?_⟩
  funext x
  simp [lift,gate,sg]

theorem grid_lift (ho : Odd m) (hf : bounded f) :
    ∃ w : Fin n → ℤ, (∀ x, lin (weights m w) x ≠ 0) ∧
    (∀ i : Fin n, |coeff (gate m w) (i.castAdd m)-coeff f i| ≤ u m) ∧
    (∀ i : Fin m, |coeff (gate m w) (i.natAdd n)| ≤ 1/√(m:ℝ)) := by
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ g ∈ Set.range (gate (n:=n) m),
      ∀ i : Fin n, |coeff g (i.castAdd m)-coeff f i| ≤ u m + δ →
        |coeff g (i.castAdd m)-coeff f i| ≤ u m := by
    rw [eventually_all_finite (finite_gates _ _)]
    intro g _
    rw [eventually_all]
    intro i
    rcases le_or_gt |coeff g (i.castAdd m)-coeff f i| (u m) with h|h
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(gt_mem_nhds (sub_pos.mpr h)).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with δ hd
    exact fun hx => (not_lt.mpr hx (by linarith)).elim
  obtain ⟨δ,hδ,hd⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and h).exists
  obtain ⟨w,hw⟩ := almost ho hf hδ
  exact ⟨w,no_tie ho w,fun i => hd _ ⟨w,rfl⟩ i (hw i),tail_coord m w⟩

theorem reflected (d : Vec n) (f : Cube n → ℝ) (i : Fin n) :
    coeff (f ∘ reflect d) i = sg (d i)*coeff f i := by
  have ht (x : Cube n) : (f ∘ reflect d) x*X x i =
      sg (d i)*(f (reflect d x)*X (reflect d x) i) := by
    rw [X_reflect,Function.comp_apply]
    unfold sg
    split <;> ring
  rw [coeff]
  simp_rw [ht,E_mul]
  rw [E,Equiv.sum_comp (reflect d) (fun x => f x*X x i)]
  rfl

theorem orient (hn : ∀ x, lin d x ≠ 0) :
    ∃ g : Cube n → ℝ, Good g ∧
    ∀ i, |coeff g i| = |coeff (fun x => sg (lin d x)) i| := by
  let f := fun x => sg (lin d x)
  let a : Vec n := fun i => |d i|
  have he (x : Cube n) : lin d (reflect d x)=lin a x := by
    simp [X_reflect,a,lin,← mul_assoc,mul_comm (d _) (sg _),sg_mul]
  refine ⟨f ∘ reflect d,?_,fun i => ?_⟩
  · rw [show f ∘ reflect d=(fun x => sg (lin a x)) by funext x; simp [f,he]]
    exact good_threshold (fun _ => abs_nonneg _) fun x => by rw [← he];exact hn _
  rw [reflected,abs_mul,show |sg (d i)| =1 by unfold sg; split <;> norm_num,one_mul]

theorem head_error (ho : Odd m) : u m ≤ 1/√(m:ℝ) := by
  rw [le_div_iff₀ (sqrt_pos_of_pos (Nat.cast_pos.mpr ho.pos)),mul_comm]
  exact (M_antitone_odd (by decide : Odd 1) ho ho.pos).trans (by norm_num [M,u])

theorem lift_good (ho : Odd m) (hf : bounded f) :
    ∃ g : Cube (n+m) → ℝ, Good g ∧
    (∀ i : Fin n, abs (|coeff g (i.castAdd m)| - |coeff f i|) ≤ u m) ∧
    (∀ i : Fin m, |coeff g (i.natAdd n)| ≤ 1/√(m:ℝ)) := by
  obtain ⟨w,hn,h₁,h₂⟩ := grid_lift ho hf
  obtain ⟨g,hg,he⟩ := orient hn
  refine ⟨g,hg,fun i => ?_,fun i => ?_⟩
  · rw [he]
    exact (abs_abs_sub_abs_le _ _).trans (h₁ i)
  rw [he]
  exact h₂ i

end SmallCaps.Chow

