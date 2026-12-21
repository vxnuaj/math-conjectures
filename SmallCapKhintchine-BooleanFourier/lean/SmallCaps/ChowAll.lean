import SmallCaps.ChowLift

noncomputable section
namespace SmallCaps.Chow
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {i : Fin n} {p q c L ρ : ℝ} {w : Fin n → ℤ} {g : Cube n → ℝ}

theorem large_odd (he : 0 < ε) : ∃ m : ℕ, Odd m ∧ 1/√(m:ℝ) ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((1/ε)^2)
  refine ⟨2*k+1,⟨_,rfl⟩,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ he]
  apply le_sqrt_of_sq_le
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem scale_coeff (c : ℝ) (f : Cube n → ℝ) (i : Fin n) :
    coeff (fun x => c*f x) i=c*coeff f i := by
  simp only [coeff,mul_assoc,E_mul]

theorem shrink_lift (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hd : 0 < δ) (hu : δ ≤ 1) (ho : Odd m) (hm : 1/√(m:ℝ) ≤ min δ (δ*θ)) :
    ∃ g : Cube (n+m) → ℝ, Good g ∧ cap (coeff g) θ ∧ W f ≤ W g + n*(4*δ) := by
  have hb : bounded (fun x => (1-δ)*f x) := by
    intro x
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_one₀ (by linarith) (abs_nonneg _) (hf x)
  obtain ⟨g,hg,hh,hl⟩ := lift_good ho hb
  have hs (i : Fin n) := abs_le.mp ((hh i).trans ((head_error ho).trans hm))
  simp only [scale_coeff,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)] at hs
  refine ⟨g,hg,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      have hh := (hs i).2.trans (min_le_right _ _)
      nlinarith [mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr hu)]
    | right i =>
      exact (hl i).trans (hm.trans ((min_le_right _ _).trans
        (mul_le_of_le_one_left ht.le hu)))
  have h (i : Fin n) : (coeff f i)^2 ≤ (coeff g (i.castAdd m))^2 + 4*δ := by
    have hl := (neg_le_neg (min_le_left δ (δ*θ))).trans (hs i).1
    have hh : |coeff f i|-|coeff g (i.castAdd m)| ≤ 2*δ := by
      nlinarith [mul_le_of_le_one_right hd.le (Large.cap_one hf i)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (coeff f i)),
      mul_le_of_le_one_right hd.le (Large.cap_one hf i),
      sq_nonneg (|coeff f i|-|coeff g (i.castAdd m)|),sq_abs (coeff f i),
      sq_abs (coeff g (i.castAdd m))]
  rw [W,W,normSq,normSq,Fin.sum_univ_add (fun i => coeff g i ^ 2)]
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

theorem good_approx (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hv : v < W f) : ∃ z ∈ GoodSet θ, v < z := by
  let δ := min 1 ((W f-v)/(4*((n:ℝ)+1)))
  have hd : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  obtain ⟨m,ho,hm⟩ := large_odd (lt_min hd (mul_pos hd ht))
  obtain ⟨g,hg,he,hw⟩ := shrink_lift ht hf hc hd (min_le_left _ _) ho hm
  refine ⟨_,⟨_,g,hg,he,rfl⟩,?_⟩
  have hh : δ ≤ (W f-v)/(4*((n:ℝ)+1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hh
  linarith

theorem all_upper (ht : 0 < θ) {S : Set ℝ} (hl : GoodSet θ ⊆ S) (hr : S ⊆ RelaxSet θ) :
    upperBounds S = upperBounds (RelaxSet θ) := by
  refine Set.Subset.antisymm ?_ (fun _ h _ hx => h (hr hx))
  rintro v h _ ⟨n,f,hf,hc,rfl⟩
  by_contra! hv
  obtain ⟨y,hy,hh⟩ := good_approx ht hf hc hv
  exact hh.not_ge (h (hl hy))

theorem all_lub (ht : 0 < θ) :
    ∃ z, ∀ S : Set ℝ, GoodSet θ ⊆ S → S ⊆ RelaxSet θ → IsLUB S z := by
  have hu : BddAbove (RelaxSet θ) := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,f,hf,hc,rfl⟩
    exact projected hf
  have hn : (RelaxSet θ).Nonempty :=
    ⟨_,0,fun _ => 0,by simp [bounded],fun i => Fin.elim0 i,rfl⟩
  refine ⟨sSup (RelaxSet θ),fun S hl hr => ?_⟩
  unfold IsLUB
  rw [all_upper ht hl hr]
  exact isLUB_csSup hn hu


theorem zero_good : GoodSet 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨n,f,⟨_,hb,_,a,c,h⟩,hc,_⟩
  have hu : ∀ i, coeff f i=0 := fun i => abs_nonpos_iff.mp (hc i)
  have hv : E (fun x => |lin a x+c|)=0 := by
    have he (x) : |lin a x+c| = f x*lin a x+c*f x := by
      rw [h,← sg_mul, mul_add]
      ring
    simp only [he,E_add,support_identity,E_mul,hb,hu,mul_zero,sum_const_zero,add_zero]
  have hz := E_zero (fun x => abs_nonneg _) hv
  have hf : f=fun _ => 1 := by
    funext x
    rw [h,abs_eq_zero.mp (hz x)]
    simp [sg]
  rw [hf,E_const] at hb
  exact one_ne_zero hb

theorem zero_relax : IsGreatest (RelaxSet 0) 0 ∧ IsGreatest (Fset 0) 0 := by
  have hm : (0:ℝ) ∈ Fset 0 := by
    refine ⟨0,fun _ => 1,by simp [boolean],fun i => Fin.elim0 i,by simp [W,normSq]⟩
  have hu : (0:ℝ) ∈ upperBounds (RelaxSet 0) := by
    rintro _ ⟨n,f,_,hc,rfl⟩
    have hh (i) := abs_nonpos_iff.mp (hc i)
    simp [W,normSq,hh]
  have h := (good_inclusions 0).2.1
  exact ⟨⟨h hm,hu⟩,hm,fun _ hs => hu (h hs)⟩

theorem lub_upper (ht : 0 < θ) (hz : IsLUB (RelaxSet θ) z) :
    IsLUB (GoodSet θ) z := by
  obtain ⟨h₁,h₂,_⟩ := good_inclusions θ
  unfold IsLUB
  rw [all_upper ht (Set.Subset.refl _) (h₁.trans h₂)]
  exact hz

theorem lub_pos (ht : 0 < θ) (hz : IsLUB (RelaxSet θ) z) : 0 < z := by
  obtain ⟨m,ho,hm⟩ := large_odd ht
  exact (sq_pos_of_pos (M_pos ho.pos)).trans_le
    ((lub_upper ht hz).1 (good_flat ho ((head_error ho).trans hm)))

end SmallCaps.Chow

