import SmallCaps.ChowGate

noncomputable section
namespace SmallCaps.Chow
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {i : Fin n} {p q c L ρ : ℝ} {w : Fin n → ℤ} {g : Cube n → ℝ}

theorem from_max (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : W f ∈ upperBounds (RelaxSet θ)) (hg : bounded g) (hd : cap (coeff g) θ)
    (he : ∀ i, |coeff f i - coeff g i| ≤ 2*δ) :
    W f*(l1 f g)^2 ≤ 8*n*δ := by
  have hh : IsLUB (RelaxSet θ) (W f) := ⟨hz,fun _ h => h ⟨_,f,hf,hc,rfl⟩⟩
  have hs : 2*(W f-W g) + distanceSq f g ≤ 8*n*δ := by
    have h (i : Fin n) :
        2*((coeff f i)^2-(coeff g i)^2)+(coeff f i-coeff g i)^2 ≤ 8*δ := by
      have hz' : coeff f i*(coeff f i-coeff g i) ≤ 2*δ :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          ((mul_le_mul (Large.cap_one hf i) (he i) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)))
      linarith only [hz',sq_nonneg (coeff f i-coeff g i)]
    simp only [W,normSq,distanceSq,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine (sum_le_sum (s:=univ) fun i _ => h i).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  linarith only [inverse_chow ht hh hf hc hg hd,hs]

theorem small_l1 (hf : boolean f) (hl : l1 f g < 1/2^n) (x : Cube n) :
    (f x=1 ∧ 0 < g x) ∨ (f x= -1 ∧ g x < 0) := by
  have hx : |f x-g x| < 1 := by
    rw [l1,E,div_lt_div_iff_of_pos_right (by positivity)] at hl
    exact lt_of_le_of_lt (single_le_sum (f:=fun y => |f y-g y|)
      (fun _ _ => abs_nonneg _) (mem_univ x)) hl
  rw [abs_lt] at hx
  rcases abs_eq (by norm_num : (0:ℝ)≤1) |>.mp (hf x) with h|h
  · exact Or.inl ⟨h,by linarith⟩
  exact Or.inr ⟨h,by linarith⟩

theorem strict_max (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : W f ∈ upperBounds (RelaxSet θ)) :
    ∃ w : Fin n → ℤ, ∀ x, 0 < f x*lin (head w) x ∧ f x=sg (lin (head w) x) := by
  have hw := lub_pos ht (show IsLUB (RelaxSet θ) (W f) from
    ⟨hz,fun _ h => h ⟨_,f,hf,hc,rfl⟩⟩)
  let δ := min 1 (W f*(1/2^n)^2/(8*((n:ℝ)+1)))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨m,ho,hm⟩ := large_odd (lt_min hd (mul_pos hd ht))
  obtain ⟨w,hc',he⟩ := avg_lift hf hc hd (min_le_left _ _) ho hm
  have hl : l1 f (avg m w) < 1/2^n := by
    apply (sq_lt_sq₀ (l1_nonneg _ _) (by positivity)).mp
    apply lt_of_mul_lt_mul_left _ hw.le
    have hd' : δ ≤ W f*(1/2^n)^2/(8*((n:ℝ)+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hd'
    exact (from_max ht hf hc hz (avg_bound m w) hc' he).trans_lt
      (by linarith only [hd',hd])
  refine ⟨w,fun x => ?_⟩
  rcases small_l1 (pure ht hf hc hz) hl x with ⟨h,h'⟩|⟨h,h'⟩
  · have he' := (avg_sign ho w x).1 h'
    simp [sg,he'.le,h,he']
  have he' := (avg_sign ho w x).2 h'
  simp [sg,he'.not_ge,h,he']


theorem optimal_good (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : W f ∈ upperBounds (RelaxSet θ)) :
    ∃ d : Vec n, Good (f ∘ reflect d) ∧ E f=0 ∧
      cap (coeff (f ∘ reflect d)) θ ∧ W (f ∘ reflect d)=W f := by
  obtain ⟨w,hw⟩ := strict_max ht hf hc hz
  let d := head w
  let a : Vec n := fun i => |d i|
  have he (x : Cube n) : lin d (reflect d x)=lin a x := by
    simp [X_reflect,a,lin,← mul_assoc,mul_comm (d _) (sg _),sg_mul]
  have h (x : Cube n) : f (reflect d x)=sg (lin a x) :=
    ((hw _).2).trans (congrArg sg (he x))
  have hg : Good (f ∘ reflect d) := by
    rw [show f ∘ reflect d=fun x => sg (lin a x) from funext h]
    apply good_threshold (fun _ => abs_nonneg _)
    intro x
    rw [← he]
    exact right_ne_zero_of_mul ((hw _).1.ne')
  have hb : E f=0 := by
    have hb' := hg.2.1
    rwa [E,Function.comp_def,Equiv.sum_comp] at hb'
  have heq (i) : |coeff (f ∘ reflect d) i| = |coeff f i| := by
    rw [reflected,abs_mul,show |sg (d i)| =1 by unfold sg;split <;> norm_num,one_mul]
  refine ⟨d,hg,hb,fun i => (heq i).le.trans (hc i),?_⟩
  unfold W normSq
  apply sum_congr rfl
  intro i _
  rw [← sq_abs,heq,sq_abs]

theorem all_attain (ht : 0 < θ) {S : Set ℝ} (hl : GoodSet θ ⊆ S)
    (hr : S ⊆ RelaxSet θ) (z : ℝ) :
    (IsLUB S z ↔ IsLUB (RelaxSet θ) z) ∧
    (IsGreatest S z ↔ IsGreatest (RelaxSet θ) z) := by
  have he := all_upper ht hl hr
  constructor
  · unfold IsLUB;rw [he]
  constructor
  · rintro ⟨hm,hu⟩
    exact ⟨hr hm,he ▸ hu⟩
  rintro ⟨⟨n,f,hf,hc,rfl⟩,hu⟩
  obtain ⟨d,hg,_,hd,hw⟩ := optimal_good ht hf hc hu
  exact ⟨hl ⟨_,_,hg,hd,hw⟩,he.symm ▸ hu⟩

end SmallCaps.Chow

