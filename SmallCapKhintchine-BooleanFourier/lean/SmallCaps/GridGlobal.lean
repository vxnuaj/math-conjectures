import SmallCaps.GridNear

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {P P' : (i : ι) → Fin (N i) → ℤ} {bq' : (i : ι) → Fin (N i) → ℕ}

def TwoSided (o : Bool) (A : Vec n) (C : ℝ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity o p ∧ phaseCost o A r p ≤ C*loss o A) ∧
  (∀ r : ℝ, 0 < r → ∀ p : Fin n → ℤ, phaseParity o p → loss o A ≤ C*phaseCost o A r p)

theorem TwoSided.nn (h : TwoSided o A c) (hc : 0 < c) : 0 ≤ loss o A := by
  obtain ⟨r,_,p,_,he⟩ := h.1
  exact nonneg_of_mul_nonneg_right ((cost_nn _ _ _ _).trans he) hc

theorem TwoSided.mono (h : TwoSided o A c) (hc : 0 < c) (hu : c ≤ B) : TwoSided o A B := by
  obtain ⟨r,hr,p,hp,he⟩ := h.1
  exact ⟨⟨r,hr,p,hp,he.trans (mul_le_mul_of_nonneg_right hu (h.nn hc))⟩,
    fun t ht P hP => (h.2 t ht P hP).trans (mul_le_mul_of_nonneg_right hu (cost_nn _ _ _ _))⟩

theorem Tight.paid (h : Tight o A (1/3)) : TwoSided o A 5 := by
  have hn := best_nn o A
  have hh : 2/3 ≤ lower o := by cases o <;> norm_num [lower]
  have hl : best o A ≤ 5*loss o A := by
    linarith only [hn,h.2.1,mul_le_mul_of_nonneg_right hh hn]
  have hu : loss o A ≤ 5*best o A := by
    linarith only [hn,h.2.2,mul_le_mul_of_nonneg_right (upper_range o).2 hn]
  obtain ⟨r,hr,p,hp,he⟩ := h.1.1.1
  exact ⟨⟨r,hr,p,hp,he.le.trans hl⟩,fun _ ht _ hP =>
    hu.trans (mul_le_mul_of_nonneg_left (best_le _ ht hP) (by norm_num))⟩

theorem adjust_near (o : Bool) (ha : 0 < a) :
    ∃ u : ℝ, 0 < u ∧ ∀ q : ℝ, 0 ≤ q → q ≤ u →
      |adjust o q| ≤ a/4 ∧ 500000000000000*√q ≤ a/4 := by
  by_contra! h
  choose q hn hu he using fun i : ℕ => h (1/((i:ℝ)+1)) (by positivity)
  have ht := squeeze_zero hn hu tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (adjust_lim o ht (Eventually.of_forall hn)).abs
  rw [abs_zero] at hl
  have hr := ht.sqrt.const_mul 500000000000000
  rw [sqrt_zero,mul_zero] at hr
  obtain ⟨i,h1,h2⟩ := ((hl.eventually_le_const (by positivity : 0<a/4)).and
    (hr.eventually_le_const (by positivity : 0<a/4))).exists
  exact (he i h1).not_ge h2

theorem away (o : Bool) (hn : normSq A=1) (hq : fourth A ≤ 1/10000)
    (ha : 0 < a) (hg : a ≤ endpointGap o A)
    (hl : |adjust o (fourth A)| ≤ a/4) (hs : 500000000000000*√(fourth A) ≤ a/4)
    (hc : 1000000000000000 ≤ c) (hu : 10/a ≤ c) :
    TwoSided o A c := by
  have hv : 0 < c := by linarith only [hc]
  have he := adjust_eq hn o
  have ht : 10 ≤ c*a := (div_le_iff₀ ha).mp hu
  obtain ⟨_,_,hf⟩ := QI.choose_scale o hn hq
  obtain ⟨p,hp,hp'⟩ := hf.simple
  constructor
  · refine ⟨1,zero_lt_one,p,hp,?_⟩
    have hh : a/2 ≤ loss o A := by linarith only [he,ha,hg,(abs_le.mp hl).1]
    linarith only [mul_le_mul_of_nonneg_left hh hv.le,ht,hp']
  intro r hr p hp
  have hh := (quantitative_inverse_explicit A hn hq o).2 r hr p hp
  have hc' := mul_le_mul_of_nonneg_right hc (cost_nn o A r p)
  linarith only [hh,hc',he,hg,(abs_le.mp hl).2,hs,ha]

theorem two_sided (o : Bool) :
    ∃ C τ : ℝ, 1 ≤ C ∧ 0 < τ ∧ ∀ {n : ℕ} (A : Vec n),
      normSq A=1 → fourth A ≤ τ → TwoSided o A C := by
  obtain ⟨δ,hd,hl⟩ := near_inverse o (by norm_num : (0:ℝ)<1/3)
  obtain ⟨u,hu,hr⟩ := adjust_near o hd
  let C : ℝ := max 1000000000000000 (10/δ)
  have hc : 1000000000000000 ≤ C := le_max_left _ _
  refine ⟨C,min (1/10000) (min δ u),by linarith only [hc],by positivity,?_⟩
  intro n A hn hq
  have hh := le_min_iff.mp (le_min_iff.mp hq).2
  rcases le_total (endpointGap o A) δ with h|h
  · exact (hl A hn hh.1 h).paid.mono (by norm_num) (by linarith only [hc])
  have he := hr (fourth A) (fourth_pos hn).le hh.2
  exact away o hn (le_min_iff.mp hq).1 hd h he.1 he.2 hc (le_max_right _ _)

/-- A simultaneous inverse theorem for the gamma deficits without
an additive error, valid without a bound on the dimension. -/
theorem exact_inverse :
    ∃ C τ : ℝ, 1 ≤ C ∧ 0 < τ ∧ ∀ {n : ℕ} (A : Vec n),
      normSq A=1 → fourth A ≤ τ → ∀ o : Bool,
      (∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity o p ∧ phaseCost o A r p ≤ C*loss o A) ∧
      (∀ r : ℝ, 0 < r → ∀ p : Fin n → ℤ, phaseParity o p →
        loss o A ≤ C*phaseCost o A r p) := by
  obtain ⟨C,t,hC,ht,he⟩ := two_sided true
  obtain ⟨B,s,hB,hs,hf⟩ := two_sided false
  refine ⟨max C B,min t s,hC.trans (le_max_left _ _),by positivity,?_⟩
  intro n A hn hq o
  cases o
  · exact (hf A hn (le_min_iff.mp hq).2).mono (zero_lt_one.trans_le hB) (le_max_right _ _)
  exact (he A hn (le_min_iff.mp hq).1).mono (zero_lt_one.trans_le hC) (le_max_left _ _)

end SmallCaps.Grid

