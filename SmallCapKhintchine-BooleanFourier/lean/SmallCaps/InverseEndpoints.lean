import SmallCaps.InverseSequence

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {D : (i : ι) → Vec (N i)}

theorem limits [F.NeBot] (hn : ∀ i, normSq (D i) = 1)
    (hq : Tendsto (fun i => fourth (D i)) F (𝓝 0)) :
    -1/4 ≤ liminf (fun i => deviation (D i)) F ∧
    limsup (fun i => deviation (D i)) F ≤ 1/4 := by
  let f := fun i => deviation (D i)
  let g := fun i => 1/4+125000000000000*√(fourth (D i))
  have hg : Tendsto g F (𝓝 (1/4)) := by
    simpa only [g,sqrt_zero,mul_zero,add_zero] using (hq.sqrt.const_mul 125000000000000).const_add (1/4)
  have hu := hq.eventually_le_const (by norm_num : (0:ℝ)<1/10000)
  have h1 : ∀ᶠ i in F, f i ≤ g i := by
    filter_upwards [hu] with i hi
    have he := paid_gap true (hn i) hi
    simp only [deviation_eq,sign,if_true] at he
    unfold f g
    linarith only [he]
  have h2 : ∀ᶠ i in F, -g i ≤ f i := by
    filter_upwards [hu] with i hi
    have he := paid_gap false (hn i) hi
    simp only [deviation_eq,sign,Bool.false_eq_true,if_false] at he
    unfold f g
    linarith only [he]
  have h3 : IsBoundedUnder (· ≤ ·) F f := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    exact h1.and (hg.eventually_le_const (by norm_num)) |>.mono fun _ h => h.1.trans h.2
  have h4 : IsBoundedUnder (· ≥ ·) F f := by
    apply isBoundedUnder_of_eventually_ge (a := -1)
    exact h2.and (hg.neg.eventually_const_le (by norm_num)) |>.mono fun _ h => h.2.trans h.1
  constructor
  · rw [neg_div,← hg.neg.liminf_eq]
    exact liminf_le_liminf h2 hg.neg.isBoundedUnder_ge h3.isCoboundedUnder_ge
  rw [← hg.limsup_eq]
  exact limsup_le_limsup h1 h4.isCoboundedUnder_le hg.isBoundedUnder_le

/-- The exact sequential conclusion, with signed coefficients
and no common bound on the dimensions. -/
theorem fourth_mass [F.NeBot] (hn : ∀ i, normSq (D i) = 1)
    (hq : Tendsto (fun i => fourth (D i)) F (𝓝 0)) :
    (-1/4 ≤ liminf (fun i => deviation (D i)) F ∧
      limsup (fun i => deviation (D i)) F ≤ 1/4) ∧
    ∀ o : Bool, Tendsto (fun i => deviation (D i)) F (𝓝 (-sign o/4)) ↔
      ∃ v : ι → ℝ, ∃ p : (i : ι) → Fin (N i) → ℤ,
        (∀ i, 0 < v i) ∧ Tendsto (fun i => √(fourth (D i))*v i) F (𝓝 π) ∧
        Tendsto (fun i => √(∑ j, (v i*D i j-π*(p i j:ℝ))^2)) F (𝓝 0) ∧
        ∀ᶠ i in F, phaseParity o (p i) :=
  ⟨limits hn hq,endpoint_iff hn hq⟩

open SmallCaps.Tilt

theorem flat_match (hn : ∀ i, 0 < N i) (hp : ∀ᶠ i in F, parity o (N i)) :
    Matches o (fun i => equalRow (N i)) F := by
  refine ⟨fun i => π*√(N i:ℝ),fun _ _ => 1,fun i => mul_pos pi_pos
    (sqrt_pos_of_pos (by exact_mod_cast hn i)),?_,?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards with i
    have h : 0 < (N i:ℝ) := by exact_mod_cast hn i
    rw [equalRow_fourth (hn i),sqrt_div (by norm_num),sqrt_one]
    field_simp
  · apply tendsto_const_nhds.congr'
    filter_upwards with i
    have h : 0 < (N i:ℝ) := by exact_mod_cast hn i
    have he : π*√(N i:ℝ)*(1/√(N i:ℝ)) = π := by field_simp
    simp only [phaseNorm,equalRow,he]
    simp
  filter_upwards [hp] with i hi
  cases o <;> simpa [phaseParity,parity] using hi

theorem flat_limit (hn : ∀ i, 0 < N i) (ht : Tendsto N F atTop)
    (hp : ∀ᶠ i in F, parity o (N i)) :
    Tendsto (fun i => deviation (equalRow (N i))) F (𝓝 (-QI.sign o/4)) := by
  have hq : Tendsto (fun i => fourth (equalRow (N i))) F (𝓝 0) := by
    simp_rw [equalRow_fourth (hn _),one_div]
    exact (tendsto_natCast_atTop_atTop.comp ht).inv_tendsto_atTop
  exact (endpoint_iff (fun i => equalRow_unit (hn i)) hq o).mpr (flat_match hn hp)


def widths (o : Bool) (j : ℕ) := 2*j+if o then 1 else 2

theorem widths_pos (o : Bool) (j : ℕ) : 0 < widths o j := by
  cases o <;> simp [widths]

theorem widths_parity (o : Bool) (j : ℕ) : parity o (widths o j) := by
  cases o
  · exact (show Even (2*j+2) from ⟨j+1,by omega⟩)
  exact (show Odd (2*j+1) from ⟨j,rfl⟩)

theorem widths_tend (o : Bool) : Tendsto (widths o) atTop atTop := by
  exact tendsto_atTop_mono (fun i => show i ≤ widths o i by unfold widths; omega) tendsto_id

theorem endpoints_attained (o : Bool) :
    (∀ j, normSq (equalRow (widths o j)) = 1) ∧
    Tendsto (fun j => fourth (equalRow (widths o j))) atTop (𝓝 0) ∧
    Tendsto (fun j => deviation (equalRow (widths o j))) atTop (𝓝 (-QI.sign o/4)) := by
  refine ⟨fun j => equalRow_unit (widths_pos o j),?_,
    flat_limit (widths_pos o) (widths_tend o) (Eventually.of_forall (widths_parity o))⟩
  simp_rw [equalRow_fourth (widths_pos o _),one_div]
  exact (tendsto_natCast_atTop_atTop.comp (widths_tend o)).inv_tendsto_atTop

end SmallCaps.QI

