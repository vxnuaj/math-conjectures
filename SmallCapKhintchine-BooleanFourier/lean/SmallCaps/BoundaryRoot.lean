import SmallCaps.BoundaryFloor

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

/-- No uniqueness assumption is made on the approximating functions.
Select a nearest zero in a fixed compact interval. -/
theorem affine_cross {fₙ : ι → ℝ → ℝ}
    (hc : ∀ i, Continuous (fₙ i))
    (hl : ∀ t, Tendsto (fun i => fₙ i t) F (𝓝 (a+b*t))) (hb : b ≠ 0) :
    ∃ tₙ : ι → ℝ, Tendsto tₙ F (𝓝 (-a/b)) ∧ ∀ᶠ i in F, fₙ i (tₙ i)=0 := by
  classical
  let y := -a/b
  let g (i : ι) (z : ℝ) := fₙ i z/b
  have hg (t : ℝ) : Tendsto (fun i => g i t) F (𝓝 (t-y)) := by
    convert (hl t).div_const b using 2
    unfold y
    field_simp
    ring
  have h1 (r : ℝ) (hr : 0 < r) :
      ∀ᶠ i in F, ∃ z : ℝ, |z-y| ≤ r ∧ fₙ i z=0 := by
    filter_upwards [(hg (y-r)).eventually_le_const (show y-r-y<0 by linarith),
      (hg (y+r)).eventually_const_le (show 0<y+r-y by linarith)] with i hi hu
    have hgi : Continuous (g i) := (hc i).div_const b
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := intermediate_value_Icc
      (show y-r ≤ y+r by linarith) hgi.continuousOn
      (show (0:ℝ) ∈ Set.Icc (g i (y-r)) (g i (y+r)) from ⟨hi,hu⟩)
    have hm : fₙ i z=0 := (div_eq_zero_iff.mp he).resolve_right hb
    exact ⟨z,abs_le.mpr ⟨by linarith,by linarith⟩,hm⟩
  let S i := {z : ℝ | |z-y| ≤ 1 ∧ fₙ i z=0}
  have hs (i : ι) : IsCompact (S i) := by
    have he : S i = Set.Icc (y-1) (y+1) ∩ {z | fₙ i z=0} := by
      ext z
      simp only [S,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_Icc,abs_le]
      exact and_congr ⟨fun h => by constructor <;> linarith only [h],
        fun h => by constructor <;> linarith only [h]⟩ Iff.rfl
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_eq (hc i) continuous_const)
  have ht (i : ι) : ∃ z, (S i).Nonempty →
      z ∈ S i ∧ ∀ v ∈ S i, |z-y| ≤ |v-y| := by
    by_cases h : (S i).Nonempty
    · obtain ⟨z,hz,hm⟩ := (hs i).exists_isMinOn h
        (show ContinuousOn (fun v : ℝ => |v-y|) (S i) by fun_prop)
      exact ⟨z,fun _ => ⟨hz,hm⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose u hu using ht
  refine ⟨u,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    filter_upwards [h1 (min 1 (ε/2)) (lt_min zero_lt_one (half_pos he))] with i hi
    obtain ⟨v,hv,hf⟩ := hi
    obtain ⟨hv1,hv2⟩ := le_min_iff.mp hv
    have hm : v ∈ S i := ⟨hv1,hf⟩
    rw [Real.dist_eq]
    exact ((hu i ⟨v,hm⟩).2 v hm).trans_lt (hv2.trans_lt (half_lt_self he))
  filter_upwards [h1 1 zero_lt_one] with i hi
  exact (hu i hi).1.2

end SmallCaps.Grid

