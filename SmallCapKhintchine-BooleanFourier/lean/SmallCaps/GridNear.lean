import SmallCaps.GridPrice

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

def ExactGrid (o : Bool) (A : Vec n) : Prop :=
  IsLeast (costs o A) (best o A) ∧
  ∃ p : Fin n → ℤ, phaseParity o p ∧
    ∀ r : ℝ, 0 < r → ∀ p' : Fin n → ℤ, phaseCost o A r p' ≤ best o A → p'=p

def Tight (o : Bool) (A : Vec n) (c : ℝ) : Prop :=
  ExactGrid o A ∧ (lower o-c)*best o A ≤ loss o A ∧ loss o A ≤ (upper o+c)*best o A

def adjust (o : Bool) (x : ℝ) := -1-(4*QI.sign o/c₀)*slope o x 0

theorem curve_zero (o : Bool) : curve o 0=c₀ := by simp [curve,J]

theorem adjust_eq (hn : normSq A=1) (o : Bool) :
    loss o A=endpointGap o A+adjust o (fourth A) := by
  have hq := fourth_pos hn
  have hc := c_bounds.2.2
  have hh := slope_eq o (fourth A) 0
  rw [sub_zero,curve_zero] at hh
  have he : curve o (fourth A) = slope o (fourth A) 0*fourth A+c₀ := (eq_sub_iff_add_eq.mp hh).symm
  rw [loss,he,adjust]
  change _ = 1+QI.sign o*(4*(moment A/c₀-1)/fourth A)+_
  field_simp
  ring

theorem adjust_lim (o : Bool) (ht : Tendsto yₙ F (𝓝 0)) (hy : ∀ᶠ i in F, 0 ≤ yₙ i) :
    Tendsto (fun i => adjust o (yₙ i)) F (𝓝 0) := by
  have hh := ((slope_lim o ht (tendsto_const_nhds (x := (0:ℝ))) hy
    (Eventually.of_forall fun _ => le_rfl)).const_mul (4*QI.sign o/c₀)).const_sub (-1)
  have hc := c_bounds.2.2
  rw [show -1-4*QI.sign o/c₀*(-QI.sign o*c₀/4)=0 by
    cases o <;> simp [QI.sign] <;> field_simp <;> norm_num] at hh
  exact hh

theorem extract (o : Bool) (hn : ∀ᶠ i in F, normSq (D i)=1)
    (hq : Tendsto (fun i => fourth (D i)) F (𝓝 0))
    (hg : Tendsto (fun i => endpointGap o (D i)) F (𝓝 0)) :
    ∃ bq : (i : ι) → Fin (N i) → ℕ, ∃ aₙ : ι → ℝ, ∃ W : (i : ι) → Vec (N i),
       Chart o D bq aₙ W F := by
  let C : ℝ := 500000000000000
  have he (i : ι) : ∃ r : ℝ, 0 < r ∧ ∃ p : Fin (N i) → ℤ,
      normSq (D i)=1 ∧ fourth (D i) ≤ 1/10000 →
      phaseParity o p ∧ phaseCost o (D i) r p ≤ C*(endpointGap o (D i)+C*√(fourth (D i))) := by
    by_cases h : normSq (D i)=1 ∧ fourth (D i) ≤ 1/10000
    · obtain ⟨r,hr,p,hp,hc⟩ := (quantitative_inverse_explicit (D i) h.1 h.2 o).1
      exact ⟨r,hr,p,fun _ => ⟨hp,hc⟩⟩
    exact ⟨1,zero_lt_one,fun _ => 0,fun hi => (h hi).elim⟩
  choose r hr p hh using he
  have hu := hn.and (hq.eventually_le_const (by norm_num : (0:ℝ)<1/10000))
  have ht := (hg.add (hq.sqrt.const_mul C)).const_mul C
  rw [sqrt_zero,mul_zero,zero_add,mul_zero] at ht
  have ha : Approach o D r p F :=
    ⟨hn,hq,Eventually.of_forall hr,hu.mono fun i hi => (hh i hi).1,
      squeeze_zero' (Eventually.of_forall fun _ => cost_nn _ _ _ _)
        (hu.mono fun i hi => (hh i hi).2) ht⟩
  exact ⟨_,_,_,ha.nat.chart⟩

theorem Chart.tight [F.IsCountablyGenerated] (Hc : Chart o D bq aₙ W F) (hc : 0 < c) :
    ∀ᶠ i in F, Tight o (D i) c := by
  filter_upwards [Hc.comparison hc,Hc.parity,Hc.minimum] with i h hp hm
  obtain ⟨_,_,_,hle,hu⟩ := hm
  exact ⟨⟨hle,_,hp,hu⟩,h⟩

theorem endpoint_tight [F.IsCountablyGenerated] (o : Bool) (hc : 0 < c)
    (hn : ∀ᶠ i in F, normSq (D i)=1)
    (hq : Tendsto (fun i => fourth (D i)) F (𝓝 0))
    (hg : Tendsto (fun i => endpointGap o (D i)) F (𝓝 0)) :
    ∀ᶠ i in F, Tight o (D i) c := by
  obtain ⟨_,_,_,hh⟩ := extract o hn hq hg
  exact hh.tight hc

theorem near_inverse (o : Bool) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (A : Vec n), normSq A=1 →
      fourth A ≤ δ → endpointGap o A ≤ δ → Tight o A c := by
  by_contra! h
  choose N D hn hq hg he using fun i : ℕ => h (1/((i:ℝ)+1)) (by positivity)
  have ht : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := squeeze_zero (fun i => (fourth_pos (hn i)).le) hq ht
  have hl := (h1.sqrt.const_mul 500000000000000).neg
  rw [sqrt_zero,mul_zero,neg_zero] at hl
  have h2 : Tendsto (fun i => endpointGap o (D i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht _ (Eventually.of_forall hg)
    filter_upwards [h1.eventually_le_const (by norm_num : (0:ℝ)<1/10000)] with i hi
    exact QI.paid_gap o (hn i) hi
  obtain ⟨i,hi⟩ := (endpoint_tight o hc (Eventually.of_forall hn) h1 h2).exists
  exact he i hi

end SmallCaps.Grid

