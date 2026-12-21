import Covering.Threshold

/-! Means and extreme variances at the maximizing profiles of one factor. -/
open Real Finset
noncomputable section
namespace Covers.Product
open Law Classical

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J]
  (G : J → Finset W)

def mProfile (g : W → W) := (flat J).avg (logMultiplicity G g)
def vProfile (g : W → W) :=
  (flat J).avg fun x => (logMultiplicity G g x - mProfile G g)^2

def leader := Classical.choose (exists_max_image _ (mProfile G) (admissible_ne G))
def peak := mProfile G (leader G)
def leaders := (admissible G).filter fun g => mProfile G g = peak G

omit [Fintype W] in
lemma vProfile_nn (g) : 0 ≤ vProfile G g := (flat J).nn fun _ => sq_nonneg _

lemma peak_spec : proper G (leader G) ∧ ∀ g, proper G g → mProfile G g ≤ peak G := by
  obtain ⟨h,hh⟩ := Classical.choose_spec (exists_max_image _ (mProfile G) (admissible_ne G))
  exact ⟨(mem_filter.mp h).2,fun _ hg => hh _ (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩

lemma leaders_ne : (leaders G).Nonempty :=
  ⟨leader G,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(peak_spec G).1⟩,rfl⟩⟩

def orient (z x : ℝ) := if 0 ≤ z then x else -x
def extreme (z : ℝ) := Classical.choose
  (exists_max_image _ (fun g => orient z (vProfile G g)) (leaders_ne G))
def frontVar (z : ℝ) := vProfile G (extreme G z)

lemma extreme_spec (z) :
    proper G (extreme G z) ∧ mProfile G (extreme G z) = peak G ∧
    ∀ g, proper G g → mProfile G g = peak G →
      orient z (vProfile G g) ≤ orient z (frontVar G z) := by
  obtain ⟨h,hh⟩ := Classical.choose_spec
    (exists_max_image _ (fun g => orient z (vProfile G g)) (leaders_ne G))
  obtain ⟨ha,hb⟩ := mem_filter.mp h
  exact ⟨(mem_filter.mp ha).2, hb, fun g hg he =>
    hh g (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩, he⟩)⟩

lemma frontVar_nn (z) : 0 ≤ frontVar G z := vProfile_nn G _

lemma frontVar_sign {z : ℝ} :
    frontVar G z = if 0 ≤ z then frontVar G 1 else frontVar G (-1) := by
  have h1 (a b : ℝ) : orient a (frontVar G b) ≤ orient a (frontVar G a) :=
    (extreme_spec G a).2.2 _ (extreme_spec G b).1 (extreme_spec G b).2.1
  split
  next h =>
    exact le_antisymm (by simpa [orient] using h1 1 z) (by simpa [orient,h] using h1 z 1)
  next h =>
    exact le_antisymm (by simpa [orient,h] using h1 z (-1)) (by have hh := h1 (-1) z; norm_num [orient] at hh; exact hh)

lemma frontVar_order : frontVar G (-1) ≤ frontVar G 1 := by
  simpa [orient,frontVar] using (extreme_spec G 1).2.2 _
    (extreme_spec G (-1)).1 (extreme_spec G (-1)).2.1

/-- The largest possible loss of variance per unit deficit of the mean,
taken in either direction. Terms with zero mean deficit are set to zero. -/
def charge (g : W → W) :=
  (vProfile G g + frontVar G (-1) + frontVar G 1) / (peak G - mProfile G g)

def penalty := charge G (Classical.choose (exists_max_image _ (charge G) (admissible_ne G)))

lemma penalty_ge (g) (hg : proper G g) : charge G g ≤ penalty G :=
  (Classical.choose_spec (exists_max_image _ (charge G) (admissible_ne G))).2 g
    (mem_filter.mpr ⟨mem_univ _,hg⟩)

lemma penalty_nn : 0 ≤ penalty G := by
  apply le_trans _ (penalty_ge G _ (peak_spec G).1)
  simp [charge,peak]

lemma deficit (z : ℝ) {g} (hg : proper G g) :
    orient z (vProfile G g) - orient z (frontVar G z) ≤
      penalty G * (peak G - mProfile G g) := by
  rcases ((peak_spec G).2 g hg).eq_or_lt with h|h
  · rw [h,sub_self,mul_zero,sub_nonpos]
    exact (extreme_spec G z).2.2 g hg h
  have hh := (div_le_iff₀ (sub_pos.mpr h)).mp (penalty_ge G g hg)
  apply le_trans _ hh
  rw [frontVar_sign G (z := z)]
  have h₁ := frontVar_nn G 1
  have h₂ := frontVar_nn G (-1)
  have h₃ := vProfile_nn G g
  unfold orient
  split <;> linarith

omit [Fintype W] in
theorem zero_iff (g : W → W) :
    vProfile G g = 0 ↔ ∀ j, logMultiplicity G g j = mProfile G g := by
  constructor
  · intro h j
    have hn (j : J) (_ : j ∈ univ) :
        0 ≤ (flat J).p j * (logMultiplicity G g j - mProfile G g)^2 :=
      mul_nonneg ((flat J).nonneg j) (sq_nonneg _)
    have he := (sum_eq_zero_iff_of_nonneg hn).mp h j (mem_univ _)
    have hp : 0 < (flat J).p j := by simp only [flat]; positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hp.ne'))
  intro h
  simp [vProfile,h]

end Covers.Product
