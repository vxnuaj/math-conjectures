import Covering.Degenerate

/-! Coarsening proper vertex partitions. Equality of the mean forces
pointwise equality of the entire edge log multiplicity function. -/
open Real Finset
noncomputable section
namespace Covers.Product
open Law Tilt

variable {W J : Type} (G : J → Finset W)

def refines (g h : W → W) := ∀ x y, g x = g y → h x = h y

lemma same_class {g : W → W} (hg : proper G g) (x y : W)
    (h : g x = g y) (j) (hx : x ∈ G j) (hy : y ∈ G j) : x = y :=
  Multiset.inj_on_of_nodup_map (hg j) x hx y hy h

lemma coarser {g h : W → W} (H : refines g h) (j k : J)
    (he : (G j).val.map g = (G k).val.map g) :
    (G j).val.map h = (G k).val.map h := by
  classical
  let r := fun y => if hy : ∃ x, g x = y then h hy.choose else y
  have hh : h = r ∘ g := by
    funext i
    have h' : ∃ x, g x = g i := ⟨i, rfl⟩
    simp only [r,Function.comp_apply,dif_pos h']
    exact (H _ _ h'.choose_spec).symm
  rw [hh,← Multiset.map_map,← Multiset.map_map, he]

variable [Fintype J] [DecidableEq W]

lemma log_mono {g h} (H : refines g h) (j : J) :
    logMultiplicity G g j ≤ logMultiplicity G h j := by
  unfold logMultiplicity surprisal
  apply log_le_log
  · exact_mod_cast pos_fiber (fun j => (G j).val.map g) j
  apply Nat.cast_le.mpr
  apply card_le_card
  intro k hk
  rw [Cap.mem_fiber] at hk ⊢
  exact coarser G H k j hk

lemma coarse_Z {g h} (H : refines g h) {z : ℝ} (hz : z ≤ 1) :
    Z (logMultiplicity G h) z ≤ Z (logMultiplicity G g) z :=
  sum_le_sum fun j _ => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (log_mono G H j) (sub_nonpos.mpr hz))

variable [Nonempty J]

lemma coarse_mean {g h} (H : refines g h) : mProfile G g ≤ mProfile G h :=
  (flat J).mono (log_mono G H)

lemma coarse_eq {g h} (H : refines g h) (e : mProfile G g = mProfile G h) :
    logMultiplicity G g = logMultiplicity G h := by
  have he := (sum_eq_sum_iff_of_le (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (log_mono G H j) ((flat J).nonneg j))).mp e
  funext j
  exact mul_left_cancel₀ (show (flat J).p j ≠ 0 from by simp only [flat]; positivity)
    (he j (mem_univ j))

def two (a b : W → W) :=
  proper G a ∧ proper G b ∧ ∀ g, proper G g → refines g a ∨ refines g b

omit [Fintype J] [DecidableEq W] [Nonempty J] in
lemma two_of_pairs (a b : W → W) (x z : W) (hbz : b x = b z)
    (ha : ∀ j, ((G j).val.map a).Nodup) (hb : ∀ j, ((G j).val.map b).Nodup)
    (hc : ∀ i k, (a i = a k ∧ b i = b k) ∨
      (i = x ∧ k = z) ∨ (i = z ∧ k = x) ∨
      (a i = a k ∧ ((i = x ∧ ∃ j, z ∈ G j ∧ k ∈ G j) ∨
        (k = x ∧ ∃ j, z ∈ G j ∧ i ∈ G j))) ∨
      (∃ j, i ∈ G j ∧ k ∈ G j)) : two G a b := by
  refine ⟨ha,hb,fun g hg => ?_⟩
  by_cases h : g x = g z
  · right
    intro i k he
    rcases hc i k with h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,(⟨rfl,j,hz,hk⟩|⟨rfl,j,hz,hi⟩)⟩|⟨j,hi,hk⟩
    · exact h'.2
    · exact hbz
    · exact hbz.symm
    · rw [← same_class G hg _ _ (h.symm.trans he) j hz hk,hbz]
    · rw [← same_class G hg _ _ (h.symm.trans he.symm) j hz hi,hbz]
    · rw [same_class G hg _ _ he j hi hk]
  left
  intro i k he
  rcases hc i k with h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h'|⟨j,hi,hk⟩
  · exact h'.1
  · exact (h he).elim
  · exact (h he.symm).elim
  · exact h'.1
  · rw [same_class G hg _ _ he j hi hk]

variable [Fintype W]

theorem two.extrema {a b} (H : two G a b)
    (he : mProfile G a = mProfile G b) (hv : vProfile G a ≤ vProfile G b) :
    peak G = mProfile G a ∧ frontVar G (-1) = vProfile G a ∧
      frontVar G 1 = vProfile G b := by
  have hp : peak G = mProfile G a := by
    refine le_antisymm ?_ ((peak_spec G).2 _ H.1)
    rcases H.2.2 _ (peak_spec G).1 with h|h
    · exact coarse_mean G h
    · exact (coarse_mean G h).trans_eq he.symm
  have hz (z) : vProfile G a ≤ frontVar G z ∧ frontVar G z ≤ vProfile G b := by
    obtain ⟨hu,hm,_⟩ := extreme_spec G z
    unfold frontVar
    rcases H.2.2 _ hu with h|h
    · have hx : vProfile G (extreme G z) = vProfile G a := by
        rw [vProfile,vProfile,coarse_eq G h (hm.trans hp),hm,hp]
      exact ⟨hx.symm.le, hx.le.trans hv⟩
    · have hx : vProfile G (extreme G z) = vProfile G b := by
        rw [vProfile,vProfile,coarse_eq G h ((hm.trans hp).trans he),hm,hp,he]
      exact ⟨hv.trans hx.ge,hx.le⟩
  refine ⟨hp,le_antisymm ?_ (hz _).1,le_antisymm (hz _).2 ?_⟩
  · have hh := (extreme_spec G (-1)).2.2 _ H.1 hp.symm
    norm_num [orient] at hh
    exact hh
  · simpa [orient] using (extreme_spec G 1).2.2 _ H.2.1 (hp.trans he).symm

end Covers.Product
