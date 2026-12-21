/- The graph conclusion for unsplittable transshipment. -/
import Msverify.ExternalInputs.Confluent.Round
namespace Msverify.Confluent
open DGG
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {f : A → ℝ} {b : V → ℝ} {D : ℝ} {upper : Bool}

/-- Path amounts are strictly positive, and pair injectivity excludes
multiple paths even if the corresponding arc lists would be equal. -/
def Unsplittable (u v : A → V) (b : V → ℝ) (y : A → ℝ) : Prop :=
  (∀ a, 0 ≤ y a) ∧ (∀ w, div u v y w = b w) ∧
  ∃ (J : Type) (_ : Fintype J) (s t : J → V) (p : ∀ j, DirectedPath u v (s j) (t j))
      (q : J → ℝ), (∀ j, 0 < b (s j) ∧ b (t j) < 0 ∧ 0 < q j) ∧
      Function.Injective (fun j => (s j,t j)) ∧
      ∀ e, y e = ∑ j, q j * (p j).flow e

abbrev Sinks (b : V → ℝ) := {w // b w < 0}

noncomputable def want (b : V → ℝ) (i : Sinks b) := -b i.val

omit [DecidableEq A] in
theorem local_eq (hb : ∀ w, div u v f w = b w) (w : V) :
    supply u v Subtype.val (want b) f w = if b w < 0 then 0 else b w := by
  rw [supply,hb]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨w,h⟩ : Sinks b)]
    · simp [Need,want]
    · intro i _ hi
      simp [Need,show i.val ≠ w from fun e => hi (Subtype.ext e)]
    simp
  rename_i h
  rw [Finset.sum_eq_zero,add_zero]
  intro i _
  have he : i.val ≠ w := by rintro rfl; exact h i.property
  simp [Need,he]

theorem solve (hr : IsRankedDAG u v) (hp : 0 < D)
    (hf : ∀ a, 0 ≤ f a) (hb : ∀ w, div u v f w = b w)
    (hD : ∀ w, b w < 0 → -b w ≤ D) (upper : Bool) :
    Result u v Subtype.val (want b) D f (fun _ => False) upper := by
  obtain ⟨r,h⟩ := hr
  apply rounding h hp
  refine ⟨fun i => neg_pos.mpr i.property,fun i => hD i.val i.property,hf,?_,
    by simp,by simp,by simp,by simp⟩
  intro w
  rw [local_eq hb]
  split
  · exact le_rfl
  exact not_lt.mp ‹_›

variable {g : Sinks b → A → ℝ}

theorem decompose (hr : IsRankedDAG u v) (hb : ∀ w, div u v f w = b w)
    (hg : Sol u v Subtype.val (want b) D f (fun _ => False) upper g) :
    Unsplittable u v b (total g) := by
  classical
  have hd (i : Sinks b) (w) (h : w ≠ i.val) : 0 ≤ div u v (g i) w := by
    simpa [Need,Ne.symm h] using hg.localSupply i w
  choose p hp using fun i => paths hr (hg.nonneg i) (hg.confluent i) (hd i)
  let K (i : Sinks b) := {w // w ≠ i.val ∧ 0 < div u v (g i) w}
  let J := Σ i, K i
  refine ⟨fun a => Finset.sum_nonneg fun i _ => hg.nonneg i a,fun w => ?_,J,inferInstance,
    (fun j => j.2.val), (fun j => j.1.val), (fun j => p j.1 j.2),
    (fun j => div u v (g j.1) j.2.val),?_,?_,?_⟩
  · exact (div_fintype_sum u v g w).trans ((hg.div_eq w).trans (hb w))
  · rintro ⟨i,⟨w,hw,hp⟩⟩
    refine ⟨?_,i.property,hp⟩
    have hh : 0 < supply u v Subtype.val (want b) f w := by
      rw [← hg.split]
      exact (Finset.sum_pos_iff_of_nonneg (fun j _ => hg.localSupply j w)).mpr
        ⟨i,Finset.mem_univ _,by simpa [Need,Ne.symm hw] using hp⟩
    rw [local_eq hb] at hh
    split at hh <;> first | exact hh | exact (lt_irrefl _ hh).elim
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hij : i = j := Subtype.ext (congrArg Prod.snd he)
    subst j
    have hxy : x = y := Subtype.ext (congrArg Prod.fst he)
    rw [hxy]
  intro a
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => hp i a

theorem one_side (hr : IsRankedDAG u v) (hp : 0 < D)
    (hf : ∀ a, 0 ≤ f a) (hb : ∀ w, div u v f w = b w)
    (hD : ∀ w, b w < 0 → -b w ≤ D) (upper : Bool) :
    ∃ y, Unsplittable u v b y ∧ (∀ a, f a = 0 → y a = 0) ∧
      (upper = true → ∀ a, y a < f a + D) ∧ (upper = false → ∀ a, f a - D < y a) := by
  obtain ⟨g,hg⟩ := solve hr hp hf hb hD upper
  exact ⟨total g,decompose hr hb hg,fun a ha =>
    Finset.sum_eq_zero fun i _ => hg.zero i a ha,hg.above,hg.below⟩

end Msverify.Confluent

