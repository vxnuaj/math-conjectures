/- Use supply as the error scale by reversing the graph. -/
import Msverify.ExternalInputs.Confluent.Transshipment
import Msverify.Shared.IntegralPathDecomposition
namespace Msverify.Confluent
open DGG
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {f : A → ℝ} {b : V → ℝ} {D : ℝ} {upper : Bool}

omit [Fintype V] [DecidableEq A] in
theorem rev_div {M : Type*} [AddCommGroup M] (u v : A → V) (g : A → M) (w) :
    div v u g w = -div u v g w := by simp [div]

omit [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem rev_rank (hr : IsRankedDAG u v) : IsRankedDAG v u := by
  obtain ⟨r,h⟩ := hr
  refine ⟨fun w => Finset.univ.sup r - r w,fun a => ?_⟩
  have hmax := Finset.le_sup (f := r) (Finset.mem_univ (v a))
  have := h a
  dsimp only
  omega

theorem reverse (hr : IsRankedDAG u v) {y : A → ℝ}
    (hy : Unsplittable v u (-b) y) : Unsplittable u v b y := by
  obtain ⟨hn,hb,J,inst,s,t,p,q,hq,hinj,he⟩ := hy
  have d (j) : 0 < b (t j) ∧ b (s j) < 0 ∧ 0 < q j := by
    have h := hq j
    simp only [Pi.neg_apply,neg_pos,neg_neg_iff_pos] at h
    exact ⟨h.2.1,h.1,h.2.2⟩
  have hst (j) : s j ≠ t j := fun eq => (d j).1.not_ge (by rw [← eq]; exact (d j).2.1.le)
  have balance (j w) : div u v (p j).flow w = endpointBalance (t j) (s j) 1 w := by
    rw [rev_div v u,(p j).div_flow]
    simp [endpointBalance]
  choose P hP using fun j => exists_directedPath_eq_integerUnitFlow u v (hst j)
    hr (p j).flow (p j).flow_nonneg (balance j)
  refine ⟨hn,fun w => ?_,J,inst,t,s,P,q,d,fun i j hij => ?_,fun e => ?_⟩
  · rw [rev_div v u,hb,Pi.neg_apply,neg_neg]
  · apply hinj
    exact Prod.ext (congrArg Prod.snd hij) (congrArg Prod.fst hij)
  simpa only [hP] using he e

/-- Each of the two one-sided bounds can use the smaller of the
largest supply and the largest demand. No common witness is asserted. -/
theorem refined {B : ℝ} (hr : IsRankedDAG u v) (hp : 0 < D) (hp' : 0 < B)
    (hf : ∀ a, 0 ≤ f a) (hb : ∀ w, div u v f w = b w)
    (hD : ∀ w, b w < 0 → -b w ≤ D) (hB : ∀ w, 0 < b w → b w ≤ B) (upper : Bool) :
    ∃ y, Unsplittable u v b y ∧ (∀ a, f a = 0 → y a = 0) ∧
      (upper = true → ∀ a, y a < f a + min D B) ∧
      (upper = false → ∀ a, f a - min D B < y a) := by
  rcases le_total D B with h|h
  · rw [min_eq_left h]
    exact one_side hr hp hf hb hD upper
  rw [min_eq_right h]
  have rev (w) : div v u f w = (-b) w := by rw [rev_div u v,hb,Pi.neg_apply]
  have lim (w) : (-b) w < 0 → -((-b) w) ≤ B := by
    simpa using hB w
  obtain ⟨y,hy,hs⟩ := one_side (rev_rank hr) hp' hf rev lim upper
  exact ⟨y,reverse hr hy,hs⟩

end Msverify.Confluent

