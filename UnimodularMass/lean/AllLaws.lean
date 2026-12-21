import Tight

noncomputable section
open Finset Filter Real Matrix
open scoped Topology Matrix
namespace Mass
variable {n r : ℕ}

theorem closeWitness {A : Mat r n} {p : Fin n → Law} {b : Vec r}
    {f : ℕ → Fin n → Law} {w : ℕ → Vec n → ℝ} {q : Vec n → ℝ}
    (hw : ∀ k, Witness A (f k) b (w k))
    (hm : ∀ k i, (f k i).mean = (p i).mean)
    (ha : ∀ i x, Tendsto (fun k => (f k i).p x) atTop (𝓝 ((p i).p x)))
    (hv : ∀ i, Tendsto (fun k => (f k i).variance) atTop (𝓝 (p i).variance))
    (hz : ∀ k i x, (p i).p x = 0 → (f k i).p x = 0)
    (wl : ∀ x, Tendsto (fun k => w k x) atTop (𝓝 (q x))) : Witness A p b q := by
  have zero (k : ℕ) (x : Vec n) (hx : joint p x = 0) : joint (f k) x = 0 := by
    obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hx
    exact prod_eq_zero hi (hz k i _ he)
  have gn (k) := (hw k).nonneg
  have gs (k) := (hw k).prob
  have v (k) (i) : ∃ b ≤ (f k i).variance,
      HasSum (fun x => ((x i:ℝ) - (p i).mean)^2 * w k x) b := by
    simpa only [Trunc.x,hm] using (hw k).variance i
  have m (k) (i) : HasSum (fun x => ((x i:ℝ) - (p i).mean) * w k x) 0 := by
    simpa only [Trunc.x,hm] using (hw k).mean i
  have qs := probabilityLimit (z := means p) (C := fun k i => (f k i).variance)
    (B := fun i => (p i).variance) gn gs wl v hv
  have M (i) := meanLimit (x := fun x : Vec n => Trunc.x (p i) (x i))
    (C := fun k => (f k i).variance) gn gs wl qs (fun k => m k i) (fun k => v k i) (hv i)
  refine ⟨fun x => ge_of_tendsto (wl x) (Eventually.of_forall fun k => gn k x),
    qs,?_,?_,fun i => (M i).1,fun i => (M i).2,?_⟩
  · intro x hx
    exact tendsto_nhds_unique (wl x) (by
      simp only [fun k => (hw k).onFiber x hx]; exact tendsto_const_nhds)
  · intro x hx
    exact tendsto_nhds_unique (wl x) (by
      simp only [fun k => (hw k).ac x (zero k x hx)]; exact tendsto_const_nhds)
  refine entropyLimit (g := fun k => joint (f k)) (C := fun k => entropyBound A (f k))
    qs (normalized p) gn (fun k => nn _) (fun k => (hw k).ac) zero gs
    (fun k => normalized _) wl (fun x => tendsto_finsetProd _ fun i _ => ha i (x i))
    (fun k => (hw k).entropy) ?_
  exact (((detLimit A p f hv).log (detPositive A p).ne').add_const _).div_const _

theorem fiberWitness {A : Mat r n} (tu : A.IsTotallyUnimodular) {p : Fin n → Law}
    {b : Vec r} (hb : Central A p b) : ∃ q, Witness A p b q := by
  choose f finite eq atoms vars zero using fun i => supportedApprox (p i)
  let g (k : ℕ) (i : Fin n) := f i k
  have H (k) : Central A (g k) b := by
    unfold Central
    simp only [g,eq]
    exact hb
  choose w hw using fun k => finiteWitness tu (fun i => finite i k) (H k)
  have bd (k) : w k ∈ Set.Icc (0 : Vec n → ℝ) 1 := by
    refine ⟨(hw k).nonneg,fun x => ?_⟩
    exact ((hw k).prob.summable.le_tsum x (fun y _ => (hw k).nonneg y)).trans
      (hw k).prob.tsum_eq.le
  obtain ⟨q,_,φ,hφ,Hq⟩ := isCompact_Icc.tendsto_subseq bd
  refine ⟨q,closeWitness (f := g ∘ φ) (w := w ∘ φ) (fun k => hw (φ k))
    (fun k i => eq i _) (fun i x => (atoms i x).comp hφ.tendsto_atTop)
    (fun i => (vars i).comp hφ.tendsto_atTop) (fun k i => zero i _)
    (tendsto_pi_nhds.mp Hq)⟩
end Mass
