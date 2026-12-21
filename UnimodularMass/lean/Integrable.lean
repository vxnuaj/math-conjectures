import UpperEntropy
noncomputable section
open Finset Real Matrix Filter
open scoped Topology Matrix
namespace Mass.Discrete
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {p : Vec n → ℝ}
    {I : Fin n → Set ℤ} {a : ℝ}

def conditional (A : Mat r n) (p : Vec n → ℝ) := entropy p - entropy (mapLaw p A.mulVec)

theorem condOnSet {B : Finset (Vec n)} (hp : OnSet B p) :
    conditional A p = Hcond A B p := by
  rw [conditional,entOnSet hp,mapOnSet hp,entOnSet (Info.pushLaw hp _)]
  rfl

theorem condTendsto (hp : First p) {f : ℕ → Vec n → ℝ} (hf : ∀ k, Prob (f k))
    (d : ∀ k x, f k x ≤ 2 * p x)
    (lim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (p x))) (A : Mat r n) :
    Tendsto (fun k => conditional A (f k)) atTop (𝓝 (conditional A p)) := by
  have e := imageConverges hp.toProb hf d lim A.mulVec
  exact (entropyConverges hp.toProb hp.entSum.summable hf d lim).sub
    (entropyConverges (hp.project _) (hp.output A).entSum.summable
      (fun k => (hf k).project _) (fun k y => (e y).1 k) (fun y => (e y).2))

/-- The mean, entropy and all marginal comparisons hold for the same output.
The three convergent entropy series are explicit. -/
def balanced (A : Mat r n) (I : Fin n → Set ℤ) (b : Vec r) (p : Vec n → ℝ) (a : ℝ) : Prop :=
  ∃ q, First q ∧ inBox q I ∧ (∀ x, A *ᵥ x ≠ b → q x = 0) ∧
    avg q = avg p ∧ convexOrder p q ∧
    HasSum (fun x => negMulLog (p x)) (entropy p) ∧
    HasSum (fun y => negMulLog (mapLaw p A.mulVec y)) (entropy (mapLaw p A.mulVec)) ∧
    HasSum (fun x => negMulLog (q x)) (entropy q) ∧ conditional A p - a ≤ entropy q

theorem fromUniform (ub : uniformBalance A I b a)
    (box : ∀ i, (I i).OrdConnected) (hp : First p) (hs : inBox p I)
    (hm : liftA A *ᵥ avg p = liftV b) : balanced A I b p a := by
  obtain ⟨l,u,f,sub,hf,eq,dom,lim⟩ := inputSequence box hp hs
  choose g hg off ord he using fun k =>
    ub _ _ (sub k) _ (hf k) (finiteMean (hf k) (by rw [eq,hm]))
  have bd (k) : g k ∈ Set.Icc (0 : Vec n → ℝ) 1 :=
    ⟨(hg k).nn,(probOfOnSet (hg k)).le⟩
  obtain ⟨q,_,φ,hφ,Hq⟩ := isCompact_Icc.tendsto_subseq bd
  have lq (x) : Tendsto (fun k => g (φ k) x) atTop (𝓝 (q x)) := tendsto_pi_nhds.mp Hq x
  have ubq (k) := sizeBound hp (dom (φ k)) (ord (φ k))
  have hq := firstLimit (fun k => hg (φ k)) ubq lq
  have nn := orderFatou (fun k => hf (φ k)) (fun k => hg (φ k))
    (fun k => dom (φ k)) (fun x => (lim x).comp hφ.tendsto_atTop) lq (fun k => ord (φ k))
  have cv := signOrder hp hq nn
  have zero (x) (e : ∀ k, g k x = 0) : q x = 0 :=
    tendsto_nhds_unique (lq x) (tendsto_const_nhds.congr (fun k => (e (φ k)).symm))
  refine ⟨q,hq,?_,fun x hx => zero x (fun k => off k x hx),orderMean hp cv,cv,hp.entSum,
    (hp.output A).entSum,hq.entSum,?_⟩
  · intro x hx i
    by_contra h
    apply hx
    apply zero
    intro k
    exact (hg k).off x fun e => h (sub k i ⟨(mem_Icc.mp e).1 i,(mem_Icc.mp e).2 i⟩)
  have cl := (condTendsto hp (fun k => probOfOnSet (hf k)) dom lim A).comp hφ.tendsto_atTop
  apply upperEntropy (fun k => hg (φ k)) hq ubq lq _ (cl.sub_const a)
  intro k
  simpa only [Function.comp_apply,condOnSet (hf (φ k))] using he (φ k)

theorem dimension (hi : intervalIntegral A I b)
    (box : ∀ i, (I i).OrdConnected) (hp : First p) (hs : inBox p I)
    (hm : liftA A *ᵥ avg p = liftV b) :
    balanced A I b p (dimLoss (intervalDim A I b)) :=
  fromUniform (uniformDim hi) box hp hs hm

theorem combined (tu : A.IsTotallyUnimodular)
    (box : ∀ i, (I i).OrdConnected) (hp : First p) (hs : inBox p I)
    (hm : liftA A *ᵥ avg p = liftV b) :
    balanced A I b p (min (rankCost A) (dimLoss (intervalDim A I b))) :=
  fromUniform (uniformCombined tu) box hp hs hm

end Mass.Discrete
