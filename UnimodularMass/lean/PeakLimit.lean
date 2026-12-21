import Exhaust
noncomputable section
open Finset Real Matrix Filter
open scoped Matrix Topology
namespace Mass.Rays
open Discrete Counting
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {I : Fin n → Set ℤ}
    {l u : ℕ → Vec n} {P : ℕ → Fin n → Law} {q : Vec n → ℝ}

def projectClass (A : Mat r n) (I : Fin n → Set ℤ) (b : Vec r) :=
  {q | First q ∧ inBox q I ∧ liftA A *ᵥ avg q = liftV b}

theorem peakIn (k : ℕ) (E : Exhausts I (points A I b) l u)
    (h : ∀ j, Peak A I b (l j) (u j) (P j)) :
    joint (P k) ∈ projectClass A I b := by
  refine ⟨jointFirst _,fun x nx i => ?_,?_⟩
  · have hx : x ∈ Icc (l k) (u k) :=
      Classical.byContradiction fun z => nx ((h k).mem.1.off _ z)
    exact E.sub k i ⟨(mem_Icc.mp hx).1 i,(mem_Icc.mp hx).2 i⟩
  rw [jointAvg]
  exact (h k).cen

theorem limitExists (tu : A.IsTotallyUnimodular) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (ne : (points A I b).Nonempty) :
    ∃ (l u : ℕ → Vec n) (P : ℕ → Fin n → Law) (q : Vec n → ℝ),
      Exhausts I (points A I b) l u ∧ (∀ k, Peak A I b (l k) (u k) (P k)) ∧
      q ∈ projectClass A I b ∧
      ∀ x, Tendsto (fun k => joint (P k) x) atTop (𝓝 (q x)) := by
  obtain ⟨L,U,E⟩ := exhaustion box fin ne
  choose V h using fun k => finitePeak tu (E.full k) ne
  have bd (k) : joint (V k) ∈ Set.Icc (0 : Vec n → ℝ) 1 :=
    ⟨nn _,(jointFirst _).le⟩
  obtain ⟨q,_,φ,hφ,Hq⟩ := isCompact_Icc.tendsto_subseq bd
  have lim (x) : Tendsto (fun k => joint (V (φ k)) x) atTop (𝓝 (q x)) :=
    tendsto_pi_nhds.mp Hq x
  obtain ⟨_,bound⟩ := uniformMoment tu box fin
  have hq := firstLimit (fun k => (h (φ k)).mem.1)
    (fun k => bound _ _ (E.sub _) _ (h (φ k)).mem) lim
  refine ⟨L ∘ φ,U ∘ φ,V ∘ φ,q,⟨fun k => E.sub (φ k),fun k => E.full (φ k),
    fun a d sub => hφ.tendsto_atTop.eventually (E.covers a d sub)⟩,fun k => h (φ k),
    ⟨hq,?_,preserveOutput hq (fun k => (h (φ k)).cen) lim⟩,lim⟩
  intro x hx i
  by_contra bad
  apply hx
  apply tendsto_nhds_unique (lim x)
  refine tendsto_const_nhds.congr (fun k => ?_)
  exact (Classical.byContradiction fun nz => bad ((peakIn (φ k) E h).2.1 x nz i)).symm

/-- Every competitor is approximated by finite laws with the *same* means.
Choose a cofinal subsequence of larger boxes containing their supports. -/
theorem compareSequence (box : ∀ i, allowed (I i)) (E : Exhausts I (points A I b) l u)
    (h : ∀ k, Peak A I b (l k) (u k) (P k)) (hq : q ∈ projectClass A I b) :
    ∃ (ψ : ℕ → ℕ) (C : ℕ → ℝ), Tendsto ψ atTop atTop ∧
      Tendsto C atTop (𝓝 (entropy q)) ∧ ∀ j, C j ≤ entropy (joint (P (ψ j))) := by
  obtain ⟨a,d,f,sub,hf,eq,dom,lim⟩ :=
    inputSequence (fun i => connected (box i)) hq.1 hq.2.1
  choose ψ big inc using fun j => ((eventually_ge_atTop j).and (E.covers _ _ (sub j))).exists
  refine ⟨ψ,fun j => entropy (f j),tendsto_atTop_mono big tendsto_id,
    entropyConverges hq.1.toProb hq.1.entSum.summable (fun j => probOfOnSet (hf j)) dom lim,?_⟩
  intro j
  have fo : OnSet (Icc (l (ψ j)) (u (ψ j))) (f j) :=
    ⟨(hf j).nn,fun x hx => (hf j).off _ (fun g => hx (inc j g)),
      (sum_subset (inc j) (fun x _ no => (hf j).off _ no)).symm.trans (hf j).norm⟩
  exact (h (ψ j)).max ⟨fo,finiteMean fo (by rw [eq,hq.2.2])⟩
end Mass.Rays
