import InfiniteMaximum
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Rays
open Discrete Counting
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {I : Fin n → Set ℤ} {z : Param n}
    {p : Vec n → ℝ} {P : Fin n → Law} {a G : Param n}

def constrained (A : Mat r n) (I : Fin n → Set ℤ) (b : Vec r) (z : Param n) :=
  fixed I z ∩ {q | ∀ x, A *ᵥ x ≠ b → q x = 0}

theorem avgBary {T : Finset (Vec n)} (h : OnSet T p) : avg p = bary T p :=
  funext fun _ => tsum_eq_sum (fun x hx => by rw [h.off x hx,mul_zero])

theorem forcedFiber (fin : (points A I b).Finite) (h : compatible I z P a G) :
    p ∈ candidates fin.toFinset P ↔ p ∈ constrained A I b z := by
  have me : means P = z := funext fun i => (h i).mean
  constructor
  · intro e
    have o : OnSet fin.toFinset p := e.1
    have sub (x) (nx : p x ≠ 0) : x ∈ points A I b :=
      fin.mem_toFinset.mp (Classical.byContradiction (fun d => nx (o.off _ d)))
    exact ⟨⟨finiteFirst o,fun x nx => (sub x nx).1,
      (avgBary o).trans (((candidateIff o).mp e).trans me)⟩,fun x ne =>
        Classical.byContradiction fun nx => ne (sub _ nx).2⟩
  rintro ⟨⟨hp,hI,hz⟩,e⟩
  have off (x) (hx : x ∉ fin.toFinset) : p x = 0 := by
    by_contra nz
    exact hx (fin.mem_toFinset.mpr ⟨hI _ nz,Classical.byContradiction (fun a => nz (e x a))⟩)
  have o : OnSet fin.toFinset p :=
    ⟨hp.nn,off,(hasSum_sum_of_ne_finset_zero off).unique hp.norm⟩
  exact (candidateIff o).mpr ((avgBary o).symm.trans (hz.trans me.symm))

/-- Arbitrary mixtures of finite intervals and one-sided rays, including
left-infinite rays and prescribed means at finite endpoints. -/
theorem prescribedMean (tu : A.IsTotallyUnimodular) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (hz : z ∈ realFiber A I b) :
    ∃ (P : Fin n → Law) (q : Vec n → ℝ), means P = z ∧ joint P ∈ fixed I z ∧
      IsMaxOn entropy (fixed I z) (joint P) ∧ q ∈ constrained A I b z ∧
      IsMaxOn entropy (constrained A I b z) q ∧
      entropy (joint P) - log (S A P).det/2 - r * log constant/2 ≤ entropy q ∧
      entropy q ≤ entropy (joint P) - log (S A P).det/2 + r * log 2 := by
  obtain ⟨P,a,G,h,hp,mx,_⟩ := productMaximum box hz.1
  have me : means P = z := funext fun i => (h i).mean
  have central : Central A P b := by
    change liftA A *ᵥ means P = liftV b
    rw [me]; exact hz.2
  obtain ⟨q,hq,mm,e⟩ := prescribed tu central (T := fin.toFinset)
    (fun _ hx => (fin.mem_toFinset.mp hx).2) (fun x hx nx => fin.mem_toFinset.mpr
      ⟨hp.2.1 x nx,hx⟩) (fun _ d x _ nx => givesAC h ((forcedFiber fin h).mp d).1 x nx)
      (fun x _ => givesLog h x)
  have oq : OnSet fin.toFinset q := hq.1
  refine ⟨P,q,me,hp,mx,(forcedFiber fin h).mp hq,?_,?_⟩
  · intro v hv
    have d := (forcedFiber fin h).mpr hv
    change entropy v ≤ entropy q
    rw [entOnSet oq,entOnSet (show OnSet _ v from d.1)]
    exact mm d
  rw [entOnSet oq,givesEntropy h]
  exact e

end Mass.Rays
