import PeakBound
import OrderedLimit
noncomputable section
open Matrix Finset Real Filter
namespace Mass.Flat
variable {n r : ℕ}
def fair : Law where
  p k := if k ∈ Icc (0:ℤ) 1 then (if k = 0 then 9/10 else 1/10) else 0
  nonneg k := by split_ifs <;> norm_num
  prob := by
    have e : Icc (0:ℤ) 1 = {0,1} := by ext i; simp; omega
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := Icc (0:ℤ) 1) (f := fun k : ℤ =>
      if k ∈ Icc (0:ℤ) 1 then (if k = 0 then (9:ℝ)/10 else 1/10) else 0) (fun k hk => if_neg hk) using 1
    norm_num [e]
  interval := by
    intro i j k a b; simp only [mem_Icc]; split_ifs <;> norm_num <;> omega
  lc := by intro i; simp only [mem_Icc]; split_ifs <;> norm_num <;> omega
  second := summable_of_ne_finset_zero (s := Icc (0:ℤ) 1) fun k hk => by simp [hk]

theorem fairFinite : fair.finite := by
  apply (Icc (0:ℤ) 1).finite_toSet.subset
  intro k hk
  by_contra e
  exact hk (if_neg e)

theorem fairVar : fair.variance = 9/100 := by
  have e : Icc (0:ℤ) 1 = {0,1} := by ext i; simp; omega
  have m : fair.mean = 1/10 := by
    rw [Law.mean,tsum_eq_sum (s := Icc (0:ℤ) 1) (fun k hk => by simp only [fair,if_neg hk,mul_zero])]
    norm_num [fair,e]
  rw [Law.variance,m,tsum_eq_sum (s := Icc (0:ℤ) 1) (fun k hk => by simp only [fair,if_neg hk,mul_zero])]
  norm_num [fair,e]

def padded (p : Fin n → Law) (r : ℕ) (j : Fin (n+r)) :=
  Sum.elim p (fun _ => fair) (finSumFinEquiv.symm j)

theorem paddedBounded {p : Fin n → Law} (hp : Bounded p) (r : ℕ) : Bounded (padded p r) := by
  intro j
  unfold padded
  cases finSumFinEquiv.symm j with
  | inl i => exact hp i
  | inr => exact fairFinite

theorem padLower {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (A : Mat r n) (y : Vec r)  :
    mass A p y * (9/10)^r ≤ mass (extend A) (padded p r) (y) := by
  let e : Vec r := 0
  let g (x : Vec (n+r)) :=
    if extend A *ᵥ x = y then joint (padded p r) x else 0
  have ng (x) : 0 ≤ g x := by unfold g; split <;> simp [nn]
  have sg : Summable g := (normalized (padded p r)).summable.of_nonneg_of_le ng
    fun x => by unfold g; split <;> simp [nn]
  have inj : Function.Injective (fun x : Vec n => joinVec x e) := by
    intro x z hx
    ext i
    simpa [joinVec] using congrFun hx (finSumFinEquiv (Sum.inl i))
  refine le_trans ?_ (sg.sum_le_tsum ((fiber A (Icc l u) y).image (fun x => joinVec x e))
    (fun x _ => ng x))
  rw [sum_image inj.injOn,h.event,count,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro x hx
  change _ = g (joinVec x e)
  rw [show g (joinVec x e) = joint p x * (9/10)^r by
    unfold g; rw [joinAction,(mem_filter.mp hx).2,show e = 0 from rfl,add_zero,if_pos rfl]
    unfold joint
    rw [← Equiv.prod_comp (finSumFinEquiv (m := n) (n := r)), Fintype.prod_sum_type]
    simp [padded,joinVec,fair,div_pow]]
  rfl

theorem padDet {A : Mat r n} (tu : A.IsTotallyUnimodular) (p : Fin n → Law) :
    (S A p).det ≤ (gram (extend A) (fun i => (padded p r i).variance)).det := by
  rw [regularizedBases tu,gramSum (extendTU tu)]
  apply sum_le_sum
  intro s _
  apply prod_le_prod (fun i _ => jointVar_nn _ _ _)
  intro i _
  unfold jointVar padded
  cases finSumFinEquiv.symm i with
  | inl => exact le_rfl
  | inr => change (1:ℝ)/12 ≤ fair.variance; rw [fairVar]; norm_num

theorem finitePeak {A : Mat r n} (tu : A.IsTotallyUnimodular) {p : Fin n → Law}
    (hp : Bounded p) (y : Vec r) : mass A p y ≤ 2^r / √(S A p).det := by
  obtain ⟨l,u,H⟩ := supportBox (paddedBounded hp r)
  obtain ⟨a,b,h⟩ := supportBox hp
  have D := detPositive A p
  have e := detPeak (extendTU tu) H (D.trans_le (padDet tu p)) y
  have t := padLower h A y
  rw [mul_comm] at t
  exact upperNoise r _ _ _ _ D le_rfl t
    ((mul_le_mul_of_nonneg_right (padDet tu p) (sq_nonneg _)).trans e)
end Mass.Flat

namespace Mass
variable {n r : ℕ}
theorem upperSharp {A : Mat r n} (tu : A.IsTotallyUnimodular) (p : Fin n → Law) (y : Vec r) :
    mass A p y ≤ 2^r / √(S A p).det := by
  choose f finite _ atoms vars using fun i => approximation (p i)
  let q (k : ℕ) (i : Fin n) := f i k
  have m := massLimit A p q atoms y
  have d := (detLimit A p q vars).sqrt
  have pos := (sqrt_pos.mpr (detPositive A p)).ne'
  apply le_of_tendsto_of_tendsto m (tendsto_const_nhds.div d pos)
  filter_upwards with k
  exact Flat.finitePeak tu (p := q k) (fun i => finite i k) y

theorem sharp : SharpClaim :=
  fun _ _ _ tu p => ⟨upperSharp tu p,centralSharp tu p⟩

end Mass
