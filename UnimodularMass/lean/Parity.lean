import Projection
import Binet

noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass
variable {r n : ℕ}

def outputs (A : Mat r n) (l u : Vec n) := (Icc l u).image (fun x => A *ᵥ x)

def collision (A : Mat r n) (p : Fin n → Law) (l u : Vec n) :=
  ∑ y ∈ outputs A l u, mass A p y ^ 2

namespace SupportBox
variable {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u) (A : Mat r n)
include h

theorem total : ∑ y ∈ outputs A l u, mass A p y = 1 := by
  simp only [h.event,count,fiber]
  rw [sum_fiberwise_of_maps_to]
  · exact h.norm
  · intro i hi; exact mem_image_of_mem _ hi

theorem off (y : Vec r) (hy : y ∉ outputs A l u) : mass A p y = 0 := by
  rw [h.event,count,fiber,filter_eq_empty_iff.mpr (fun x hx e =>
    hy (mem_image.mpr ⟨x,hx,e⟩)),sum_empty]

theorem probNN (y : Vec r) : 0 ≤ mass A p y := by
  rw [h.event,count]
  exact sum_nonneg fun x _ => nn p x

theorem parity {B : Mat r n} (tu : B.IsTotallyUnimodular)
    (y : Vec r) (L : ℝ) (hL : ∀ e ∈ Icc (0 : Vec r) 1, L ≤ mass B p (y+e)) :
    L ≤ 2^r * collision B p l u := by
  let E := Icc (0 : Vec r) 1
  let d (z : Vec r) : Vec r := fun i => (y i + z i) % 2
  let b (z : Vec r) : Vec r := fun i => (y i + z i + d z i) / 2
  have eq (z : Vec r) : y + d z + z = b z + b z := by
    ext i
    simp only [b,d,Pi.add_apply]; omega
  have de (z : Vec r) : d z ∈ E := by
    apply mem_Icc.mpr
    constructor <;> intro i <;> simp [d] <;> omega
  have card : (E.card:ℝ) = 2^r := by
    change ((Fintype.piFinset (fun _ : Fin r => Icc (0:ℤ) 1)).card : ℝ) = _
    rw [Fintype.card_piFinset]
    norm_num [show Int.toNat 2 = 2 by rfl]
  rw [← card, ← nsmul_eq_mul, ← sum_const, ← mul_one L, ← h.total B, mul_sum,
    ← sum_fiberwise_of_maps_to (t := E) (g := d) (fun z _ => de z)]
  apply sum_le_sum
  intro e he
  let Z := (outputs B l u).filter (fun z => d z = e)
  calc
    _ ≤ ∑ z ∈ Z, mass B p (b z)^2 := by
      apply sum_le_sum
      intro z _
      apply (mul_le_mul_of_nonneg_right (hL _ (de z)) (h.probNN B z)).trans
      simp only [h.event]
      exact midpointCount tu h.site _ _ _ (eq z)
    _ = ∑ w ∈ Z.image b, mass B p w ^ 2 := by
      symm
      apply sum_image
      intro x hx z hz hbe
      have a := eq x
      rw [hbe, ← eq z, (mem_filter.mp hx).2, (mem_filter.mp hz).2] at a
      exact add_left_cancel a
    _ ≤ _ := by
      unfold collision
      refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := outputs B l u))
        (fun w _ _ => sq_nonneg (mass B p w))).trans (le_of_eq ?_)
      symm
      exact sum_subset subset_union_right fun w _ hw => by rw [h.off B w hw]; norm_num
end SupportBox

def fair : Law where
  p k := if k ∈ Icc (0:ℤ) 1 then 1/2 else 0
  nonneg k := by split <;> norm_num
  prob := by
    have e : Icc (0:ℤ) 1 = {0,1} := by ext i; simp; omega
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := Icc (0:ℤ) 1) (f := fun k : ℤ =>
      if k ∈ Icc (0:ℤ) 1 then (1:ℝ)/2 else 0) (fun k hk => if_neg hk) using 1
    norm_num [e]
  interval := by
    intro i j k a b; simp only [mem_Icc]; split_ifs <;> norm_num; omega
  lc := by intro i; simp only [mem_Icc]; split_ifs <;> norm_num; omega
  second := summable_of_ne_finset_zero (s := Icc (0:ℤ) 1) fun k hk => by simp [hk]

theorem fairFinite : fair.finite := by
  apply (Icc (0:ℤ) 1).finite_toSet.subset
  intro k hk
  by_contra e
  exact hk (if_neg e)

theorem fairVar : fair.variance = 1/4 := by
  have e : Icc (0:ℤ) 1 = {0,1} := by ext i; simp; omega
  have m : fair.mean = 1/2 := by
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

def joinVec (x : Vec n) (e : Vec r) : Vec (n+r) := Sum.elim x e ∘ finSumFinEquiv.symm

theorem joinAction (A : Mat r n) (x : Vec n) (e : Vec r) :
    extend A *ᵥ joinVec x e = A *ᵥ x + e := by
  ext i
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := r)), Fintype.sum_sum_type]
  simp [extend,joinVec,Matrix.one_apply]
  rfl

theorem joinMass (p : Fin n → Law) (x : Vec n) {e : Vec r} (he : e ∈ Icc 0 1) :
    joint (padded p r) (joinVec x e) = joint p x * (1/2)^r := by
  unfold joint
  rw [← Equiv.prod_comp (finSumFinEquiv (m := n) (n := r)), Fintype.prod_sum_type]
  have H (i : Fin r) : e i ∈ Icc (0:ℤ) 1 :=
    mem_Icc.mpr ⟨(mem_Icc.mp he).1 i,(mem_Icc.mp he).2 i⟩
  simp [padded,joinVec,fair,fun i => mem_Icc.mp (H i)]

theorem padLower {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (A : Mat r n) (y : Vec r) (e : Vec r) (he : e ∈ Icc 0 1) :
    mass A p y * (1/2)^r ≤ mass (extend A) (padded p r) (y+e) := by
  let g (x : Vec (n+r)) :=
    if extend A *ᵥ x = y+e then joint (padded p r) x else 0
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
  rw [show g (joinVec x e) = joint p x * (1/2)^r by
    unfold g; rw [joinAction,(mem_filter.mp hx).2,if_pos rfl,joinMass p x he]]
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

theorem byCollision {A : Mat r n} (tu : A.IsTotallyUnimodular) {p : Fin n → Law}
    (hp : Bounded p) {l u : Vec (n+r)} (H : SupportBox (padded p r) l u) (y : Vec r) :
    mass A p y ≤ 4^r * collision (extend A) (padded p r) l u := by
  obtain ⟨a,b,h⟩ := supportBox hp
  have e := H.parity (extendTU tu) y _ (padLower h A y)
  rw [div_pow,one_pow,← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at e
  rwa [show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_assoc,mul_comm ((2:ℝ)^r)]
end Mass
