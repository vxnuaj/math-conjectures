import OneDim

noncomputable section
open Finset Matrix Filter Real
open scoped Topology Matrix
namespace Mass
variable {n r : ℕ}

structure SupportBox (p : Fin n → Law) (l u : Vec n) : Prop where
  site : ∀ i, Site (p i).p (l i) (u i)
  outside : ∀ i k, k ∉ Icc (l i) (u i) → (p i).p k = 0

theorem Law.endpoints {p : Law} (hp : p.finite) :
    ∃ l u, Site p.p l u ∧ ∀ k ∉ Icc l u, p.p k = 0 := by
  classical
  let s := Set.Finite.toFinset hp
  have mem (k : ℤ) : k ∈ s ↔ 0 < p.p k := by
    simp [s, Function.mem_support, (p.nonneg k).lt_iff_ne, ne_comm]
  obtain ⟨k,hk,_⟩ := (brackets p).1
  have ne : s.Nonempty := ⟨k,(mem k).mpr hk⟩
  refine ⟨s.min' ne,s.max' ne,⟨fun i a b => p.interval _ _ _ a b
    ((mem _).mp (min'_mem _ _)) ((mem _).mp (max'_mem _ _)),fun i _ _ => p.lc i⟩,?_⟩
  intro j h
  by_contra hj
  have m := (mem j).mpr ((p.nonneg j).lt_of_ne (Ne.symm hj))
  exact h (mem_Icc.mpr ⟨min'_le _ _ m,le_max' _ _ m⟩)

theorem supportBox {p : Fin n → Law} (hp : Bounded p) : ∃ l u, SupportBox p l u := by
  choose l u site out using fun i => Law.endpoints (p := p i) (hp i)
  exact ⟨l,u,site,out⟩

namespace SupportBox
variable {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
include h

theorem zeroOutside (x : Vec n) (hx : x ∉ Icc l u) : joint p x = 0 := by
  by_contra g
  have m (i : Fin n) : x i ∈ Icc (l i) (u i) := by
    by_contra e
    exact g (prod_eq_zero (mem_univ i) (h.outside i _ e))
  exact hx (mem_Icc.mpr ⟨fun i => (mem_Icc.mp (m i)).1,fun i => (mem_Icc.mp (m i)).2⟩)

theorem norm : ∑ x ∈ Icc l u, joint p x = 1 :=
  (tsum_eq_sum (h.zeroOutside)).symm.trans (normalized p).tsum_eq

theorem coord (i : Fin n) : ∑ k ∈ Icc (l i) (u i), (p i).p k = 1 :=
  (tsum_eq_sum (h.outside i)).symm.trans (p i).prob.tsum_eq

theorem event (A : Mat r n) (b : Vec r) :
    mass A p b = count A l u (fun i => (p i).p) b := by
  rw [mass, tsum_eq_sum (s := Icc l u), count, fiber, sum_filter]
  · rfl
  intro x hx
  change (if _ then joint p x else 0) = 0
  simp [h.zeroOutside x hx]

omit h in
theorem expectation (g : Fin n → ℤ → ℝ) :
    ∑ x ∈ Icc l u, (∏ i, g i (x i)) * joint p x =
      ∏ i, ∑ a ∈ Icc (l i) (u i), g i a * (p i).p a := by
  rw [prod_univ_sum (fun i => Icc (l i) (u i)) (fun i a => g i a * (p i).p a)]
  simp only [joint,prod_mul_distrib]
  rfl

theorem single (i : Fin n) (g : ℤ → ℝ) :
    ∑ x ∈ Icc l u, g (x i) * joint p x = ∑' a, g a * (p i).p a := by
  let F := fun (j : Fin n) (a : ℤ) => if j=i then g a else 1
  have H := expectation (p := p) (l := l) (u := u) F
  have e (x : Vec n) : ∏ j, F j (x j) = g (x i) := by
    simp [F, prod_ite_eq']
  simp_rw [e] at H
  rw [H,prod_eq_single_of_mem i (mem_univ _),tsum_eq_sum (s := Icc (l i) (u i))]
  · simp [F]
  · intro a ha; simp [h.outside i a ha]
  · intro j _ hj; simp [F,hj,h.coord]

theorem orthogonal (i j : Fin n) (hne : i ≠ j) :
    ∑ x ∈ Icc l u, Trunc.x (p i) (x i) * Trunc.x (p j) (x j) * joint p x = 0 := by
  let F := fun (k : Fin n) (a : ℤ) =>
    (if k=i then Trunc.x (p i) a else 1) * (if k=j then Trunc.x (p j) a else 1)
  have H := expectation (p := p) (l := l) (u := u) F
  have e (x : Vec n) : ∏ k, F k (x k) =
      Trunc.x (p i) (x i) * Trunc.x (p j) (x j) := by
    simp only [F,prod_mul_distrib]; simp [prod_ite_eq']
  simp_rw [e] at H
  rw [H]
  apply prod_eq_zero (mem_univ i)
  have a := (Trunc.centered (p i)).tsum_eq
  rw [tsum_eq_sum (s := Icc (l i) (u i)) (fun k hk => by
    simp [Trunc.m1,h.outside i k hk])] at a
  simpa [F,hne,Trunc.m1] using a

theorem projectedVariance (a : Fin n → ℝ) :
    ∑ x ∈ Icc l u, (∑ i, a i * Trunc.x (p i) (x i))^2 * joint p x =
      ∑ i, (a i)^2 * (p i).variance := by
  simp only [sq, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_eq_single_of_mem i (mem_univ _)]
  · have e := h.single i (fun k => Trunc.x (p i) k ^ 2)
    rw [show (p i).variance = _ from e.symm, mul_sum]
    apply sum_congr rfl
    intros; ring
  · intro j _ hne
    have e := congrArg (fun t => a i * a j * t) (h.orthogonal i j hne.symm)
    simp only [mul_zero,mul_sum] at e
    rw [← e]
    apply sum_congr rfl
    intros; ring

variable (A : Mat 1 n)

theorem atomSum (y : ℤ) :
    mass A p (fun _ => y) = ∑ x ∈ Icc l u with (A *ᵥ x) 0 = y, joint p x := by
  rw [h.event,count,fiber]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro x _
  exact ⟨fun e => congrFun e 0,fun e => funext fun i => by
    rw [Subsingleton.elim i 0]; exact e⟩

theorem outsideImage (y : ℤ) (hy : y ∉ (Icc l u).image (fun x => (A *ᵥ x) 0)) :
    mass A p (fun _ => y) = 0 := by
  rw [h.atomSum,filter_eq_empty_iff.mpr (fun x hx e => hy (mem_image.mpr ⟨x,hx,e⟩)),sum_empty]

theorem push (g : ℤ → ℝ) :
    ∑' y, g y * mass A p (fun _ => y) = ∑ x ∈ Icc l u, g ((A *ᵥ x) 0) * joint p x := by
  let f := fun x => (A *ᵥ x) 0
  rw [tsum_eq_sum (s := (Icc l u).image f) (fun y hy => by rw [h.outsideImage A y hy,mul_zero])]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := f) (s := Icc l u)
    (t := (Icc l u).image f) (fun x hx => mem_image_of_mem _ hx) (fun x => g (f x) * joint p x))
  apply sum_congr rfl
  intro y _
  rw [h.atomSum, mul_sum]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

variable {A} (tu : A.IsTotallyUnimodular)

def projected (h' : SupportBox p l u) (t : A.IsTotallyUnimodular) : Law where
  p := fun y => mass A p (fun _ => y)
  nonneg y := by rw [h'.atomSum]; exact sum_nonneg fun x _ => nn p x
  prob := by
    have S := summable_of_ne_finset_zero (h'.outsideImage A) (L := .unconditional _)
    have e := h'.push A (fun _ => 1)
    simp only [one_mul,h'.norm] at e
    exact e ▸ S.hasSum
  interval := by
    simpa only [← h'.event, line, zero_add, show ∀ k : ℤ, k • (fun _ : Fin 1 => (1:ℤ)) =
      (fun _ => k) from fun k => funext fun i => by simp] using
        lineInterval t h'.site (0 : Vec 1) (fun _ => 1)
  lc := by
    simpa only [← h'.event, line, zero_add, show ∀ k : ℤ, k • (fun _ : Fin 1 => (1:ℤ)) =
      (fun _ => k) from fun k => funext fun i => by simp] using
        lineLC t h'.site (0 : Vec 1) (fun _ => 1)
  second := summable_of_ne_finset_zero (s := (Icc l u).image (fun x => (A *ᵥ x) 0))
    fun y hy => by simp [h'.outsideImage A y hy]

include tu
theorem projectedMean :
    (h.projected tu).mean = (liftA A *ᵥ (fun i => (p i).mean)) 0 := by
  have E := h.push A (fun k => (k : ℝ))
  change (∑' y : ℤ, (y : ℝ) * mass A p (fun _ => y)) = _
  rw [E]
  have act (x : Vec n) : ((A *ᵥ x) 0 : ℝ) = ∑ i, liftA A 0 i * (x i : ℝ) :=
    congrFun (liftAction A x).symm 0
  simp only [act, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, h.single i (fun a => (a:ℝ))]
  rfl

theorem projectedVar :
    (h.projected tu).variance = ∑ i, (liftA A 0 i)^2 * (p i).variance := by
  let q := h.projected tu
  refine (h.push A (fun k => ((k:ℝ) - q.mean)^2)).trans ?_
  refine Eq.trans ?_ (h.projectedVariance (liftA A 0))
  apply sum_congr rfl
  intro x _
  have act : ((A *ᵥ x) 0 : ℝ) = ∑ i, liftA A 0 i * (x i : ℝ) :=
    congrFun (liftAction A x).symm 0
  simp only [q,h.projectedMean,act,Trunc.x,mul_sub,sum_sub_distrib]
  rfl

theorem projectedDet :
    (S A p).det = (h.projected tu).variance + 1/12 := by
  rw [h.projectedVar,S,det_fin_one,Matrix.add_apply,diagonal_apply_eq,Matrix.mul_apply]
  congr 1
  apply sum_congr rfl
  intros
  rw [mul_diagonal,transpose_apply]
  ring

theorem finiteRow :
    (∀ y, mass A p y ≤ 1 / √(S A p).det) ∧
    (∀ b, Central A p b → 1 / √(4*π*exp 1) / √(S A p).det ≤ mass A p b) := by
  have E (y : Vec 1) : mass A p y = (h.projected tu).p (y 0) :=
    congrArg (mass A p) (funext fun i => congrArg y (Subsingleton.elim i 0))
  have hd := sqrt_pos.mpr (detPositive A p)
  constructor
  · intro y
    rw [le_div_iff₀ hd, E, h.projectedDet tu]
    exact univariateUpper _ _
  · intro b hb
    have hm : (h.projected tu).mean = (b 0 : ℝ) :=
      (h.projectedMean tu).trans (congrFun hb 0)
    rw [div_le_iff₀ hd, div_le_iff₀ (by positivity), E, h.projectedDet tu]
    exact univariateLower _ hm

end SupportBox

theorem oneRow {A : Mat 1 n} (tu : A.IsTotallyUnimodular) (p : Fin n → Law) :
    (∀ y, mass A p y ≤ 1 / √(S A p).det) ∧
    (∀ b, Central A p b → 1 / √(4*π*exp 1) / √(S A p).det ≤ mass A p b) := by
  choose f finite means atoms vars using fun i => approximation (p i)
  let q (k : ℕ) (i : Fin n) := f i k
  have bd (k : ℕ) : Bounded (q k) := fun i => finite i k
  have m := massLimit A p q atoms
  have d := (detLimit A p q vars).sqrt
  have pos := (sqrt_pos.mpr (detPositive A p)).ne'
  constructor
  · intro y
    apply le_of_tendsto_of_tendsto (m y) (tendsto_const_nhds.div d pos)
    filter_upwards with k
    obtain ⟨l,u,h⟩ := supportBox (bd k)
    exact (h.finiteRow tu).1 y
  · intro b hb
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.div d pos) (m b)
    filter_upwards with k
    obtain ⟨l,u,h⟩ := supportBox (bd k)
    apply (h.finiteRow tu).2 b
    unfold Central
    simp only [q, means]
    exact hb

end Mass
