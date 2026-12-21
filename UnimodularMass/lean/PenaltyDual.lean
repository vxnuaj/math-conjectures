import PenalizedPartition
noncomputable section
open Finset Real
namespace Mass.Bridge
open Assignment
variable {m : ℕ} {α : Type} [Fintype α] {p : Fin m → α → ℝ}
  {D : (Fin m → α) → ℝ} {r B : ℝ}

abbrev Test (m : ℕ) (α : Type) := (Fin m → α → ℝ) × ℝ

def prices (m : ℕ) (α : Type) : Set (Test m α) := Set.univ ×ˢ Set.Ici 0

def cost (q : (Fin m → α) → ℝ) (D : (Fin m → α) → ℝ) :=
  ∑ y, q y * D y

def gap (p : Fin m → α → ℝ) (D : (Fin m → α) → ℝ) (r : ℝ)
    (q : (Fin m → α) → ℝ) (t : Test m α) :=
  Assignment.loss univ id (fun _ => univ) p q t.1 + t.2 * (cost q D - r)

theorem cvx (t : Test m α) :
    ConvexOn ℝ (laws univ) (fun q => gap p D r q t) := by
  refine ⟨convexLaws _,?_⟩
  intro u hu v hv a b ha hb e
  have h := (convexLoss (f := id) (S := fun _ => univ) (p := p) t.1).2 hu hv ha hb e
  have f : cost (a • u + b • v) D = a*cost u D + b*cost v D := by
    simp only [cost,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,mul_sum]
  simp only [gap,smul_eq_mul,f] at h ⊢
  linarith only [h,congrArg (fun c => c*t.2*r) e]

theorem ccv (q : (Fin m → α) → ℝ) :
    ConcaveOn ℝ (prices m α) (gap p D r q) := by
  refine ⟨convex_univ.prod (convex_Ici _),?_⟩
  intro u _ v _ a b ha hb e
  have h := (concaveLoss (f := id) (S := fun _ => univ) (p := p) (T := univ) q).2
    (Set.mem_univ u.1) (Set.mem_univ v.1) ha hb e
  change _ ≤ Assignment.loss univ id (fun _ => univ) p q (a • u.1 + b • v.1) +
    (a*u.2 + b*v.2) * (cost q D - r)
  simp only [gap,smul_eq_mul] at h ⊢
  linarith only [h]

theorem priceDual (h : ∀ t ∈ prices m α, ∃ q ∈ laws univ, gap p D r q t ≤ B) :
    ∃ q ∈ laws univ, ∀ t ∈ prices m α, gap p D r q t ≤ B := by
  have c (t) : Continuous (fun q => gap p D r q t) := by
    have ent : Continuous (fun q : (Fin m → α) → ℝ => Hfin univ q) := by
      change Continuous fun q : (Fin m → α) → ℝ => ∑ y, negMulLog (q y)
      fun_prop
    unfold gap Assignment.loss value cost
    fun_prop
  have d (q) : Continuous (gap p D r q) := by
    unfold gap Assignment.loss Assignment.target value
    fun_prop
  obtain ⟨q,hq,_⟩ := h (0,0) ⟨Set.mem_univ _,show (0:ℝ) ≤ 0 by rfl⟩
  by_contra! bad
  let U (t : ↥(prices m α)) := {x | B < gap p D r x t}
  obtain ⟨s,hs⟩ := (compactLaws univ).elim_finite_subcover U
    (fun t => isOpen_lt continuous_const (c _)) fun x hx => by
      obtain ⟨t,ht,e⟩ := bad x hx
      exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,e⟩
  let S := Subtype.val '' (↑s : Set ↥(prices m α))
  obtain ⟨t,ht,z⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (f := gap p D r) ⟨q,hq⟩ (compactLaws univ)
    (fun t _ => (c t).continuousOn.lowerSemicontinuousOn)
    (fun t _ => (cvx t).quasiconvexOn)
    (show Convex ℝ (prices m α) from convex_univ.prod (convex_Ici _))
    (fun x _ => (d x).continuousOn.upperSemicontinuousOn)
    (fun x _ => (ccv x).quasiconcaveOn)
    (convexLaws _) (s.finite_toSet.image Subtype.val)
    (show S ⊆ prices m α by rintro _ ⟨a,_,rfl⟩; exact a.property) (t := B) (by
      intro x hx
      obtain ⟨j,hj,e⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact ⟨j,⟨j,hj,rfl⟩,e⟩)
  obtain ⟨w,hw,ok⟩ := h t ht
  exact (z w hw).not_ge ok

theorem priced (g : Fin m → α → ℝ) (D : (Fin m → α) → ℝ) (μ : ℝ)
    (pos : 0 < ∑ x, pay g D μ x) :
    ∃ q ∈ laws univ, Hfin univ q + value univ id q g - μ*cost q D = log (∑ x, pay g D μ x) := by
  let Z := ∑ x, pay g D μ x
  let q := fun x => pay g D μ x / Z
  have norm : ∑ x, q x = 1 := by simp only [q,← sum_div]; exact div_self pos.ne'
  refine ⟨q,⟨fun x => div_nonneg (exp_pos _).le pos.le,by simp,norm⟩,?_⟩
  have e (x : Fin m → α) :
      -q x * log (q x) + (∑ j, g j (id x j)) * q x - μ * (q x * D x) = log Z * q x := by
    unfold q pay
    rw [log_div (exp_pos _).ne' pos.ne',log_exp,id_eq]
    ring
  rw [Hfin,value,cost,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_congr rfl (fun x _ => e x),
    ← mul_sum,norm,mul_one]

theorem constrained [DecidableEq α] [Nonempty α] (hp : ∀ j, OnSet univ (p j))
    (h : ∀ g μ, 0 ≤ μ → B + Assignment.target (fun _ => univ) p g - μ*r ≤
      log (∑ x, pay g D μ x)) :
    ∃ q, OnSet univ q ∧ (∀ j, Info.push univ q (fun x => x j) = p j) ∧
      cost q D ≤ r ∧ B ≤ Hfin univ q := by
  have test (t : Test m α) (ht : t ∈ prices m α) : ∃ q ∈ laws univ, gap p D r q t ≤ -B := by
    obtain ⟨q,hq,e⟩ := priced t.1 D t.2 (sum_pos (fun _ _ => exp_pos _) univ_nonempty)
    refine ⟨q,hq,?_⟩
    unfold gap Assignment.loss
    linarith only [e,h t.1 t.2 ht.2]
  obtain ⟨q,hq,a⟩ := priceDual test
  have exactGap (g) : Assignment.loss univ id (fun _ => univ) p q g ≤ -B := by
    simpa [gap] using a (g,0) ⟨Set.mem_univ _,Set.self_mem_Ici⟩
  obtain ⟨marg,ent⟩ := marginals hp exactGap
  refine ⟨q,hq,marg,?_,ent⟩
  by_contra! e
  let u := (Hfin univ q - B + 1)/(cost q D - r)
  have p : 0 ≤ u := div_nonneg (by linarith) (sub_nonneg.mpr e.le)
  have price := a (0,u) ⟨Set.mem_univ _,p⟩
  simp only [gap,Assignment.loss,Assignment.target,value,Pi.zero_apply,zero_mul,sum_const_zero] at price
  have eq : u * (cost q D - r) = Hfin univ q - B + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne')
  linarith
end Mass.Bridge
