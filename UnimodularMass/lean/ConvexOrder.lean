import SharpCost
import EntropyTarget

noncomputable section
open Finset Matrix Real Filter
open scoped Matrix Topology
namespace Mass
variable {n r : ℕ}

/-- When the contact interval is one point, use the chord to the next
integer. The sign test below only evaluates the affine function on integers. -/
theorem chord {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (a b : ℤ) :
    ∃ t c : ℝ, ∀ i : ℤ,
      (a ≤ i ∧ i ≤ b → g i ≤ t*i+c) ∧
      (¬(a ≤ i ∧ i ≤ b) → t*i+c ≤ g i) := by
  let e := max b (a+1)
  let t := (g e-g a)/((e:ℝ)-a)
  have ae : a < e := by unfold e; omega
  refine ⟨t,g a-t*a,fun i => ?_⟩
  have sec (j k : ℤ) (ja : j ≠ a) (ka : k ≠ a) (jk : j ≤ k) :
      (g j-g a)/((j:ℝ)-a) ≤ (g k-g a)/((k:ℝ)-a) :=
    hg.secant_mono (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (by exact_mod_cast ja) (by exact_mod_cast ka) (by exact_mod_cast jk)
  constructor
  · rintro ⟨hi,hi'⟩
    rcases hi.eq_or_lt with rfl|lt
    · linarith
    have E : (g i-g a)/((i:ℝ)-a) ≤ t := sec i e lt.ne' ae.ne' (hi'.trans (le_max_left _ _))
    linarith [(div_le_iff₀ (sub_pos.mpr (Int.cast_lt.mpr lt))).mp E]
  · intro h
    rcases lt_trichotomy i a with lt|rfl|gt
    · have E : (g i-g a)/((i:ℝ)-a) ≤ t := sec i e lt.ne ae.ne' (lt.trans ae).le
      linarith [(div_le_iff_of_neg (sub_neg.mpr (Int.cast_lt.mpr lt))).mp E]
    · linarith
    · have E : t ≤ (g i-g a)/((i:ℝ)-a) := sec e i ae.ne' gt.ne' (by unfold e; omega)
      linarith [(le_div_iff₀ (sub_pos.mpr (Int.cast_lt.mpr gt))).mp E]

theorem ratioOrder (S : Finset ℤ) (p q f : ℤ → ℝ)
    (hp : ∀ i ∈ S, 0 < p i) (hq : ∀ i ∈ S, q i = p i * f i)
    (interval : ∀ i j k : ℤ, i ≤ j → j ≤ k → 0 < f i → 0 < f k → 0 < f j)
    (lc : ∀ j, f (j-1) * f (j+1) ≤ f j ^ 2)
    (one : ∑ i ∈ S, q i = ∑ i ∈ S, p i)
    (mean : ∑ i ∈ S, (i:ℝ) * q i = ∑ i ∈ S, (i:ℝ) * p i)
    {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∑ i ∈ S, g i * q i ≤ ∑ i ∈ S, g i * p i := by
  let T := S.filter fun i => 1 ≤ f i
  have out (i : ℤ) (hi : i ∈ S) (h : i ∉ T) : q i ≤ p i := by
    rw [hq i hi]
    exact mul_le_of_le_one_right (hp i hi).le (le_of_not_ge fun e => h (mem_filter.mpr ⟨hi,e⟩))
  by_cases ne : T.Nonempty
  · let a := T.min' ne
    let b := T.max' ne
    have ha : 1 ≤ f a := (mem_filter.mp (min'_mem T ne)).2
    have hb : 1 ≤ f b := (mem_filter.mp (max'_mem T ne)).2
    have h : Site f a b := ⟨fun j l u => interval a j b l u (zero_lt_one.trans_le ha)
      (zero_lt_one.trans_le hb), fun j _ _ => lc j⟩
    obtain ⟨t,c,H⟩ := chord hg a b
    have sg (i : ℤ) (hi : i ∈ S) : (g i-(t*i+c))*(q i-p i) ≤ 0 := by
      by_cases w : a ≤ i ∧ i ≤ b
      · have e : p i ≤ q i := by
          rw [hq i hi]
          exact le_mul_of_one_le_right (hp i hi).le (h.minimum ha hb i w.1 w.2)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((H i).1 w)) (sub_nonneg.mpr e)
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((H i).2 w))
          (sub_nonpos.mpr (out i hi (fun e => w ⟨min'_le _ _ e,le_max' _ _ e⟩)))
    have e := sum_nonpos sg
    simp only [mul_sub,sub_mul,add_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,
      one,mean] at e
    linarith
  · have e := (sum_eq_sum_iff_of_le (s := S)
      (fun i hi => out i hi (fun h => ne ⟨i,h⟩))).mp one
    exact le_of_eq (sum_congr rfl fun i hi => by rw [e i hi])

def MarginalOrder (p : Fin n → Law) (q : Vec n → ℝ) : Prop :=
  ∀ (i : Fin n) (g : ℝ → ℝ), ConvexOn ℝ Set.univ g → (∀ t : ℤ, 0 ≤ g t) →
    ∀ v, HasSum (fun t : ℤ => g t * (p i).p t) v →
      ∃ w ≤ v, HasSum (fun x : Vec n => g (x i) * q x) w

theorem SupportBox.tiltOrder {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) {a : Param n} (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A p l u b a ≤ part A p l u b t)
    (i : Fin n) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∑ q ∈ fiber A (Icc l u) b, g (q i) * (tilt p a q / part A p l u b a) ≤
      ∑ k ∈ Icc (l i) (u i), g k * (p i).p k := by
  let Z := ∑ q ∈ fiber A (Icc l u) b, tilt p a q
  have hp : 0 < Z := by
    unfold Z
    exact h.partPos tu hb a
  let f := sectionMass A p l u b a i
  let s := Icc (l i) (u i)
  have norm : ∑ k ∈ s, f k = Z := by
    simpa only [one_mul] using sectionSum A p l u b a i (fun _ => 1)
  have one : ∑ k ∈ s, f k / Z = ∑ k ∈ s, (p i).p k := by
    rw [← sum_div,norm,div_self hp.ne',h.coord]
  have fm : ∑ k ∈ s, Trunc.x (p i) k * (f k / Z) = 0 := by
    simp only [← mul_div_assoc,← sum_div,f,s,sectionSum,stationary m,zero_div]
  have gm := (Trunc.centered (p i)).tsum_eq
  rw [tsum_eq_sum (s := s) (fun k hk => by simp [Trunc.m1,h.outside i k hk])] at gm

  simp only [Trunc.m1,Trunc.x,sub_mul,sum_sub_distrib,← mul_sum,one] at fm gm
  have me : ∑ k ∈ s, (k:ℝ)*(f k/Z) = ∑ k ∈ s, (k:ℝ)*(p i).p k := by linarith
  let F := fun k => exp (-log Z) *
    count (probe A i) l u (bare p a i) (line (joinVec b (0 : Vec 1)) (direction r) k)
  have eq (k : ℤ) (_ : k ∈ s) : f k / Z = (p i).p k * F k := by
    rw [show f k = _ from sectionCount A p l u b a i k]
    unfold F
    rw [exp_neg,exp_log hp]; ring
  have t := (tagTU tu i).submatrix id (leftIx (n := n))
  have st := fun j => siteTilt (h.site j) (a j) (j=i)
  have cmp : ∑ k ∈ s, g k * (f k/Z) ≤ ∑ k ∈ s, g k * (p i).p k := by
    apply ratioOrder s _ _ F (h.positive i) eq _ _ one me hg
    · intro x y z hx hy
      simp only [F,mul_pos_iff_of_pos_left (exp_pos _)]
      exact lineInterval t st _ _ x y z hx hy
    · intro j
      unfold F
      rw [mul_mul_mul_comm,mul_pow,← sq]
      exact mul_le_mul_of_nonneg_left (lineLC t st _ _ j) (sq_nonneg _)
  simp only [← mul_div_assoc,← sum_div] at cmp ⊢
  rw [← sectionSum A p l u b a i (fun k => g k)]
  exact cmp

theorem finiteOrdered {A : Mat r n} (tu : A.IsTotallyUnimodular) {p : Fin n → Law}
    (hp : Bounded p) {b : Vec r} (hb : Central A p b) :
    ∃ q, MarginalOrder p q ∧
    (∃ d ≤ sharpCost A p, HasSum (fun x => relative (q x) (joint p x)) d) ∧ Witness A p b q := by
  obtain ⟨l,u,h⟩ := supportBox hp
  obtain ⟨a,m⟩ := h.optimizer tu hb
  let s := fiber A (Icc l u) b
  let Z := part A p l u b a
  have z : 0 < Z := h.partPos tu hb a
  let q (x : Vec n) := if x ∈ s then tilt p a x / Z else 0
  have onS (x) (hx : x ∈ s) : q x = tilt p a x / Z := if_pos hx
  have offS (x) (hx : x ∉ s) : q x = 0 := if_neg hx
  have tot : ∑ x ∈ s, q x = 1 := by
    rw [sum_congr rfl onS,← sum_div]
    exact div_self z.ne'
  have mean (i : Fin n) : ∑ x ∈ s, Trunc.x (p i) (x i) * q x = 0 := by
    rw [sum_congr rfl (fun x hx => congrArg (fun t => Trunc.x (p i) (x i) * t) (onS x hx))]
    simp only [← mul_div_assoc,← sum_div,s,stationary m,zero_div]
  have kl : ∃ d ≤ sharpCost A p, HasSum (fun x => relative (q x) (joint p x)) d := by
    refine ⟨∑ x ∈ s, relative (q x) (joint p x),?_,
      hasSum_sum_of_ne_finset_zero fun x hx => by simp [offS x hx,relative]⟩
    have E (x : Vec n) (hx : x ∈ s) : relative (q x) (joint p x) =
        (a ⬝ᵥ (liftV x - means p)) * q x - log Z * q x := by
      have v := h.jointPos (mem_filter.mp hx).1
      have e : q x / joint p x = exp (a ⬝ᵥ (liftV x - means p)) / Z := by
        rw [onS x hx,tilt]
        field_simp
      rw [relative,e,log_div (exp_pos _).ne' z.ne',log_exp]; ring
    rw [sum_congr rfl E,sum_sub_distrib,← mul_sum,tot,mul_one]
    have H : ∑ x ∈ s, (a ⬝ᵥ (liftV x - means p)) * q x = 0 := by
      simp only [dotProduct,sum_mul,mul_assoc]
      rw [sum_comm]
      exact sum_eq_zero fun i _ => by rw [← mul_sum]; exact mul_eq_zero_of_right _ (mean i)
    rw [H,zero_sub]
    exact h.sharpLog tu hb a
  refine ⟨q,?_,kl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i g hg _ v hv
    refine ⟨∑ x ∈ s, g (x i) * q x,?_,
      hasSum_sum_of_ne_finset_zero fun x hx => by rw [offS x hx,mul_zero]⟩
    rw [sum_congr rfl (fun x hx => congrArg (fun t => g (x i) * t) (onS x hx)),
      ← hv.tsum_eq,tsum_eq_sum (s := Icc (l i) (u i)) (fun k hk => by simp [h.outside i k hk])]
    exact h.tiltOrder tu hb m i hg
  · intro x; unfold q; split
    · exact div_nonneg (mul_nonneg (nn _ _) (exp_pos _).le) z.le
    · exact le_rfl
  · rw [← tot]
    exact hasSum_sum_of_ne_finset_zero offS
  · intro x hx; exact offS x fun e => hx (mem_filter.mp e).2
  · intro x hx; exact offS x fun e => (h.jointPos (mem_filter.mp e).1).ne' hx
  · intro i
    rw [← mean i]
    exact hasSum_sum_of_ne_finset_zero fun x hx => by rw [offS x hx,mul_zero]
  · intro i
    refine ⟨∑ x ∈ s, Trunc.x (p i) (x i)^2 * q x,?_,
      hasSum_sum_of_ne_finset_zero fun x hx => by rw [offS x hx,mul_zero]⟩
    rw [sum_congr rfl (fun x hx => congrArg (fun t => Trunc.x (p i) (x i)^2 * t) (onS x hx))]
    simp only [← mul_div_assoc,← sum_div,div_le_iff₀ z]
    exact h.tiltVariance tu hb m i
  · obtain ⟨d,hd,hs⟩ := kl
    refine ⟨d,hd.trans ?_,hs⟩
    have lt : 0 < constant := by unfold constant; positivity
    have le : constant ≤ 4*π*exp 1 := by
      unfold constant
      exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (by norm_num))
    unfold sharpCost entropyBound
    gcongr
end Mass
