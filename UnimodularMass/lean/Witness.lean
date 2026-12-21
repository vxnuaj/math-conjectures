import Probe
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
open Finset Matrix Real Filter
open scoped Matrix Topology
namespace Mass
variable {n r : ℕ}

def entropyBound (A : Mat r n) (p : Fin n → Law) :=
  (log (S A p).det + r * log (4*π*exp 1))/2

def relative (q p : ℝ) := q * log (q / p)

/-- The centered moment equations specify the original means and bound the
coordinate variances. Absolute continuity handles zero reference atoms. -/
structure Witness (A : Mat r n) (p : Fin n → Law) (b : Vec r) (q : Vec n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ q x
  prob : HasSum q 1
  onFiber : ∀ x, A *ᵥ x ≠ b → q x = 0
  ac : ∀ x, joint p x = 0 → q x = 0
  mean : ∀ i, HasSum (fun x => Trunc.x (p i) (x i) * q x) 0
  variance : ∀ i, ∃ v ≤ (p i).variance, HasSum (fun x => Trunc.x (p i) (x i)^2 * q x) v
  entropy : ∃ d ≤ entropyBound A p, HasSum (fun x => relative (q x) (joint p x)) d

theorem finiteWitness {A : Mat r n} (tu : A.IsTotallyUnimodular) {p : Fin n → Law}
    (hp : Bounded p) {b : Vec r} (hb : Central A p b) :
    ∃ q, Witness A p b q := by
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
  refine ⟨q,?_,?_,?_,?_,?_,?_,?_⟩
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
  · refine ⟨∑ x ∈ s, relative (q x) (joint p x),?_,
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
    rw [H,zero_sub,entropyBound,show 4*π*exp 1 = 2*(2*π*exp 1) by ring,
      log_mul (by norm_num) (by positivity)]
    have e := h.logBound tu hb a
    unfold SupportBox.budget at e
    unfold Z; linarith

theorem seriesLimit {ι : Type} {f : ℕ → ι → ℝ} {g : ι → ℝ} {C : ℕ → ℝ} {B : ℝ}
    (hn : ∀ k i, 0 ≤ f k i)
    (bound : ∀ k, ∃ v ≤ C k, HasSum (f k) v)
    (lim : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (g i)))
    (costLim : Tendsto C atTop (𝓝 B)) :
    ∃ v ≤ B, HasSum g v := by
  have h : 0 ≤ g := fun i => ge_of_tendsto (lim i) (Eventually.of_forall fun k => hn k i)
  have e (s : Finset ι) : ∑ i ∈ s, g i ≤ B := by
    apply le_of_tendsto_of_tendsto (tendsto_finsetSum s (fun i _ => lim i)) costLim
    filter_upwards with k
    obtain ⟨v,hv,H⟩ := bound k
    exact (H.summable.sum_le_tsum s fun i _ => hn k i).trans (H.tsum_eq.le.trans hv)
  have S := summable_of_sum_le h e
  exact ⟨_,S.tsum_le_of_sum_le e,S.hasSum⟩

def divergenceTerm (q p : ℝ) := relative q p + p - q

theorem divergenceNN {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (ac : p = 0 → q = 0) :
    0 ≤ divergenceTerm q p := by
  rcases hq.eq_or_lt with e|g
  · simpa [divergenceTerm,relative,← e]
  have h : 0 < p := hp.lt_of_ne fun e => g.ne' (ac e.symm)
  have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h g)) hq
  rw [mul_sub,mul_one,mul_div_cancel₀ _ g.ne',log_div h.ne' g.ne'] at H
  rw [divergenceTerm,relative,log_div g.ne' h.ne']
  linarith

theorem divergenceLim {q p : ℝ} {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 q)) (hg : Tendsto g atTop (𝓝 p))
    (hp : p ≠ 0) :
    Tendsto (fun k => divergenceTerm (f k) (g k)) atTop (𝓝 (divergenceTerm q p)) := by
  have e (x y : ℝ) (hy : y ≠ 0) : divergenceTerm x y =
      x * log x - x * log y + y - x := by
    by_cases hx : x = 0
    · simp [hx,divergenceTerm,relative]
    rw [divergenceTerm,relative,log_div hx hy]; ring
  rw [e _ _ hp]
  refine (((((continuous_mul_log.tendsto q).comp hf).sub
    (hf.mul (hg.log hp))).add hg).sub hf).congr' ?_
  filter_upwards [hg.eventually_ne hp] with k hk
  exact (e _ _ hk).symm

theorem entropyLimit {ι : Type} {q p : ι → ℝ} {f g : ℕ → ι → ℝ} {C : ℕ → ℝ} {B : ℝ}
    (qsum : HasSum q 1) (psum : HasSum p 1)
    (fnn : ∀ k x, 0 ≤ f k x) (gnn : ∀ k x, 0 ≤ g k x)
    (fac : ∀ k x, g k x = 0 → f k x = 0)
    (gac : ∀ k x, p x = 0 → g k x = 0)
    (fs : ∀ k, HasSum (f k) 1) (gs : ∀ k, HasSum (g k) 1)
    (fl : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (q x)))
    (gl : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (p x)))
    (bd : ∀ k, ∃ v ≤ C k, HasSum (fun x => relative (f k x) (g k x)) v)
    (cl : Tendsto C atTop (𝓝 B)) :
    ∃ v ≤ B, HasSum (fun x => relative (q x) (p x)) v := by
  have lim (x) : Tendsto (fun k => divergenceTerm (f k x) (g k x)) atTop
      (𝓝 (divergenceTerm (q x) (p x))) := by
    by_cases h : p x = 0
    · have z (k) := fac k x (gac k x h)
      have e : q x = 0 := tendsto_nhds_unique (fl x) (by simp only [z]; exact tendsto_const_nhds)
      simp only [e,h,z,fun k => gac k x h]
      exact tendsto_const_nhds
    exact divergenceLim (fl x) (gl x) h
  have e (k) : ∃ v ≤ C k, HasSum (fun x => divergenceTerm (f k x) (g k x)) v := by
    obtain ⟨v,hv,H⟩ := bd k
    exact ⟨v,hv,by simpa only [divergenceTerm,add_sub_cancel_right] using (H.add (gs k)).sub (fs k)⟩
  obtain ⟨v,hv,H⟩ := seriesLimit (fun k x => divergenceNN (fnn k x) (gnn k x) (fac k x)) e lim cl
  refine ⟨v,hv,?_⟩
  simpa only [divergenceTerm,sub_add_cancel,add_sub_cancel_right] using (H.add qsum).sub psum

end Mass
