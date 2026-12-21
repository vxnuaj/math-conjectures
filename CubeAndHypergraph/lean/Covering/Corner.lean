import Covering.Words

/-! Excluding a single intermediate tilt forces a corner of the true
minimized rate. The argument uses compactness and two supporting slopes. -/
open Real Finset Filter Set Topology
noncomputable section
namespace Covers.Product
open Tilt

variable {W J : Type} [Fintype J] [DecidableEq W] [Fintype W] [Nonempty J]
    (G : J → Finset W)

def optimal (t z : ℝ) :=
  z ∈ Icc (0:ℝ) 1 ∧ ∃ f, proper G f ∧ objective G t f z = rate G t

theorem optimal_exists (t : ℝ) : ∃ z, optimal G t z := by
  obtain ⟨f,hf,z,hz,he⟩ := (rate_spec G t).1
  exact ⟨z,hz,f,hf,he⟩

lemma rate_sub (s t : ℝ) : rate G s - rate G t ≤ |s-t| := by
  obtain ⟨f,hf,z,hz,he⟩ := (rate_spec G t).1
  have hu := (rate_spec G s).2 f hf z hz
  have h : z*(t-s) ≤ |t-s| :=
    (le_abs_self _).trans (by rw [abs_mul,abs_of_nonneg hz.1]
                              exact mul_le_of_le_one_left (abs_nonneg _) hz.2)
  unfold objective at he hu
  rw [abs_sub_comm]
  linarith

lemma rate_cont : Continuous (rate G) := by
  suffices h : LipschitzWith 1 (rate G) from h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  exact ⟨by linarith [rate_sub G t s,abs_sub_comm t s],rate_sub G s t⟩

lemma optimal_closed (s t : ℝ) (B : Set ℝ) (hb : IsCompact B) :
    IsClosed {x | x ∈ Icc s t ∧ ∃ z ∈ B, optimal G x z} := by
  classical
  let D := Icc s t ×ˢ (B ∩ Icc (0:ℝ) 1)
  have hd : IsCompact D := isCompact_Icc.prod (hb.inter_right isClosed_Icc)
  let U (f : admissible G) :=
    Prod.fst '' (D ∩ {p : ℝ × ℝ | objective G p.1 f.val p.2 = rate G p.1})
  have he : {x | x ∈ Icc s t ∧ ∃ z ∈ B, optimal G x z} = ⋃ f, U f := by
    ext x
    constructor
    · rintro ⟨hx,z,hz,hu,f,hf,he⟩
      exact mem_iUnion.mpr ⟨⟨f,mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩,
        (x,z),⟨⟨hx,hz,hu⟩,he⟩,rfl⟩
    intro hx
    obtain ⟨f,⟨x,z⟩,⟨⟨h,hz,hu⟩,he⟩,rfl⟩ := mem_iUnion.mp hx
    exact ⟨h,z,hz,hu,f.val,(mem_filter.mp f.property).2,he⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  intro f
  have hc : Continuous (fun p : ℝ × ℝ => objective G p.1 f.val p.2) :=
    (((Z_cont _).log fun _ => (Z_pos ..).ne').comp continuous_snd).sub
      (continuous_snd.mul continuous_fst)
  exact ((hd.inter_right (isClosed_eq hc ((rate_cont G).comp continuous_fst))).image
    continuous_fst).isClosed

variable {G} {a b s t u : ℝ} {f g : W → W}

lemma optimal.derivative (h : optimal G t a) (hd : DifferentiableAt ℝ (rate G) t) :
    deriv (rate G) t = -a := by
  obtain ⟨ha,f,hf,he⟩ := h
  let B := log (Z (logMultiplicity G f) a)
  have hmin : IsLocalMin (fun x => (B-a*x)-rate G x) t := by
    refine Eventually.of_forall fun x => ?_
    change objective G t f a - rate G t ≤ objective G x f a - rate G x
    rw [he,sub_self]
    exact sub_nonneg.mpr ((rate_spec G x).2 _ hf _ ha)
  have de := ((hasDerivAt_const t B).sub ((hasDerivAt_id' t).const_mul a)).sub hd.hasDerivAt
  have heq := hmin.hasDerivAt_eq_zero de
  linarith

def corner (G : J → Finset W) (t : ℝ) :=
  (∃ x y, x < y ∧ optimal G t x ∧ optimal G t y) ∧ ¬DifferentiableAt ℝ (rate G) t

lemma Rigid.only (h : Rigid G s a f) (hx : optimal G s u) : u = a := by
  obtain ⟨hu,g,hg,he⟩ := hx
  exact ((h.exact_rate.2 _ hg _ hu).mp he).1

theorem skipped (hl : Rigid G s a f) (hr : Rigid G t b g) (ha : a < u)
    (hb : u < b) (skip : ∀ r, ¬optimal G r u) :
    ∃ r ∈ Ioo s t, corner G r ∧ ∃ x y, x < u ∧ u < y ∧ optimal G r x ∧ optimal G r y := by
  have hst := (hl.ordered hr (ha.trans hb)).le
  let A := {r | r ∈ Icc s t ∧ ∃ z ∈ Icc (0:ℝ) u, optimal G r z}
  let B := {r | r ∈ Icc s t ∧ ∃ z ∈ Icc u (1:ℝ), optimal G r z}
  have h : Icc s t ⊆ A ∪ B := by
    intro r hr'
    obtain ⟨z,hz⟩ := optimal_exists G r
    rcases le_total z u with h|h
    · exact .inl ⟨hr',z,⟨hz.1.1,h⟩,hz⟩
    exact .inr ⟨hr',z,⟨h,hz.1.2⟩,hz⟩
  have hs : (Icc s t ∩ A).Nonempty :=
    ⟨s,⟨le_rfl,hst⟩,⟨le_rfl,hst⟩,a,⟨hl.interior.1.le,ha.le⟩,Ioo_subset_Icc_self hl.interior,
      f,hl.legal,hl.exact_rate.1⟩
  have ht : (Icc s t ∩ B).Nonempty :=
    ⟨t,⟨hst,le_rfl⟩,⟨hst,le_rfl⟩,b,⟨hb.le,hr.interior.2.le⟩,Ioo_subset_Icc_self hr.interior,
      g,hr.legal,hr.exact_rate.1⟩
  obtain ⟨r,hm,⟨_,x,hx,ho⟩,_,y,hy,hp⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc A B (optimal_closed G s t _ isCompact_Icc)
      (optimal_closed G s t _ isCompact_Icc) h hs ht
  have h₁ := hx.2.lt_of_ne (fun e => skip r (e ▸ ho))
  have h₂ := hy.1.lt_of_ne (fun e => skip r (e.symm ▸ hp))
  have h₃ := h₁.trans h₂
  refine ⟨r,⟨hm.1.lt_of_ne ?_,hm.2.lt_of_ne ?_⟩,
    ⟨⟨x,y,h₃,ho,hp⟩,?_⟩,x,y,h₁,h₂,ho,hp⟩
  · rintro rfl
    exact (ha.trans h₂).ne (hl.only hp).symm
  · rintro rfl
    exact (h₁.trans hb).ne (hr.only ho)
  · intro hd
    linarith [ho.derivative hd,hp.derivative hd]

end Covers.Product
