import SmallCaps.PinelisInterval

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV Filter Topology
variable {n m p q a : ℕ} {x t : ℝ}

/-! Interior levels admit both the mid-tail test and perturbations
of the magnitudes prior to normalization. -/

def midTail (b : Vec n) (t : ℝ) := (upperTail b t + strictTail b t)/2

theorem FailureInterval.mid (h : FailureInterval n p q a m)
    (hl : threshold p q < t) (hr : t < pinLevel n) :
    midTail (equalRow m) t = (a:ℝ)/2^m ∧
    (∀ d : ℕ, 0 < d → midTail (equalRow d) t ≤ (a:ℝ)/2^m) ∧
    (a:ℝ)/2^m < pinMass n ∧ pinMass n ≤ midTail (pinRow n) t := by
  obtain ⟨hw,he,hp⟩ := h.weak t hl hr.le
  obtain ⟨_,hs,hc⟩ := h.strict t hl hr
  unfold midTail
  refine ⟨by rw [he,hs]; ring,?_,h.top,by linarith only [hp,hc]⟩
  intro d hd
  have hu := flat_dom hd t
  rw [hw] at hu
  have hl' : strictTail (equalRow d) t ≤ upperTail (equalRow d) t :=
    (tail_sandwich true _ _).2
  linarith only [hu,hl']

def rescale (b : Vec n) : Vec n := fun i => b i / √(normSq b)

theorem rescale_near {b : Vec n} (hb : normSq b = 1) (ht : t < x) :
    ∀ᶠ c in 𝓝 b, normSq (rescale c) = 1 ∧ upperTail b x ≤ strictTail (rescale c) t := by
  have hh : Continuous (normSq (n := n)) := by unfold normSq; fun_prop
  have hpos : ∀ᶠ c in 𝓝 b, 0 < normSq c :=
    hh.continuousAt.eventually_const_lt (hb ▸ zero_lt_one)
  have hr : rescale b = b := by funext i; simp [rescale,hb]
  have hf : ContinuousAt rescale b := by
    have hn : √(normSq b) ≠ 0 := by simp [hb]
    exact continuousAt_pi.mpr fun i =>
      (continuous_apply i).continuousAt.div hh.continuousAt.sqrt hn
  have hj : ∀ᶠ c in 𝓝 b, ∀ y : Cube n, x ≤ lin b y → t < lin (rescale c) y := by
    rw [eventually_all]
    intro y
    by_cases hy : x ≤ lin b y
    · have he : Continuous (fun c : Vec n => lin c y) := by unfold lin; fun_prop
      have hz := (he.continuousAt.comp hf).eventually_const_lt
        (show t < lin (rescale b) y by rw [hr]; exact ht.trans_le hy)
      exact hz.mono fun c hc _ => hc
    exact Eventually.of_forall fun _ h => False.elim (hy h)
  filter_upwards [hpos,hj] with c hc hi
  constructor
  · rw [normSq]
    simp only [rescale,div_pow,sq_sqrt hc.le,← Finset.sum_div]
    exact div_self hc.ne'
  apply E_le
  intro y
  by_cases hy : x ≤ lin b y
  · simp [hy,hi y hy]
  simp only [if_neg hy]
  split <;> norm_num

theorem pin_robust (hn : 3 ≤ n) (ht : t < pinLevel n) :
    ∀ᶠ c in 𝓝 (pinRow n), normSq (rescale c) = 1 ∧ pinMass n ≤ strictTail (rescale c) t := by
  rw [← pin_prob hn]
  exact rescale_near (pin_unit (by omega)) ht

end SmallCaps.Binomial
