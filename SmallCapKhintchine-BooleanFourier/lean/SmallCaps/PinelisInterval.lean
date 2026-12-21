import SmallCaps.Pinelis

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

/-! Exact equal-row envelope on half-open intervals. At the left endpoint
the weak equal-row supremum is at least the two-magnitude benchmark. -/

structure FailureInterval (n p q a m : ℕ) : Prop where
  sep : threshold p q < pinLevel n
  witness : 0 < m
  left : pinMass n ≤ maxTail false true (threshold p q)
  top : (a:ℝ)/2^m < pinMass n
  weak : ∀ t, threshold p q < t → t ≤ pinLevel n →
    maxTail false true t = (a:ℝ)/2^m ∧ upperTail (equalRow m) t = (a:ℝ)/2^m ∧
    pinMass n ≤ upperTail (pinRow n) t
  strict : ∀ t, threshold p q < t → t < pinLevel n →
    maxTail true true t = (a:ℝ)/2^m ∧ strictTail (equalRow m) t = (a:ℝ)/2^m ∧
    pinMass n ≤ strictTail (pinRow n) t

theorem flat_max_at {r : ℝ} (hm : 0 < m) (strict : Bool)
    (hl : r ≤ tailProb strict (equalRow m) t)
    (hu : ∀ i : ℕ, 0 < i → upperTail (equalRow i) t ≤ r) :
    maxTail strict true t = r ∧ tailProb strict (equalRow m) t = r := by
  have he : tailProb strict (equalRow m) t ∈ tailValues strict true t :=
    ⟨m,equalRow m,equalRow_unit hm,fun _ => rfl,rfl⟩
  have hb : ∀ z ∈ tailValues strict true t, z ≤ r := by
    rintro _ ⟨i,a,ha,h,rfl⟩
    rw [h rfl]
    exact (tail_sandwich strict _ _).2.trans (hu i (unit_size ha))
  exact ⟨le_antisymm (csSup_le ⟨_,he⟩ hb) (hl.trans (le_csSup ⟨_,hb⟩ he)),(hb _ he).antisymm hl⟩

theorem failure {p q a : ℕ} (hn : 3 ≤ n) (hp : 0 < p) (hq : 0 < q) (hj : 0 < j)
    (h : Plateau p q (numer n) n a m)
    (hl : (n+1)*2^j ≤ count p q j * 2^(n+1)) (hu : a*2^(n+1) < (n+1)*2^m) :
    FailureInterval n p q a m := by
  refine ⟨h.sep,h.width,?_,?_,?_,?_⟩
  · apply le_trans _ (flat_dom hj _)
    rw [row_count hp hq hj,pinMass,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · rw [pinMass,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hu
  · intro t ht he
    have hh := flat_max_at h.width false (h.last.ge.trans (monotone_level _ he)) (h.all t ht)
    exact ⟨hh.1,hh.2,(pin_prob hn).ge.trans (monotone_level _ he)⟩
  intro t ht he
  have hh := flat_max_at h.width true (h.last.ge.trans (strict_shift _ he)) (h.all t ht)
  exact ⟨hh.1,hh.2,(pin_prob hn).ge.trans (strict_shift _ he)⟩

theorem failure8 : FailureInterval 8 49 9 1 6 :=
  failure (j := 9) (by decide) (by decide) (by decide) (by decide)
    (by rw [show numer 8 = 44 by decide]; exact plateau8) (by decide +kernel) (by decide)

theorem failure9 : FailureInterval 9 32 5 35443 22 :=
  failure (j := 10) (by decide) (by decide) (by decide) (by decide)
    (by rw [show numer 9 = 58 by decide]; exact plateau9) (by decide +kernel) (by decide)

theorem failure10 : FailureInterval 10 81 11 2604551808 39 :=
  failure (j := 11) (by decide) (by decide) (by decide) (by decide)
    (by rw [show numer 10 = 74 by decide]; exact plateau10) (by decide +kernel) (by decide)

theorem failure11 : FailureInterval 11 25 3 23756367768 43 :=
  failure (j := 27) (by decide) (by decide) (by decide) (by decide)
    (by rw [show numer 11 = 92 by decide]; exact plateau11) (by decide +kernel) (by decide)

theorem failure12 : FailureInterval 12 289 31 217275915024 47 :=
  failure (j := 31) (by decide) (by decide) (by decide) (by decide)
    (by rw [show numer 12 = 112 by decide]; exact plateau12) (by decide +kernel) (by decide)

end SmallCaps.Binomial

