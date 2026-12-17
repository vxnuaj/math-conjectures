/- An exact reduction of the original k=3 question. Only two restricted JS
   hypotheses suffice on this route. -/
import Msverify.K3.Live.JointCarrier
import Msverify.K3.Live.Direct

namespace Msverify.K3.EqualTop

open C1

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

noncomputable def tie (K : K3Instance tail head) : K3Instance tail head where
  source := K.source
  terminal := K.terminal
  demand := fun i => if i = 0 then K.d2 else K.demand i
  dag := K.dag
  terminal_ne_source := K.terminal_ne_source
  demand_pos := by
    intro i
    split
    · exact K.d2_pos
    · exact K.demand_pos i
  demand_order₁₂ := le_rfl
  demand_order₂₃ := K.demand_order₂₃

theorem one (K : K3Instance tail head) (he : K.d1 = K.d2) : K.q = 1 := by
  have h : K.q < 2 := Int.floor_lt.mpr (by
    push_cast
    rw [he]
    exact (div_lt_iff₀ K.e2_pos).mpr K.d2_lt_two_c)
  have := K.one_le_q
  omega

variable (X : K3FractionalFlow tail head I)

noncomputable def reduced : K3FractionalFlow tail head (tie I) where
  commodity i a := (tie I).demand i * X.normalized i a
  nonneg i a := mul_nonneg ((tie I).demand_pos i).le (X.normalized_nonneg i a)
  divergence i v := by
    rw [div_const_mul,X.div_normalized,realEndpointBalance_mul,mul_one]
    rfl

theorem mass (a : A) : (reduced X).aggregate a = ForcedFull.mass X a := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three,ForcedFull.mass_eq]
  change I.d2 * X.normalized 0 a + I.d2 * X.normalized 1 a + I.d3 * X.normalized 2 a = _
  rw [X.commodity_eq_demand_mul_normalized 2 a]
  unfold K3Instance.d3
  ring

theorem transfer (p : Routing tail head I.source I.terminal)
    (h : FinalGood tail head (reduced X) p) : FinalGood tail head X p := by
  intro a
  have H := abs_le.mp (h a)
  rw [mass,ForcedFull.mass,routingLoad,Fin.sum_univ_three] at H
  change -I.d2 ≤ I.d2 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - _ ∧
    I.d2 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - _ ≤ I.d2 at H
  have hl := mul_nonneg (sub_nonneg.mpr I.d2_le_d1) (X.normalized_nonneg 0 a)
  have hu := mul_le_mul_of_nonneg_left (X.windows.normalized_bounds 0 a).2
    (sub_nonneg.mpr I.d2_le_d1)
  rw [abs_le,routingLoad,Fin.sum_univ_three]
  change -I.d1 ≤ I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - _ ∧
    I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - _ ≤ I.d1
  rcases (p 0).flow_eq_zero_or_one a with hq|hq <;> rw [hq] at H ⊢ <;>
    push_cast at H ⊢ <;> constructor <;> linarith [I.d2_le_d1]

def Tied : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (K : K3Instance tail head) (Y : K3FractionalFlow tail head K),
    Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 →
    ∃ r : Routing tail head K.source K.terminal, FinalGood tail head Y r

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem order (K : K3Instance tail head) : Antitone K.demand := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  fin_cases i
  · exact K.demand_order₁₂
  · exact K.demand_order₂₃

theorem iff_tied : ThreeDemands ↔ Tied := by
  constructor
  · intro h V A fv fa ev ea u v K Y ht _ _
    obtain ⟨p,hp⟩ := h V A u v K.source K.terminal K.demand Y.aggregate
      ((ranked_iff_acyclic u v).mp K.dag) ht K.terminal_ne_source K.demand_pos
      ((equationOne_iff ht K.terminal_ne_source).mpr (Y.isFractional u v))
    refine ⟨p,fun a => abs_le.mpr ?_⟩
    specialize hp a
    rw [largest_eq_of_sorted (order K)] at hp
    change _ - K.d1 ≤ _ ∧ _ ≤ _ + K.d1 at hp
    constructor <;> linarith
  · intro h V A fv fa ev ea u v s t d x hac ht hne hd hx
    have hf := (equationOne_iff ht hne).mp hx
    obtain ⟨σ,hs⟩ := exists_sort d
    let K : K3Instance u v :=
      ⟨s,t ∘ σ,d ∘ σ,(ranked_iff_acyclic u v).mpr hac,fun i => hne (σ i),
        fun i => hd (σ i),hs (by decide),hs (by decide)⟩
    have flow : FractionalMultiflow u v s (t ∘ σ) (d ∘ σ) x := by
      refine ⟨hf.1,fun w => ?_⟩
      rw [permute_balance,hf.2]
    obtain ⟨Y,hY⟩ := (K.fractional_iff_exists_aggregate u v x).mp flow
    have hh : ∃ r : Routing u v K.source K.terminal, FinalGood u v Y r := by
      by_cases ho : K.OpenRegime
      · obtain ⟨r,hr⟩ := h V A u v (tie K) (reduced Y) (ht.comp σ.injective) ho rfl
        exact ⟨r,transfer Y r hr⟩
      · have hdiv := not_not.mp (mt K.open_iff_not_divisible.mpr ho)
        exact EstablishedBounds.three_divisible u v K.dag K.terminal_ne_source K.demand_pos
          (order K) (Y.isFractional u v) hdiv
    obtain ⟨r,hr⟩ := hh
    obtain ⟨p,hp⟩ := unpermute (d := d) σ r
    refine ⟨p,fun a => ?_⟩
    rw [hp,sorted_maximum hs,← hY]
    have hb : |routingLoad u v (d ∘ σ) r a - Y.aggregate a| ≤ (d ∘ σ) 0 := hr a
    have := abs_le.mp hb
    constructor <;> linarith

/-- Only two restricted branches suffice for discrepancy. -/
theorem two_suffice
    (h1 : ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (u v : A → V) (K : K3Instance u v) (Y : K3FractionalFlow u v K),
      Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 → K.m = 1 → Live.Common Y)
    (h2 : ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (u v : A → V) (K : K3Instance u v) (Y : K3FractionalFlow u v K),
      Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 → 2 ≤ K.m → JS.At Y) :
    ThreeDemands := by
  apply iff_tied.mpr
  intro V A fv fa ev ea u v K Y ht ho he
  apply JS.finalGood
  by_cases hm : K.m = 1
  · exact (Live.equal_largest Y hm (one K he) he).mp (h1 V A u v K Y ht ho he hm)
  have := K.one_le_m
  exact h2 V A u v K Y ht ho he (by omega)

/-- Target left by the direct rounding, with the original discrepancy conclusion. -/
def Band : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (K : K3Instance u v) (Y : K3FractionalFlow u v K),
    Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 →
    (∃ a, K.d2 + K.d3 < Y.aggregate a ∧ Y.aggregate a < 2 * K.d2) →
    ∃ r : Routing u v K.source K.terminal, FinalGood u v Y r

theorem iff_band : ThreeDemands ↔ Band := by
  rw [iff_tied]
  constructor
  · exact fun h V A _ _ _ _ u v K Y ht ho he _ => h V A u v K Y ht ho he
  intro h V A fv fa ev ea u v K Y ht ho he
  by_cases hb : ∃ a, K.d2 + K.d3 < Y.aggregate a ∧ Y.aggregate a < 2 * K.d2
  · exact h V A u v K Y ht ho he hb
  apply Direct.outside_band Y
  intro a ha
  by_contra! hh
  exact hb ⟨a,by linarith,by linarith⟩

/-- This sufficient condition restricts the total. It is not assumed necessary. -/
theorem of_cut_selection
    (h : ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (u v : A → V) (K : K3Instance u v) (Y : K3FractionalFlow u v K),
      Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 →
      (∃ a, K.d2 + K.d3 < Y.aggregate a ∧ Y.aggregate a < 2 * K.d2) →
      ∃ N, Direct.Rounded Y N ∧
        ExternalInputs.STCutCondition u v K.source (K.terminal 2) 1 (Direct.available Y N)) :
    ThreeDemands := by
  apply iff_band.mpr
  intro V A fv fa ev ea u v K Y ht ho he hb
  obtain ⟨N,hN,hC⟩ := h V A u v K Y ht ho he hb
  obtain ⟨p,_,hp⟩ := hN.cut_iff.mpr hC
  exact ⟨p,hp⟩


end Msverify.K3.EqualTop
