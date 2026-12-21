/- Doubling every heavy arc can be impossible even when direct rounding succeeds. -/
import Msverify.K3.Live.Direct

namespace Msverify.K3.Direct.Heavy

open Q2.JointFractional ExternalInputs

abbrev V := Fin 7
abbrev A := Fin 8
def tail : A → V := ![0,0,1,1,2,2,3,3]
def head : A → V := ![1,2,2,3,3,6,4,5]
def t : Fin 3 → V := ![4,5,6]
def d : Fin 3 → ℤ := ![5,5,2]
def twice : Fin 3 → A → ℤ :=
  ![![5,5,0,5,5,0,10,0], ![10,0,10,0,10,0,0,10], ![0,4,0,0,0,4,0,0]]
def mass : A → ℤ := ![15,9,10,5,15,4,10,10]
def count : A → ℤ := ![2,1,1,1,1,1,1,1]

noncomputable section

def K : K3Instance tail head where
  source := 0
  terminal := t
  demand := fun i => d i
  dag := ⟨Fin.val,by decide⟩
  terminal_ne_source := by decide
  demand_pos i := by exact_mod_cast (show ∀ j, 0 < d j by decide) i
  demand_order₁₂ := by exact_mod_cast (show d 1 ≤ d 0 by decide)
  demand_order₂₃ := by exact_mod_cast (show d 2 ≤ d 1 by decide)

def X : K3FractionalFlow tail head K where
  commodity i e := (1/2) * twice i e
  nonneg i e := mul_nonneg (by norm_num)
    (by exact_mod_cast (show ∀ j a, 0 ≤ twice j a by decide) i e)
  divergence i v := by
    have h : ∀ j w, div tail head (twice j) w = endpointBalance 0 (t j) (2*d j) w := by
      decide +kernel
    rw [div_const_mul,div_intCast,h]
    simp only [K,endpointBalance,realEndpointBalance]
    split_ifs <;> push_cast <;> ring

theorem data (e : A) : X.aggregate e = (mass e : ℝ)/2 := by
  have h : (twice 0 e : ℝ) + twice 1 e + twice 2 e = mass e := by
    exact_mod_cast (show ∀ a, twice 0 a + twice 1 a + twice 2 a = mass a by decide) e
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three,← h]
  change (1/2:ℝ)*twice 0 e + (1/2)*twice 1 e + (1/2)*twice 2 e = _
  ring

theorem band (e : A) (he : mass e = 15) :
    K.d2 + K.d3 < X.aggregate e ∧ X.aggregate e < 2*K.d2 := by
  rw [data,he]
  change ((5:ℤ):ℝ) + (2:ℤ) < ((15:ℤ):ℝ)/2 ∧ ((15:ℤ):ℝ)/2 < 2*((5:ℤ):ℝ)
  norm_num

theorem regime : Function.Injective K.terminal ∧ K.OpenRegime ∧ K.d1 = K.d2 ∧
    (∃ e, K.d2 + K.d3 < X.aggregate e ∧ X.aggregate e < 2*K.d2) ∧
    ∀ e, 0 < X.aggregate e := by
  refine ⟨fun i j => (show ∀ i j, t i = t j → i = j by decide) i j,?_,rfl,⟨0,band 0 rfl⟩,?_⟩
  · change (0:ℝ) < (5:ℤ) - (⌊((5:ℤ):ℝ) / (2:ℤ)⌋:ℝ) * (2:ℤ)
    norm_num
  · intro e
    rw [data]
    exact div_pos (by exact_mod_cast (show ∀ a, 0 < mass a by decide) e) (by norm_num)

/-- The cut {1,3} contains neither the source nor any terminal. -/
theorem entries {N : A → ℤ} (h : Rounded X N) : N 0 + N 4 ≤ 3 := by
  have hc := crossing_identity tail head N {1,3}
  rw [Finset.sum_insert (by decide),Finset.sum_singleton,h.divs,h.divs,
      show allBalance K.source K.terminal 1 = 0 by decide,
      show allBalance K.source K.terminal 3 = 0 by decide,
      show outCut tail head {1,3} = {2,6,7} by decide +kernel,
      show inCut tail head {1,3} = {0,4} by decide +kernel,
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,
      Finset.sum_insert (by decide),Finset.sum_singleton] at hc
  have limit (e : A) (he : mass e = 10) : N e ≤ 1 := by
    apply (h.thresholds e).1
    rw [data,he]
    norm_num [K3Instance.d2,K,d]
  have := limit 2 rfl
  have := limit 6 rfl
  have := limit 7 rfl
  omega

theorem impossible : ¬ ∃ N, Rounded X N ∧
    ∀ e, K.d2 + K.d3 < X.aggregate e → 2 ≤ N e := by
  rintro ⟨N,h,hh⟩
  have h₀ := hh 0 (band 0 rfl).1
  have h₄ := hh 4 (band 4 rfl).1
  have := entries h
  omega

theorem refutation : ¬ ∀ (W E : Type) [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
    (u v : E → W) (I : K3Instance u v) (Y : K3FractionalFlow u v I),
    Function.Injective I.terminal → I.OpenRegime → I.d1 = I.d2 →
    (∃ e, I.d2 + I.d3 < Y.aggregate e ∧ Y.aggregate e < 2*I.d2) →
    ∃ N, Rounded Y N ∧ ∀ e, I.d2 + I.d3 < Y.aggregate e → 2 ≤ N e := by
  intro h
  obtain ⟨ht,ho,he,hb,_⟩ := regime
  exact impossible (h V A tail head K X ht ho he hb)

def route : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[0,3,6],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,2,4,7],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[1,5],by decide,by decide,rfl,rfl,by decide,by decide⟩

theorem loads : pathLoad route = count := funext (by decide)

theorem rounded : Rounded X count := by
  refine ⟨fun e => ?_,fun v => by rw [← loads,div_pathLoad]⟩
  have he : z X e = (mass e : ℝ)/10 := by
    rw [z,ForcedFull.mass,data]
    norm_num [K3Instance.d1,K3Instance.d2,K,d]
    ring
  rw [he,Int.floor_le_iff,Int.le_ceil_iff,div_lt_iff₀ (by norm_num : (0:ℝ)<10),
      lt_div_iff₀ (by norm_num : (0:ℝ)<10)]
  exact_mod_cast (show ∀ a, mass a < (count a+1)*10 ∧ (count a-1)*10 < mass a by decide) e

theorem success : FinalGood tail head X route := by
  intro e
  rw [data,routingLoad,Fin.sum_univ_three]
  change |(d 0 : ℝ)*(route 0).flow e + d 1*(route 1).flow e +
    d 2*(route 2).flow e - (mass e : ℝ)/2| ≤ (d 0 : ℝ)
  have h : |2 * ((d 0 : ℝ)*(route 0).flow e + d 1*(route 1).flow e +
      d 2*(route 2).flow e) - mass e| ≤ 2 * (d 0 : ℝ) := by
    exact_mod_cast (show ∀ a, |2 * (d 0*(route 0).flow a + d 1*(route 1).flow a +
      d 2*(route 2).flow a) - mass a| ≤ 2 * d 0 by decide) e
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h]

theorem cut : STCutCondition tail head K.source (K.terminal 2) 1 (available X count) :=
  rounded.cut_iff.mp ⟨route,loads,success⟩

end
end Msverify.K3.Direct.Heavy
