/- K28. A prescribed third path can have a forcing cut with one thin exit.
   Both instances have positive aggregate support and sink destinations. -/
import Msverify.K3.Core.CapControls
import Msverify.K3.Core.ThinLoss
import Msverify.K3.Core.SingleCap
import Msverify.Foundations.Certificates

namespace Msverify.K3.ZOutside

abbrev V := Fin 7
abbrev A := Fin 9

def t : Fin 3 → V := ![4,5,6]
def tail (b : Bool) : A → V := ![0,0,1,0,2,2,3,3,if b then 2 else 0]
def head : A → V := ![2,1,2,4,5,3,4,6,6]
def c (b : Bool) : ℤ := if b then 12 else 6
def d (b : Bool) : Fin 3 → ℤ := ![2*c b,c b+5,6]
def amounts (b : Bool) : Fin 3 → A → ℤ :=
  ![![4,0,0,2*c b-4,0,4,4,0,0],
    ![c b+5,0,0,0,c b+5,0,0,0,0],
    ![if b then 5 else 0,1,1,0,0,1,0,1,5]]

def route : Fin 3 → A → ℤ :=
  ![![0,0,0,1,0,0,0,0,0], ![1,0,0,0,1,0,0,0,0], ![0,1,1,0,0,1,0,1,0]]
def alt (b : Bool) : A → ℤ := ![if b then 1 else 0,0,0,0,0,0,0,0,1]
def n : A → ℤ := ![2,0,0,1,1,1,1,0,0]
def other (b : Bool) : A → ℤ := if b then ![1,0,0,2,1,0,0,0,0] else n
def S (b : Bool) : Finset V := if b then {2,5,6} else {2,5}

noncomputable section
variable (b : Bool)

def K : K3Instance (tail b) head where
  source := 0
  terminal := t
  demand := fun i => d b i
  dag := ⟨Fin.val,by cases b <;> decide⟩
  terminal_ne_source := by decide
  demand_pos := by
    intro i
    exact_mod_cast (show ∀ b i, 0 < d b i by decide) b i
  demand_order₁₂ := by exact_mod_cast (show ∀ b, d b 1 ≤ d b 0 by decide) b
  demand_order₂₃ := by exact_mod_cast (show ∀ b, d b 2 ≤ d b 1 by decide) b

theorem regime :
    (K b).m = (if b then 2 else 1) ∧ (K b).c = (c b : ℝ) ∧ (K b).q = 2 ∧
    (K b).rho1 = 0 ∧ (K b).rho2 = 5 ∧ (K b).OpenRegime := by
  have h3 : (K b).d3 = 6 := by change ((6:ℤ):ℝ) = 6; norm_num
  unfold K3Instance.OpenRegime K3Instance.rho1 K3Instance.rho2 K3Instance.e1
    K3Instance.q K3Instance.c K3Instance.e2 K3Instance.m
  rw [h3]
  cases b <;> norm_num [K3Instance.OpenRegime,K3Instance.rho1,K3Instance.rho2,K3Instance.e1,
    K3Instance.c,K3Instance.q,K3Instance.e2,K3Instance.e3,K3Instance.m,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K,d,c]

def X : K3FractionalFlow (tail b) head (K b) where
  commodity i a := amounts b i a
  nonneg i a := by exact_mod_cast (show ∀ b i a, 0 ≤ amounts b i a by decide) b i a
  divergence i v := by
    have h : ∀ b i v, div (tail b) head (amounts b i) v =
        endpointBalance 0 (t i) (d b i) v := by decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

def sum (a : A) := amounts b 0 a + amounts b 1 a + amounts b 2 a

theorem sum_eq (a : A) : (X b).aggregate a = (sum b a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  unfold sum
  push_cast
  rfl

theorem support (a : A) : 0 < (X b).aggregate a := by
  rw [sum_eq]
  exact_mod_cast (show ∀ b a, 0 < sum b a by decide) b a

theorem thin (a : A) : (X b).Thin a ↔ sum b a < 6 := by
  unfold K3FractionalFlow.Thin
  rw [sum_eq]
  change (sum b a : ℝ) < ((6 : ℤ) : ℝ) ↔ _
  exact_mod_cast Iff.rfl

theorem paths (f : A → ℤ) (h : f = route 2 ∨ f = alt b) :
    ∃ P : DirectedPath (tail b) head (K b).source ((K b).terminal 2), ∀ a, f a = P.flow a := by
  apply exists_directedPath_eq_integerUnitFlow (tail b) head
    ((K b).terminal_ne_source 2) (K b).dag
  all_goals rcases h with rfl|rfl <;> cases b <;> decide +kernel

variable (P : DirectedPath (tail b) head (K b).source ((K b).terminal 2))

theorem exact_lower (a : A) :
    (X b).discountedLower P a =
      ⌈max 0 (((sum b a : ℝ) - 6 * P.flow a) - c b) / (c b : ℝ)⌉ := by
  have hm := (regime b).2.2.2.1
  have he : (K b).e3 = 6 := by change ((6:ℤ):ℝ) = 6; norm_num
  have hr := (X b).windows.load_difference a
  rw [hm,zero_mul,zero_add] at hr
  have hw : (X b).lowerWindow a = (K b).rho2 * (X b).normalized 1 a := by
    rw [K3FractionalFlow.lowerWindow,hm,zero_mul,sub_zero,
      max_eq_left (mul_nonneg (K b).rho2_nonneg ((X b).normalized_nonneg 1 a))]
  rw [K3FractionalFlow.discountedLower,K3FractionalFlow.discountedLoad,hw,he,(regime b).2.1]
  rw [sum_eq] at hr
  have e : (X b).roundedAggregate a - 6 * P.flow a + (K b).rho2 * (X b).normalized 1 a =
      sum b a - 6 * (P.flow a : ℝ) := by linarith
  rw [e]

theorem lower_le (a : A) (k : ℤ) (hk : 0 ≤ k) :
    (X b).discountedLower P a ≤ k ↔ sum b a - 6 * P.flow a - c b ≤ k * c b := by
  have hc : (0:ℝ) < c b := by exact_mod_cast (show ∀ b, 0 < c b by decide) b
  rw [exact_lower,Int.ceil_le,div_le_iff₀ hc,max_le_iff,
    and_iff_right (mul_nonneg (show (0:ℝ) ≤ k by exact_mod_cast hk) hc.le)]
  exact_mod_cast Iff.rfl

theorem supply : ∑ v ∈ S b, lowerSupply (tail b) head (K b) v = -1 := by
  unfold lowerSupply
  rw [(regime b).2.2.1]
  cases b <;> decide +kernel

def feasible (f : A → ℤ) :=
  (∀ a, (X b).discountedLower P a ≤ f a) ∧
  ∀ v, div (tail b) head f v = lowerSupply (tail b) head (K b) v

def avoids (f : A → ℤ) :=
  ∀ a, (X b).Thin a → P.flow a = 1 → f a = 0

theorem baseline (hp : ∀ a, route 2 a = P.flow a) : feasible b P n := by
  constructor
  · intro a
    rw [lower_le b P a _ ((show ∀ a, 0 ≤ n a by decide) a),← hp]
    exact (show ∀ b a, sum b a - 6 * route 2 a - c b ≤ n a * c b by decide +kernel) b a
  · unfold lowerSupply
    rw [(regime b).2.2.1]
    cases b <;> decide +kernel

theorem exit : outCut (tail b) head (S b) = {5} := by cases b <;> decide +kernel

theorem entry : 0 ∈ inCut (tail b) head (S b) := by cases b <;> decide

theorem obstruction (hp : ∀ a, route 2 a = P.flow a) :
    1 ≤ (∑ v ∈ S b, lowerSupply (tail b) head (K b) v) +
      ∑ a ∈ inCut (tail b) head (S b), (X b).discountedLower P a := by
  have hlt : ¬(X b).discountedLower P 0 ≤ 1 := by
    rw [lower_le b P _ _ (by decide),← hp]
    cases b <;> decide
  have h := Finset.single_le_sum
    (fun a _ => (X b).discountedLower_nonneg P a) (entry b)
  rw [supply]
  omega

theorem forced (hp : ∀ a, route 2 a = P.flow a) {f} (hf : feasible b P f) :
    1 ≤ f 5 := by
  have hm := Finset.sum_le_sum (s := inCut (tail b) head (S b)) (fun a _ => hf.1 a)
  have he := crossing_identity (tail b) head f (S b)
  simp_rw [hf.2] at he
  rw [exit,Finset.sum_singleton] at he
  have := obstruction b P hp
  omega

theorem alternative :
    ∃ T, feasible b T (other b) ∧ avoids b T (other b) ∧
      ∀ a, T.flow a = 1 → 0 < (X b).commodity 2 a := by
  obtain ⟨T,ht⟩ := paths b (alt b) (Or.inr rfl)
  refine ⟨T,⟨?_,?_⟩,?_,?_⟩
  · intro a
    rw [lower_le b T a _ ((show ∀ b a, 0 ≤ other b a by decide) b a),← ht]
    exact (show ∀ b a, sum b a - 6 * alt b a - c b ≤ other b a * c b by decide +kernel) b a
  · unfold lowerSupply
    rw [(regime b).2.2.1]
    cases b <;> decide +kernel
  · intro a
    rw [thin,← ht]
    exact (show ∀ b a, sum b a < 6 → alt b a = 1 → other b a = 0 by decide +kernel) b a
  · intro a
    rw [← ht]
    change _ → (0:ℝ) < amounts b 2 a
    exact_mod_cast (show ∀ b a, alt b a = 1 → 0 < amounts b 2 a by decide) b a

theorem joint : JS.At (X b) := by
  refine CoreCounterexamples.checkJS (X b) (d b) (amounts b) (c b) 2 n route
    (fun _ => rfl) (fun _ _ => rfl) (regime b).2.1 (regime b).2.2.1 ?_ ?_ ?_ ?_ ?_
  all_goals cases b <;> decide +kernel

theorem witness :
    (K b).source ∉ S b ∧ outCut (tail b) head (S b) = {5} ∧ (X b).Thin 5 ∧
    ∃ P, feasible b P n ∧ P.flow 5 = 1 ∧
      (∀ a, P.flow a = 1 → 0 < (X b).commodity 2 a) ∧
      P.arcCount (outCut (tail b) head (S b)) = 1 ∧
      P.arcCount (inCut (tail b) head (S b)) = (if b then 2 else 1) ∧
      1 ≤ (∑ v ∈ S b, lowerSupply (tail b) head (K b) v) +
        (∑ a ∈ inCut (tail b) head (S b), (X b).discountedLower P a) ∧
      ¬ ∃ f, feasible b P f ∧ avoids b P f := by
  obtain ⟨p,hp⟩ := paths b (route 2) (Or.inl rfl)
  have ht : (X b).Thin 5 := (thin b 5).mpr (by cases b <;> decide)
  have he : p.flow 5 = 1 := (hp 5).symm
  refine ⟨by cases b <;> decide,exit b,ht,p,baseline b p hp,he,?_,?_,?_,obstruction b p hp,?_⟩
  · intro a
    rw [← hp]
    change _ → (0:ℝ) < amounts b 2 a
    exact_mod_cast (show ∀ b a, route 2 a = 1 → 0 < amounts b 2 a by decide) b a
  · rw [exit,DirectedPath.arcCount,Finset.sum_singleton,he]
  · unfold DirectedPath.arcCount
    simp_rw [← hp]
    cases b <;> decide +kernel
  · rintro ⟨f,hf,ha⟩
    have := forced b p hp hf
    have := ha 5 ht he
    omega


/-- C12's one-exit impossibility restricted to one multiplier. -/
def NoOutsideWitness (m : ℤ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (I : K3Instance u v) (Y : K3FractionalFlow u v I),
    I.OpenRegime → I.m = m →
    ∀ (P : DirectedPath u v I.source (I.terminal 2)) (W : Finset V),
      I.source ∉ W →
      (∀ e ∈ outCut u v W, Y.Thin e ∧ P.flow e = 1) →
      P.arcCount (outCut u v W) = 1 →
      (∑ z ∈ W, lowerSupply u v I z) + (∑ e ∈ inCut u v W, Y.discountedLower P e) ≤ 0

theorem refuted : ¬ NoOutsideWitness (if b then 2 else 1) := by
  intro h
  obtain ⟨hs,he,ht,p,_,hp,_,ho,_,hb,_⟩ := witness b
  have hw := h V A (tail b) head (K b) (X b) (regime b).2.2.2.2.2
    (regime b).1 p (S b) hs (by
      intro e ha
      rw [he,Finset.mem_singleton] at ha
      exact ha.symm ▸ (show (X b).Thin 5 ∧ p.flow 5 = 1 from ⟨ht,hp⟩)) ho
  omega


theorem large {m : ℤ} (hm : 3 ≤ m) : NoOutsideWitness m := by
  intro V' A' _ _ _ _ u v I Y _ hi P W _ he ho
  have hcard : (outCut u v W).card = 1 := by
    have he' : P.arcCount (outCut u v W) = ∑ _a ∈ outCut u v W, (1:ℤ) :=
      Finset.sum_congr rfl fun a ha => (he a ha).2
    rw [he', Finset.sum_const, nsmul_eq_mul, mul_one] at ho
    exact_mod_cast ho
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
  by_contra! h
  have hh := ThinLoss.discounted_unique Y W a ha (he a (ha.symm ▸ Finset.mem_singleton_self a)).1 P
    (by omega)
  omega


end
end Msverify.K3.ZOutside
