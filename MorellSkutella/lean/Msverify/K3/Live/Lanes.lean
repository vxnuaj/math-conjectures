/- A fixed ordinary carrier can block escape. Even after changing carriers,
   no third path need pass the strict prescribed-centre test. -/
import Msverify.K3.Live.Prescribed
import Msverify.K3.Core.ExitControl

namespace Msverify.K3.Lanes

open Prescribed

abbrev V := Fin 6
abbrev A := Fin 8

def tail : A → V := ![0,0,0,1,1,2,2,2]
def head : A → V := ![3,4,1,2,2,3,4,5]
def t : Fin 3 → V := ![3,4,5]

/-- The first flag selects q = 2 and the second selects all-positive aggregate loads. -/
abbrev Sample := Bool × Bool
def q (r : Sample) : ℤ := if r.1 then 2 else 1
def c (r : Sample) : ℤ := if r.2 then 128 else 4
def ρ (r : Sample) : ℤ := if r.2 then 16 else 1
def red (r : Sample) : ℤ := if r.2 then 64 else 2
def f (r : Sample) : ℤ := if r.2 then 19 - q r else 0
def g (r : Sample) : ℤ := if r.2 then 16 else 0
def d (r : Sample) : Fin 3 → ℤ := ![q r * c r + ρ r,c r + ρ r,red r]
def redLoads (r : Sample) : A → ℤ := ![0,0,red r,red r / 2,red r / 2,0,0,red r]
def loads (r : Sample) : Fin 3 → A → ℤ :=
  ![![d r 0 - f r,0,f r,f r,0,f r,0,0],![0,d r 1 - g r,g r,0,g r,0,g r,0],redLoads r]
def x (r : Sample) : A → ℤ :=
  ![d r 0 - f r,d r 1 - g r,f r + g r + red r,
    f r + red r / 2,g r + red r / 2,f r,g r,red r]
def lo (r : Sample) : A → ℤ := ![q r - 1,0,0,0,0,0,0,0]
def bad (r : Sample) : A → ℤ := ![q r - 1,0,2,1,1,1,1,0]
def good (r : Sample) : A → ℤ := ![q r,1,0,0,0,0,0,0]
def S : Finset V := {0,1,3,4}

noncomputable section
variable (r : Sample)

def K : K3Instance tail head where
  source := 0
  terminal := t
  demand := fun i => d r i
  dag := ⟨Fin.val,by decide⟩
  terminal_ne_source := by decide
  demand_pos i := by exact_mod_cast (show ∀ f j, 0 < d f j by decide) r i
  demand_order₁₂ := by exact_mod_cast (show ∀ f, d f 1 ≤ d f 0 by decide) r
  demand_order₂₃ := by exact_mod_cast (show ∀ f, d f 2 ≤ d f 1 by decide) r

def X : K3FractionalFlow tail head (K r) where
  commodity i a := loads r i a
  nonneg i a := by exact_mod_cast (show ∀ f j e, 0 ≤ loads f j e by decide) r i a
  divergence i v := by
    have h : ∀ j w, div tail head (loads r j) w = endpointBalance 0 (t j) (d r j) w := by
      rcases r with ⟨_|_,_|_⟩ <;> decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem regime :
    (K r).OpenRegime ∧ (K r).m = 2 ∧ (K r).q = q r ∧ (K r).c = c r ∧
    (K r).rho1 = ρ r ∧ (K r).rho2 = ρ r ∧ (K r).d2 = d r 1 ∧ (K r).d3 = red r := by
  have h3 : (K r).d3 = red r := rfl
  unfold K3Instance.OpenRegime K3Instance.c K3Instance.rho1 K3Instance.rho2
    K3Instance.e1 K3Instance.q K3Instance.e2 K3Instance.m
  rw [h3]
  rcases r with ⟨_|_,_|_⟩ <;> norm_num [K3Instance.d1,K3Instance.d2,K,d,q,c,ρ,red]

theorem data (a : A) : (X r).aggregate a = (x r a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (loads r 0 a : ℝ) + loads r 1 a + loads r 2 a = _
  exact_mod_cast (show ∀ f e, loads f 0 e + loads f 1 e + loads f 2 e = x f e by decide) r a

theorem supported (h : r.2 = true) (a : A) : 0 < (X r).aggregate a := by
  rw [data]
  exact_mod_cast (show ∀ e a, e.2 = true → 0 < x e a by decide) r a h

theorem thin (a : A) : (X r).Thin a ↔ x r a < red r := by
  rw [K3FractionalFlow.Thin,data,(regime r).2.2.2.2.2.2.2]
  exact_mod_cast Iff.rfl

theorem lower (a : A) : (X r).undiscountedLower a = lo r a := by
  obtain ⟨_,_,hq,hc,h1,h2,_⟩ := regime r
  change (K r).e2 = c r at hc
  rw [K3FractionalFlow.undiscountedLower,K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.lowerWindow,K3Instance.c,K3Instance.e1,hq,hc,h1,h2]
  have hr : (X r).commodity 2 a = (redLoads r a : ℝ) := rfl
  rw [hr]
  rcases r with ⟨_|_,_|_⟩ <;> fin_cases a <;>
    norm_num [K3FractionalFlow.normalized,lo,X,K,d,q,loads,c,ρ,red,f,g,redLoads]

def carrier (n : A → ℤ) (hn : n = bad r ∨ n = good r) :
    ThinCappedCarrier (X r) (lowerSupply tail head (K r)) where
  carrier := n
  nonneg := by rcases hn with rfl|rfl <;> rcases r with ⟨_|_,_|_⟩ <;> decide
  lower a := by
    rw [lower]
    exact (show ∀ e, lo r e ≤ n e by
      rcases hn with rfl|rfl <;> rcases r with ⟨_|_,_|_⟩ <;> decide) a
  thin_cap a := by
    rw [thin]
    exact (show ∀ e, x r e < red r → n e ≤ 1 by
      rcases hn with rfl|rfl <;> rcases r with ⟨_|_,_|_⟩ <;> decide) a
  divergence := by
    unfold lowerSupply
    rw [(regime r).2.2.1]
    rcases hn with rfl|rfl <;> rcases r with ⟨_|_,_|_⟩ <;> decide +kernel

/-- The T2 permitted relation in the archived five-target list. -/
def step {W B : Type*} [Fintype W] [Fintype B] [DecidableEq W] [DecidableEq B]
    {f g : B → W} {I : K3Instance f g} (Y : K3FractionalFlow f g I)
    (n : B → ℤ) (u v : W) : Prop :=
  ∃ a, f a = u ∧ g a = v ∧ (I.d3 ≤ Y.aggregate a ∨ Y.Thin a ∧ n a = 0)

def reaches (n : A → ℤ) : V → Prop :=
  Relation.ReflTransGen (step (X r) n) (K r).source

theorem lanes_occupied :
    ∀ a ∈ outCut tail head S, (X r).Thin a ∧ bad r a = 1 := by
  simp_rw [thin]
  rcases r with ⟨_|_,_|_⟩ <;> decide +kernel

theorem reaches_iff (v : V) : reaches r (bad r) v ↔ v ∈ S := by
  constructor
  · intro h
    induction h with
    | refl => rcases r with ⟨_|_,_|_⟩ <;> decide
    | tail _ e ih =>
      obtain ⟨a,rfl,rfl,ha⟩ := e
      by_contra hn
      have hc := lanes_occupied r a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ih,hn⟩)
      rcases ha with h|h
      · exact (not_lt.mpr h) hc.1
      · exact one_ne_zero (hc.2.symm.trans h.2)
  · intro h
    have ht : ∀ a, tail a = (K r).source → ¬ (X r).Thin a := by
      simp_rw [thin]
      rcases r with ⟨_|_,_|_⟩ <;> decide
    have hd (a) (ha : tail a = (K r).source) : reaches r (bad r) (head a) :=
      Relation.ReflTransGen.single ⟨a,ha,rfl,Or.inl (le_of_not_gt (ht a ha))⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Relation.ReflTransGen.refl
    · exact hd 2 rfl
    · exact hd 0 rfl
    · exact hd 1 rfl

theorem blocked :
    ∃ C : ThinCappedCarrier (X r) (lowerSupply tail head (K r)),
      C.carrier = bad r ∧ ¬ reaches r C.carrier ((K r).terminal 2) := by
  refine ⟨carrier r _ (Or.inl rfl),rfl,?_⟩
  change ¬ reaches r (bad r) _
  rw [reaches_iff]
  rcases r with ⟨_|_,_|_⟩ <;> decide

theorem excursion :
    (K r).source ∈ S ∧ (K r).terminal 0 ∈ S ∧ (K r).terminal 1 ∈ S ∧
    (K r).terminal 2 ∉ S ∧ outCut tail head S = {3,4} ∧ inCut tail head S = {5,6} ∧
    (∑ v ∈ S, lowerSupply tail head (K r) v) = 0 ∧
    (∑ a ∈ inCut tail head S, bad r a) = 2 ∧
    (∑ a ∈ outCut tail head S, bad r a) = ((outCut tail head S).card : ℤ) := by
  unfold lowerSupply
  rw [(regime r).2.2.1]
  rcases r with ⟨_|_,_|_⟩ <;> decide +kernel

/-- No upper bound on entering carrier mass gives the archived strict
    inequality at this cut, irrespective of its parameterization. -/
theorem no_strict_bound :
    ¬ ∃ g : ℝ, (↑(∑ a ∈ inCut tail head S, bad r a) : ℝ) ≤ g ∧
      (↑(∑ v ∈ S, lowerSupply tail head (K r) v) : ℝ) + g < (outCut tail head S).card := by
  obtain ⟨_,_,_,_,ho,_,hs,hi,_⟩ := excursion r
  rw [hi,hs,ho,show ({3,4} : Finset A).card = 2 by decide]
  norm_num

theorem escapes : reaches r (good r) ((K r).terminal 2) := by
  have e (a : A) (h : good r a = 0) : step (X r) (good r) (tail a) (head a) :=
    ⟨a,rfl,rfl,by
      rcases lt_or_ge ((X r).aggregate a) (K r).d3 with hl|hg
      · exact Or.inr ⟨hl,h⟩
      exact Or.inl hg⟩
  exact ((Relation.ReflTransGen.single (e 2 rfl)).tail (e 3 rfl)).tail (e 7 rfl)

abbrev Third := DirectedPath tail head (K r).source ((K r).terminal 2)

theorem exists_third : Nonempty (Third r) := by
  obtain ⟨P,_⟩ := exists_directedPath_eq_integerUnitFlow tail head
    ((K r).terminal_ne_source 2) (K r).dag ![0,0,1,1,0,0,0,1]
    (by decide) (by rcases r with ⟨_|_,_|_⟩ <;> decide +kernel)
  exact ⟨P⟩

variable (P : Third r)

theorem path_rows :
    P.flow 0 = 0 ∧ P.flow 1 = 0 ∧ P.flow 5 = 0 ∧ P.flow 6 = 0 ∧
    (P.flow 3 = 1 ∧ P.flow 4 = 0 ∨ P.flow 3 = 0 ∧ P.flow 4 = 1) := by
  have h := P.crossing_count {3}
  have j := P.crossing_count {4}
  have e := P.crossing_count S
  rw [if_neg (show (K r).source ∉ ({3} : Finset V) by rcases r with ⟨_|_,_|_⟩ <;> decide),
    if_neg (show (K r).terminal 2 ∉ ({3} : Finset V) by rcases r with ⟨_|_,_|_⟩ <;> decide),
    show outCut tail head {3} = ∅ by decide +kernel,
    show inCut tail head {3} = {0,5} by decide +kernel,
    DirectedPath.arcCount,DirectedPath.arcCount,Finset.sum_empty,
    Finset.sum_insert (by decide),Finset.sum_singleton] at h
  rw [if_neg (show (K r).source ∉ ({4} : Finset V) by rcases r with ⟨_|_,_|_⟩ <;> decide),
    if_neg (show (K r).terminal 2 ∉ ({4} : Finset V) by rcases r with ⟨_|_,_|_⟩ <;> decide),
    show outCut tail head {4} = ∅ by decide +kernel,
    show inCut tail head {4} = {1,6} by decide +kernel,
    DirectedPath.arcCount,DirectedPath.arcCount,Finset.sum_empty,
    Finset.sum_insert (by decide),Finset.sum_singleton] at j
  obtain ⟨hs,_,_,ht,ho,hi,_⟩ := excursion r
  rw [if_pos hs,if_neg ht,ho,hi,DirectedPath.arcCount,DirectedPath.arcCount,
    Finset.sum_insert (by decide),Finset.sum_singleton,Finset.sum_insert (by decide),
    Finset.sum_singleton] at e
  have := P.flow_nonneg 0
  have := P.flow_nonneg 1
  have := P.flow_nonneg 3
  have := P.flow_nonneg 4
  have := P.flow_nonneg 5
  have := P.flow_nonneg 6
  omega

theorem arcs (a : A) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
  revert a
  decide

/-- Only the lane bit matters for the test. -/
def mask (j a b : ℤ) : A → ℤ := ![0,0,a,j,1-j,0,0,b]

theorem pattern : P.flow = mask (P.flow 3) (P.flow 2) (P.flow 7) := by
  obtain ⟨h0,h1,h5,h6,h⟩ := path_rows r P
  have h4 : P.flow 4 = 1 - P.flow 3 := by omega
  funext a
  rcases arcs a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · rfl
  · rfl
  · exact h4
  · exact h5
  · exact h6
  · rfl

theorem one_thin :
    (thinSet (X r) P).card = 1 ∧
    (K r).c ≤ (∑ a ∈ thinSet (X r) P, (X r).aggregate a) + (K r).rho2 + (K r).d3 := by
  have eq : thinSet (X r) P = {if P.flow 3 = 1 then 3 else 4} := by
    ext a
    simp only [thinSet,Finset.mem_filter,Finset.mem_univ,true_and,thin,Finset.mem_singleton]
    rw [congrFun (pattern r P) a]
    rcases P.flow_eq_zero_or_one 3 with h|h <;> rw [h] <;>
      rcases r with ⟨_|_,_|_⟩ <;> fin_cases a <;>
      norm_num [mask,x,d,q,c,ρ,red,f,g] <;> decide
  obtain ⟨_,_,_,hc,_,h2,_,h3⟩ := regime r
  rw [eq,Finset.card_singleton,Finset.sum_singleton,data,hc,h2,h3]
  refine ⟨rfl,?_⟩
  split
  · exact_mod_cast (show ∀ e, c e ≤ x e 3 + ρ e + red e by decide) r
  · exact_mod_cast (show ∀ e, c e ≤ x e 4 + ρ e + red e by decide) r

def scaled (j : ℤ) : A → ℤ :=
  if r.2 then ![8 * q r - 1,8,6,3*(1-j),3*j,1,1,4]
  else ![8 * q r,10,4,2*(1-j),2*j,0,0,4]

def diff : V → ℤ := if r.2 then ![-5,3,-3,0,1,4] else ![-6,2,-2,0,2,4]

theorem centre_eq {k : ℤ} (hk : 1 ≤ k) :
    centre (X r) P k = fun a => (1:ℝ)/8 * scaled r (P.flow 3) a := by
  obtain ⟨_,_,_,hc,hρ,_,hd,h3⟩ := regime r
  have hr : (1:ℝ) ≤ k := by exact_mod_cast hk
  funext a
  simp only [centre,K3FractionalFlow.Thin,Live.NeedsGuard,Caps.z,data,hρ,hc,hd,h3]
  rw [congrFun (pattern r P) a]
  rcases P.flow_eq_zero_or_one 3 with h|h <;> rw [h] <;>
    rcases r with ⟨_|_,_|_⟩ <;> fin_cases a <;>
    norm_num [mask,scaled,K3FractionalFlow.normalized,X,K,loads,d,q,x,c,ρ,red,f,g] <;>
    linarith only [hr,hk]

theorem imbalances {k : ℤ} (hk : 1 ≤ k) (v : V) :
    (lowerSupply tail head (K r) v : ℝ) - div tail head (centre (X r) P k) v =
      (diff r v : ℝ) / 8 := by
  have h : ∀ w, 8 * lowerSupply tail head (K r) w -
      div tail head (scaled r (P.flow 3)) w = diff r w := by
    unfold lowerSupply
    rw [(regime r).2.2.1]
    rcases P.flow_eq_zero_or_one 3 with h|h <;> rw [h] <;>
      rcases r with ⟨_|_,_|_⟩ <;> decide +kernel
  have hr : 8 * (lowerSupply tail head (K r) v : ℝ) -
      ((div tail head (scaled r (P.flow 3)) v : ℤ) : ℝ) = diff r v := by exact_mod_cast h v
  rw [centre_eq r P hk,div_const_mul,div_intCast]
  linarith

theorem boundary {k : ℤ} (hk : 1 ≤ k) :
    error tail head (lowerSupply tail head (K r)) (centre (X r) P k) = 1 := by
  unfold error
  simp_rw [imbalances r P hk]
  rcases r with ⟨_,_|_⟩ <;> norm_num [Fin.sum_univ_succ,diff]

theorem fails :
    ¬ ∃ (P : Third r) (k : ℤ), 1 ≤ k ∧
      error tail head (lowerSupply tail head (K r)) (centre (X r) P k) < 1 := by
  rintro ⟨P,k,hk,he⟩
  exact (boundary r P hk).not_lt he

theorem free (a : A) (h : (X r).Thin a) : good r a + P.flow a ≤ 1 := by
  have h0 : ∀ e, (X r).Thin e → good r e = 0 := by
    simp_rw [thin]
    rcases r with ⟨_|_,_|_⟩ <;> decide
  rw [h0 a h,zero_add]
  exact P.flow_le_one a

theorem selected :
    ∃ (Q : DirectedPath tail head (K r).source ((K r).terminal 0))
      (R : DirectedPath tail head (K r).source ((K r).terminal 1)),
      ∀ a, JS.Rows (X r) (good r) Q R P a := by
  let C := carrier r _ (Or.inr rfl)
  refine Live.finish (X r) (good r) C.nonneg C.divergence P ?_ (free r P) ?_
  · intro a
    exact (undiscountedLower_mul_c_ge (X r) C.lower a).trans
      (le_add_of_nonneg_right (mul_nonneg (K r).d3_pos.le (by exact_mod_cast P.flow_nonneg a)))
  · intro a _
    rw [(regime r).2.2.1]
    exact (show ∀ f e, good f e ≤ q f by decide) r a

theorem controls :
    K43PiThinAvoidance (X r) ∧ JS.At (X r) ∧
    ∃ p : Routing tail head (K r).source (K r).terminal, FinalGood tail head (X r) p := by
  obtain ⟨P⟩ := exists_third r
  obtain ⟨Q,R,h⟩ := selected r P
  let C := carrier r _ (Or.inr rfl)
  have js : JS.At (X r) := ⟨good r,C.nonneg,C.divergence,Q,R,P,h⟩
  refine ⟨?_,js,JS.finalGood js⟩
  intro _ _ _
  have hd (a) := (h a).2.1
  exact ⟨⟨⟨C,Q,R,hd,fun a ha => (hd a).trans (C.thin_cap a ha)⟩,P,
    fun a ha => (add_le_add_left (hd a) _).trans (free r P a ha)⟩⟩

end
end Msverify.K3.Lanes

namespace Msverify.K3.ArchivedTargets

open Direct.Control ExitCapacity.Control

/-- The K30 witness already fails the isolated T4 requirement for
    a supplied FC carrier and a TP pair, even with the full guard set. -/
theorem fixed_triple :
    K.OpenRegime ∧ K.m = 2 ∧ K.q = 1 ∧ JS.At Y ∧
    ∃ (C : ThinCappedCarrier Y (lowerSupply tail head K))
      (Q : DirectedPath tail head K.source (K.terminal 0))
      (R : DirectedPath tail head K.source (K.terminal 1)),
      C.carrier = n ∧ (∀ a, Q.flow a + R.flow a ≤ n a) ∧
      (∀ a, n a ≤ K.q → ¬ (Q.flow a = 1 ∧ R.flow a = 1)) ∧
      (∀ a, Y.aggregate a < K.d2 → Q.flow a + R.flow a ≤ 1) ∧
      ∀ P : DirectedPath tail head K.source (K.terminal 2),
        ∃ a, Y.aggregate a < K.d2 + K.d3 ∧ Q.flow a = 1 ∧ R.flow a = 1 ∧ P.flow a = 1 := by
  obtain ⟨C,he,_⟩ := supplied
  have hn := C.nonneg
  have hd := C.divergence
  rw [he] at hn hd
  obtain ⟨Q,R,dom,guard⟩ := twoPathSelection n hn hd (Finset.univ.filter fun a => n a ≤ K.q)
    (fun _ ha => (Finset.mem_filter.mp ha).2)
  refine ⟨regime.2.2,regime.1,regime.2.1,alternative,C,Q,R,he,dom,?_,?_,?_⟩
  · exact fun a ha => guard a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
  · intro a ha
    rw [ExitCapacity.Control.data,constants.2.1] at ha
    apply (dom a).trans
    exact (show ∀ e, load e < 5 → n e ≤ 1 by decide) a (by exact_mod_cast ha)
  · intro P
    have hQ := first_exit Q fun a =>
      (le_add_of_nonneg_right (R.flow_nonneg a)).trans (dom a)
    have hR := first_exit R fun a =>
      (le_add_of_nonneg_left (Q.flow_nonneg a)).trans (dom a)
    obtain ⟨hs,ht,ho,_⟩ := shield_fails
    have hP := outsideTerminalPath_uses_uniqueExit {0,2,3} 0 ho hs 2 ht P
    refine ⟨0,?_,hQ,hR,hP⟩
    rw [ExitCapacity.Control.data,constants.2.1,constants.2.2]
    exact_mod_cast (show load 0 < 5 + 2 by decide)

end Msverify.K3.ArchivedTargets
