/-
A finite cut for both full-word constructions. Every commodity enters
on f. A parallel unused arc contributes a literal target-zero entry.
The designated mid leaves the cut and carries no third commodity.
-/
import Msverify.K3.Q1.FullAssembly

namespace Msverify.K3.Q1.Word.CutControl
noncomputable section

inductive Arc
  | f | x | a | b | c | d
  deriving Fintype, DecidableEq
open Arc

abbrev V := Fin 4
def tail : Arc → V
  | f | x => 0
  | _ => 1

def head : Arc → V
  | f | x => 1
  | d => 3
  | _ => 2

def K : K3Instance tail head where
  source := 0
  terminal := fun i => if i.val = 2 then 3 else 2
  demand := fun i => if i.val = 2 then 2 else 3
  dag := by
    refine ⟨Fin.val, ?_⟩
    intro e
    cases e <;> decide
  terminal_ne_source := by intro i; split <;> decide
  demand_pos := by intro i; split <;> norm_num
  demand_order₁₂ := by norm_num
  demand_order₂₃ := by norm_num

private lemma arcs : (Finset.univ : Finset Arc) = {f,x,a,b,c,d} := by
  ext e
  cases e <;> simp

def load (i : Commodity3) : Arc → ℝ
  | f => if i.val = 2 then 2 else 3
  | x => 0
  | a | b | c => if i.val = 2 then 0 else 1
  | d => if i.val = 2 then 2 else 0

def X : K3FractionalFlow tail head K where
  commodity := load
  nonneg := by
    intro i e
    fin_cases i <;> cases e <;> norm_num [load]
  divergence := by
    intro i p
    fin_cases i <;> fin_cases p <;>
      simp [div, arcs, Finset.sum_filter, head, tail, load, K, realEndpointBalance] <;> norm_num

def S : Finset V := {1}

theorem regime : K.m = 1 ∧ K.q = 1 ∧ K.OpenRegime := by
  norm_num [K3Instance.OpenRegime, K3Instance.rho2, K3Instance.m,
    K3Instance.q, K3Instance.e2, K3Instance.d1, K3Instance.d2, K3Instance.d3, K]

theorem sides :
    inCut tail head S = {f,x} ∧ outCut tail head S = {a,b,c,d} := by
  constructor <;> ext e <;> cases e <;> simp [inCut,outCut,S,tail,head]

theorem inbound :
    X.undiscountedLower f = 3 ∧ X.undiscountedLower x = 0 ∧ label X f = .a3 := by
  norm_num [label, j, K3FractionalFlow.q1Target,K3FractionalFlow.undiscountedLower,
    K3FractionalFlow.roundedAggregate, K3FractionalFlow.lowerWindow, K3FractionalFlow.normalized,
    K3Instance.c,K3Instance.e1,K3Instance.e2,K3Instance.rho1,K3Instance.rho2,
    K3Instance.m,K3Instance.q,K3Instance.d1,K3Instance.d2,K3Instance.d3,K,X,load,max_def]
  decide

theorem outbound (e : Arc) (he : e ∈ outCut tail head S) :
    X.Mid e ∧ s2xUpper X e = some 2 ∧
      pc1Upper X a e = some (if e = a then 1 else 2) := by
  have hx : X.aggregate e = 2 := by
    rw [sides.2] at he
    cases e <;> simp [K3FractionalFlow.aggregate, Fin.sum_univ_succ, X, load] at he ⊢ <;>
      norm_num
  have hd : K.d3 = 2 := rfl
  have h2 : K.d2 = 3 := rfl
  have h3 : K.c = 2 := by
    unfold K3Instance.c K3Instance.e2
    rw [regime.1,hd]
    norm_num
  have hr : K.rho2 = 1 := by
    unfold K3Instance.rho2
    change K.d2 - K.c = 1
    rw [h2,h3]
    norm_num
  norm_num [s2xUpper,pc1Upper,simultaneousCapUpper,K3FractionalFlow.Mid,
    K3FractionalFlow.Thin,regime.2.1,hd,h2,h3,hr,hx]
  split <;> rfl

theorem both : Nonempty (Cut X S none) ∧ Nonempty (Cut X S (some a)) := by
  obtain ⟨hm,hq,ho⟩ := regime
  constructor
  · apply cut_exists X hm hq ho
    · intro e he
      rw [upper,(outbound e he).2.1]
      simp
    · simp
  · apply cut_exists X hm hq ho
    · intro e he
      rw [upper,(outbound e he).2.2]
      simp
    · intro e hb
      cases hb
      have ha : a ∈ outCut tail head S := by rw [sides.2]; simp
      exact ⟨by decide,ha,(outbound a ha).1,rfl⟩

theorem zero_present {cap : Option Arc} (u : Cut X S cap) :
    .inl x ∈ u.shape.word ∧ .inr (.entry (f,.a3)) ∈ u.shape.word := by
  have hx : x ∈ inCut tail head S := by rw [sides.1]; simp
  have hf : f ∈ inCut tail head S := by rw [sides.1]; simp
  constructor
  · exact List.mem_map.mpr ⟨x,(u.order.mem_iff x).mpr (.inl hx),by simp [slot,hx,inbound]⟩
  · exact List.mem_map.mpr ⟨f,(u.order.mem_iff f).mpr (.inl hf),by simp [slot,hf,inbound]⟩

theorem balances (u : Cut X S none) (v : Cut X S (some a)) :
    u.shape.balance = -5 ∧ v.shape.balance = -4 := by
  have ho : ∀ e ∈ ({a,b,c,d} : Finset Arc), e ∈ outCut tail head S :=
    fun e he => by rw [sides.2]; exact he
  have ha := (outbound a (ho a (by simp))).2
  have hb := (outbound b (ho b (by simp))).2
  have hc := (outbound c (ho c (by simp))).2
  have hd := (outbound d (ho d (by simp))).2
  rw [u.balance,v.balance,sides.1,sides.2]
  simp [upper,ha,hb,hc,hd,inbound]

end
end Msverify.K3.Q1.Word.CutControl
