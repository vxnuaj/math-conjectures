/- Preserving the part of a bounded transshipment reached from one new supply. -/
import Msverify.Shared.IntegralTransshipment

namespace Msverify.K3.Exchange

open Finset

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
  {u v : A → V} {L U : A → ℤ} {B : V → ℤ}

def Fits (u v : A → V) (L U : A → ℤ) (B : V → ℤ) (N : A → ℤ) : Prop :=
  (∀ a, L a ≤ N a ∧ N a ≤ U a) ∧ ∀ w, div u v N w = B w

def excess (N Y : A → ℤ) : ℕ := ∑ a, (N a - Y a).toNat

omit [Fintype V] in
theorem optimal (h : ∃ N, Fits u v L U B N) (Y : A → ℤ) :
    ∃ N, Fits u v L U B N ∧ ∀ M, Fits u v L U B M → excess N Y ≤ excess M Y := by
  classical
  have p : ∃ k, ∃ N, Fits u v L U B N ∧ excess N Y = k := by
    obtain ⟨N,hN⟩ := h
    exact ⟨_,N,hN,rfl⟩
  obtain ⟨N,hN,hk⟩ := Nat.find_spec p
  exact ⟨N,hN,fun M hM => hk ▸ Nat.find_min' p ⟨M,hM,rfl⟩⟩

variable {N Y : A → ℤ}

theorem obstruction (hN : Fits u v L U B N)
    (opt : ∀ M, Fits u v L U B M → excess N Y ≤ excess M Y)
    (box : ∀ a, L a ≤ Y a ∧ Y a ≤ U a)
    {e : A} (bad : Y e < N e) :
    ∃ S : Finset V, e ∈ outCut u v S ∧
      (∑ w ∈ S, div u v Y w) < ∑ w ∈ S, B w ∧
      ∀ a ∈ inCut u v S, N a = L a := by
  classical
  let T (a : A) := if a = e then N a - 1 else max (N a) (Y a)
  have hl (a : A) : L a ≤ T a := by
    unfold T; split
    · subst a; have := box e; omega
    exact le_max_of_le_left (hN.1 a).1
  have hu (a : A) : T a ≤ U a := by
    unfold T; split <;> have := box a <;> have := hN.1 a <;> omega
  have hy (a : A) : Y a ≤ T a := by
    unfold T; split
    · subst a; omega
    exact le_max_right _ _
  have hn (a : A) : N a ≤ T a + if a = e then 1 else 0 := by
    unfold T; split <;> omega
  have hsum : ∑ w, B w = 0 := by
    simp_rw [← hN.2]; exact sum_div_eq_zero u v N
  have no : ¬ ∀ S : Finset V, (∑ w ∈ S, B w) ≤
      (∑ a ∈ outCut u v S, T a) - ∑ a ∈ inCut u v S, L a := by
    intro cuts
    obtain ⟨M,hM,hb⟩ := boundedTransshipment_of_cut u v hl hsum cuts
    apply (opt M ⟨fun a => ⟨(hM a).1,(hM a).2.trans (hu a)⟩,hb⟩).not_gt
    apply sum_lt_sum
    · intro a _
      have le := (hM a).2
      unfold T at le; split at le <;> omega
    refine ⟨e,mem_univ _,?_⟩
    have le := (hM e).2
    simp only [T,if_pos rfl] at le
    omega
  push Not at no
  obtain ⟨S,hS⟩ := no
  have bal : (∑ w ∈ S, B w) = (∑ a ∈ outCut u v S, N a) - ∑ a ∈ inCut u v S, N a := by
    simp_rw [← hN.2]; exact crossing_identity u v N S
  have up := sum_le_sum (s := outCut u v S) (fun a _ => hn a)
  rw [sum_add_distrib,sum_ite_eq'] at up
  have lo := sum_le_sum (s := inCut u v S) (fun a _ => (hN.1 a).1)
  refine ⟨S,?_,?_,?_⟩
  · by_contra he
    rw [if_neg he] at up
    omega
  · rw [crossing_identity]
    exact lt_of_le_of_lt (sub_le_sub (sum_le_sum (fun a _ => hy a))
      (sum_le_sum (fun a _ => (box a).1))) hS
  intro a ha
  by_contra ne
  have strict : (∑ i ∈ inCut u v S, L i) < ∑ i ∈ inCut u v S, N i :=
    sum_lt_sum (fun i _ => (hN.1 i).1) ⟨a,ha,lt_of_le_of_ne (hN.1 a).1 (Ne.symm ne)⟩
  split at up <;> omega

/-- A root gains supply. Elsewhere supply can only decrease.
All integral subflows rooted here and removable from one old solution
are simultaneously removable from the specified new solution. -/
theorem preserve (old : ∃ M, Fits u v L U B M)
    (box : ∀ a, L a ≤ Y a ∧ Y a ≤ U a)
    (s : V) (rise : ∀ w, w ≠ s → div u v Y w ≤ B w) :
    ∃ N, Fits u v L U B N ∧ ∀ P : A → ℤ,
      (∀ a, 0 ≤ P a ∧ P a ≤ N a - L a) →
      (∀ w, w ≠ s → div u v P w ≤ 0) → ∀ a, P a ≤ Y a - L a := by
  obtain ⟨M,hM⟩ := old
  have zero : ∑ w, B w = 0 := by
    simp_rw [← hM.2]; exact sum_div_eq_zero u v M
  obtain ⟨N,hN,hn⟩ := optimal ⟨M,hM⟩ Y
  refine ⟨N,hN,fun P hp src e => ?_⟩
  by_contra! bad
  have h := hp e
  have k := box e
  obtain ⟨S,he,hS,hlo⟩ := obstruction hN hn box (e:=e) (by omega)
  have out : s ∉ S := by
    intro hi
    have hc : (∑ w ∈ Sᶜ, div u v Y w) ≤ ∑ w ∈ Sᶜ, B w := by
      refine sum_le_sum fun w hw => rise w ?_
      exact fun eq => (mem_compl.mp hw) (eq.symm ▸ hi)
    have f := sum_add_sum_compl S (div u v Y)
    have g := sum_add_sum_compl S B
    rw [sum_div_eq_zero] at f
    omega
  have nonpos : (∑ w ∈ S, div u v P w) ≤ 0 :=
    sum_nonpos fun w hw => src w (fun eq => out (eq ▸ hw))
  have entry : (∑ a ∈ inCut u v S, P a) = 0 := by
    apply sum_eq_zero
    intro a ha
    have := hlo a ha
    have := hp a
    omega
  rw [crossing_identity,entry,sub_zero] at nonpos
  have le : P e ≤ ∑ a ∈ outCut u v S, P a := single_le_sum (fun a _ => (hp a).1) he
  omega

theorem upgrade (s a t : V) (old : ∃ M, Fits u v L U B M)
    (forced : ∀ N, Fits u v L U B N → ∃ P : A → ℤ,
      (∀ e, 0 ≤ P e ∧ P e ≤ N e - L e) ∧ ∀ w, div u v P w = endpointBalance s t 1 w)
    (target : Fits u v L U (fun w => B w + endpointBalance s a 1 w) Y) :
    ∃ P : A → ℤ, (∀ e, 0 ≤ P e ∧ P e ≤ Y e - L e) ∧
      ∀ w, div u v P w = endpointBalance s t 1 w := by
  obtain ⟨N,hN,all⟩ := preserve old target.1 s (by
    intro w ne
    simp only [target.2,endpointBalance,if_neg ne]
    split <;> omega)
  obtain ⟨P,hp,hb⟩ := forced N hN
  refine ⟨P,fun e => ⟨(hp e).1,all P hp ?_ e⟩,hb⟩
  intro w ne
  rw [hb,endpointBalance,if_neg ne]
  split <;> omega

namespace Control

abbrev T := Fin 7
def tail : T → T := ![0,3,3,1,0,2,2]
def head : T → T := ![3,4,5,5,6,6,4]
def lower : T → ℤ := ![1,0,0,0,0,0,0]
def input : T → ℤ := ![1,1,1,0,-1,-1,-1]
def before : T → ℤ := ![1,1,0,1,0,1,0]
def later : T → ℤ := ![1,0,1,0,1,0,1]
def route : T → ℤ := ![1,1,0,0,0,0,0]

theorem data :
    Fits tail head lower (fun _ => 1) input before ∧
    Fits tail head lower (fun _ => 1) (fun w => input w + endpointBalance 0 1 1 w) later ∧
    (∀ w, div tail head route w = endpointBalance 0 4 1 w) ∧
    (∀ e, 0 ≤ route e ∧ route e ≤ before e) ∧
    ¬ (∀ e, route e ≤ before e - lower e) := by
  unfold Fits
  decide +kernel

theorem forced (N : T → ℤ) (h : Fits tail head lower (fun _ => 1) input N) :
    ∀ e, route e ≤ N e := by
  have a := h.1 0
  have b := h.1 2
  have c := h.2 1
  have d := h.2 3
  have f := h.2 5
  simp +decide [div,sum_filter,Fin.sum_univ_succ,tail,head,input,lower] at a b c d f
  intro e
  have g := h.1 e
  fin_cases e <;> simp +decide [lower,route] at g ⊢ <;> omega

theorem lost : ¬ ∃ P : T → ℤ, (∀ e, 0 ≤ P e ∧ P e ≤ later e) ∧
    ∀ w, div tail head P w = endpointBalance 0 4 1 w := by
  rintro ⟨P,h,b⟩
  have a := h 1
  have c := h 5
  have d := b 2
  have f := b 4
  simp +decide [div,sum_filter,Fin.sum_univ_succ,tail,head,later,endpointBalance] at a c d f
  omega

end Control
end Msverify.K3.Exchange
