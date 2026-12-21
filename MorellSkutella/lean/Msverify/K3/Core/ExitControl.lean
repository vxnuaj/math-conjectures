/- Capacity can be ample on every cut while no compatible labelling
   exists for the supplied ordinary carrier. -/
import Msverify.K3.Core.ExitCapacity
import Msverify.K3.Live.DirectControl
import Msverify.K3.Core.CapControls

namespace Msverify.K3.ExitCapacity.Control
open Direct.Control

def split : Fin 3 → A → ℤ := ![![1,4,0,1,0,0],![2,0,3,0,2,0],![2,0,0,0,0,2]]
def load : A → ℤ := ![5,4,3,1,2,2]
def n : A → ℤ := ![2,0,0,1,1,0]
def choice : Fin 3 → A → ℤ := ![![1,0,0,1,0,0],![0,0,1,0,0,0],![1,0,0,0,0,1]]
def alt : A → ℤ := ![1,0,1,1,0,0]

noncomputable section

def Y : K3FractionalFlow tail head K where
  commodity i a := split i a
  nonneg i a := by exact_mod_cast (show ∀ j e, 0 ≤ split j e by decide) i a
  divergence i v := by
    have h : ∀ j w, div tail head (split j) w = endpointBalance 0 (t j) (d j) w := by decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem data (a : A) : Y.aggregate a = (load a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (split 0 a : ℝ) + split 1 a + split 2 a = _
  exact_mod_cast (show ∀ e, split 0 e + split 1 e + split 2 e = load e by decide) a

theorem constants : K.c = 4 ∧ K.d2 = 5 ∧ K.d3 = 2 := by
  have h : K.d3 = 2 := by change ((2:ℤ):ℝ) = 2; norm_num
  rw [K3Instance.c,K3Instance.e2,regime.1,h]
  norm_num [K3Instance.d2,K,d]

theorem supplied : ∃ C : ThinCappedCarrier Y (lowerSupply tail head K), C.carrier = n ∧
    ∀ S : Finset V, K.source ∈ S → count K S ≤ ∑ a ∈ outCut tail head S, slots Y n a := by
  have hlo (a) : Y.undiscountedLower a ≤ n a := by
    have hx := Y.windows.lower_absorption a
    rw [data] at hx
    have hb : (load a : ℝ) ≤ 4 * n a + 4 := by
      exact_mod_cast (show ∀ e, load e ≤ 4 * n e + 4 by decide) a
    have hn : (0:ℝ) ≤ n a := by exact_mod_cast (show ∀ e, 0 ≤ n e by decide) a
    rw [K3FractionalFlow.undiscountedLower,constants.1,Int.ceil_le,div_le_iff₀
      (by norm_num : (0:ℝ)<4),max_le_iff]
    constructor <;> linarith
  have hthin (a) (ht : Y.Thin a) : n a ≤ 1 := by
    rw [K3FractionalFlow.Thin,data,constants.2.2] at ht
    exact (show ∀ e, load e < 2 → n e ≤ 1 by decide) a (by exact_mod_cast ht)
  have hd : ∀ v, div tail head n v = lowerSupply tail head K v := by
    unfold lowerSupply
    rw [regime.2.1]
    decide +kernel
  refine ⟨⟨n,by decide,hlo,hthin,hd⟩,rfl,raw Y n (by decide) hd ?_⟩
  intro a _
  rw [data,constants.2.2]
  have he : K.d1 = 5 := by change ((5:ℤ):ℝ) = 5; norm_num
  rw [he]
  exact_mod_cast (show ∀ e, load e ≤ 5 + 2 by decide) a

theorem shield_fails :
    K.source ∈ ({0,2,3} : Finset V) ∧ K.terminal 2 ∉ ({0,2,3} : Finset V) ∧
    outCut tail head {0,2,3} = {0} ∧ 3 ∈ inCut tail head {0,2,3} ∧
    0 < Y.commodity 0 3 := by
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,?_⟩
  change (0:ℝ) < ((1:ℤ):ℝ)
  norm_num

theorem first_exit {i : Fin 3} (Q : DirectedPath tail head K.source (K.terminal i))
    (hq : ∀ a, Q.flow a ≤ n a) : Q.flow 0 = 1 := by
  have hs := Q.crossing_count {0}
  have ht : K.terminal i ∉ ({0} : Finset V) :=
    Finset.notMem_singleton.mpr (K.terminal_ne_source i)
  have h1 := hq 1
  have h2 := hq 2
  change Q.flow 1 ≤ 0 at h1
  change Q.flow 2 ≤ 0 at h2
  rw [if_pos (show K.source ∈ ({0} : Finset V) by decide),if_neg ht,
    show outCut tail head {0} = {0,1,2} by decide +kernel,
    show inCut tail head {0} = ∅ by decide +kernel,
    DirectedPath.arcCount,DirectedPath.arcCount,Finset.sum_empty,Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton] at hs
  have := Q.flow_le_one 0
  omega

theorem blocked : ¬ ∃ (Q : DirectedPath tail head K.source (K.terminal 0))
    (R : DirectedPath tail head K.source (K.terminal 1))
    (P : DirectedPath tail head K.source (K.terminal 2)), ∀ a, JS.Rows Y n Q R P a := by
  rintro ⟨Q,R,P,h⟩
  have hQ := first_exit Q fun a =>
    (le_add_of_nonneg_right (R.flow_nonneg a)).trans (h a).2.1
  have hR := first_exit R fun a =>
    (le_add_of_nonneg_left (Q.flow_nonneg a)).trans (h a).2.1
  obtain ⟨hs,ht,ho,_⟩ := shield_fails
  have hP := outsideTerminalPath_uses_uniqueExit {0,2,3} 0 ho hs 2 ht P
  have h₀ : Y.aggregate 0 < K.d2 + K.d3 := by
    rw [data,constants.2.1,constants.2.2]
    exact_mod_cast (show load 0 < 5 + 2 by decide)
  have hh := (h 0).2.2.2.2.2 h₀
  omega

theorem alternative : JS.At Y := by
  refine CoreCounterexamples.checkJS Y d split 4 1 alt choice (fun _ => rfl)
    (fun _ _ => rfl) (by norm_num [constants.1]) regime.2.1 ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

end
end Msverify.K3.ExitCapacity.Control
