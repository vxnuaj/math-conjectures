/- A fresh sink forces the paid path to be the intended heavy one.
   See Corner.md. -/
import Msverify.K3.Price.Direct

namespace Msverify.K3.Price
open Finset C1
namespace Exit

variable {V A : Type}

def dest (t : Fin 3 → V) : Fin 3 → Option V :=
  ![some (t 0), none, some (t 2)]

def tail (u : A → V) (s : V) (t : Fin 3 → V) : A ⊕ Bool → Option V
  | .inl a => some (u a)
  | .inr j => some (if j then s else t 1)

def head (v : A → V) : A ⊕ Bool → Option V
  | .inl a => some (v a)
  | .inr _ => none

noncomputable def ref (x : A → ℝ) (D w : ℝ) : A ⊕ Bool → ℝ
  | .inl a => x a
  | .inr j => if j then D-w else w

section Div

variable [Fintype A] [DecidableEq V] (u v : A → V) (s : V) (t : Fin 3 → V)
  {M : Type} [AddCommGroup M] (y : A ⊕ Bool → M)

theorem div_old (z : V) :
    div (tail u s t) (head v) y (some z) =
      div u v (fun a => y (.inl a)) z + (if z = s then y (.inr true) else 0) +
        (if z = t 1 then y (.inr false) else 0) := by
  simp [div,sum_filter,Fintype.sum_sum_type,tail,head,
    @eq_comm V s z,@eq_comm V (t 1) z]
  abel

theorem div_new :
    div (tail u s t) (head v) y none = -(y (.inr true) + y (.inr false)) := by
  simp [div,sum_filter,Fintype.sum_sum_type,tail,head]

end Div

variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ} {D b w : ℝ}

omit [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem ranked (dag : IsRankedDAG u v) (s : V) (t : Fin 3 → V) :
    IsRankedDAG (tail u s t) (head v) := by
  obtain ⟨r,hr⟩ := dag
  let k := univ.sup r + 1
  have hk (z : V) : r z < k := Nat.lt_succ_of_le (le_sup (s := univ) (f := r) (mem_univ z))
  refine ⟨fun z => z.elim k r,?_⟩
  rintro (a|j)
  · exact hr a
  exact hk _

omit [Fintype V] [DecidableEq A] in
theorem balance (hw : 0 < w) (le : w ≤ D)
    (hx : FractionalMultiflow u v s t ![D,w,b] x) :
    FractionalMultiflow (tail u s t) (head v) (some s) (dest t) ![D,D,b] (ref x D w) := by
  constructor
  · rintro (a|j)
    · exact hx.1 a
    cases j <;> simp [ref] <;> linarith
  rintro (_|z)
  · rw [div_new]
    simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,dest,ref]
  rw [div_old]
  change div u v x z + _ + _ = _
  rw [hx.2]
  simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,dest,ref]
  split_ifs <;> ring

theorem restrict (dag : IsRankedDAG u v) (nt : ∀ j, t j ≠ s) (hb : 0 < b) (hD : b ≤ D)
    (p : Routing (tail u s t) (head v) (some s) (dest t))
    (supp : ∀ j, Omit.Supported (ref x D w) (p j))
    (err : ∀ a, |routingLoad (tail u s t) (head v) ![D,D,b] p a - ref x D w a| ≤ D)
    (pay : routingLoad (tail u s t) (head v) ![D,D,b] p (.inr true) < D) :
    Recover u v s t ![D,D,b] x D := by
  have miss : (p 1).flow (.inr true) = 0 := by
    rcases (p 1).flow_eq_zero_or_one (.inr true) with h | h
    · exact h
    simp [routingLoad,Fin.sum_univ_three,h] at pay
    have nn (j : Fin 3) : (0:ℝ) ≤ (p j).flow (.inr true) := by
      exact_mod_cast (p j).flow_nonneg (.inr true)
    linarith [mul_nonneg (hb.trans_le hD).le (nn 0),mul_nonneg hb.le (nn 2)]
  have forced (j) : (p j).flow (.inr true) = 0 ∧
      (p j).flow (.inr false) = (if j = 1 then 1 else 0) := by
    have h := DirectedPath.div_flow _ _ (p j) none
    rw [div_new] at h
    have hn := (p j).flow_nonneg (.inr true)
    have hn' := (p j).flow_nonneg (.inr false)
    by_cases eq : j = 1
    · subst j
      refine ⟨miss,?_⟩
      change -((p 1).flow (.inr true) + (p 1).flow (.inr false)) = -(1 : ℤ) at h
      rw [miss,zero_add] at h
      exact neg_inj.mp h
    have off : dest t j ≠ none := by fin_cases j <;> simp +decide [dest] at eq ⊢
    simp [endpointBalance,Ne.symm off,eq] at h ⊢
    omega
  have unit (j) (z : V) :
      div u v (fun a => (p j).flow (.inl a)) z = endpointBalance s (t j) 1 z := by
    have h := DirectedPath.div_flow _ _ (p j) (some z)
    rw [div_old,(forced j).1,(forced j).2] at h
    fin_cases j <;> simp +decide [dest,endpointBalance] at h ⊢ <;>
      first | exact h | exact eq_sub_of_add_eq h
  choose q hq using fun j => exists_directedPath_eq_integerUnitFlow u v (nt j) dag
    (fun a => (p j).flow (.inl a)) (fun a => (p j).flow_nonneg _) (unit j)
  refine ⟨q,fun j a h => ?_,fun a => ?_⟩
  · exact supp j (.inl a) (by rw [hq]; exact h)
  simpa only [routingLoad,← hq,ref] using err (.inl a)

end Exit

theorem corner_iff : Factor (3/2) ↔ Corner (2/3) := by
  refine ⟨?_,improved⟩
  intro sol V A fv fa ev ea u v s t x D b w dag inj nt hw hd hs hδ hx
  have hb : 0 < b := by linarith
  have bd : b ≤ D := by linarith
  have fi : Function.Injective (Exit.dest t) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [Exit.dest,inj.eq_iff]
  have sep (j : Fin 3) : Exit.dest t j ≠ some s := by fin_cases j <;> simp [Exit.dest,nt]
  have pos (j : Fin 3) : 0 < (![D,D,b] : Fin 3 → ℝ) j := by
    fin_cases j <;> simp <;> linarith
  have eq : largest ![D,D,b] = D := by
    apply largest_eq_of_sorted (d:=![D,D,b])
    apply Fin.antitone_iff_succ_le.mpr
    intro i; fin_cases i <;> simp [bd]
  obtain ⟨p,hp,err,pay⟩ := sol _ _ _ _ _ _ _ _ (.inr true) 1 (Exit.ranked dag s t)
    fi sep pos (Exit.balance hw (by linarith) hx) rfl rfl
  rw [eq] at err
  exact Exit.restrict dag nt hb bd p hp err (pay.trans_lt (by simp [Exit.ref]; linarith))

end Msverify.K3.Price
