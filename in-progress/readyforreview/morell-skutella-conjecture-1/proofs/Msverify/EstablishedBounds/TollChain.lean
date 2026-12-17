/- Insert one more block before a circuit. The number of slots lost increases
   by one while the two routed weights stay fixed. -/
import Msverify.EstablishedBounds.TollCircuit

namespace Msverify.Toll.Circuit

open Finset

variable {V A : Type} [Fintype A] [DecidableEq V] {C : Circuit V A} {k j : ℕ}

theorem input (ok : C.Works (k+j) k) (z : Place ⊕ V) :
    div (C.next k j).tail (C.next k j).head (C.next k j).ref z =
      (C.next k j).netAt (135+2*((k+j:ℕ):ℤ)+((k+1:ℕ):ℤ)) (k+1) (135+2*((k+j:ℕ):ℤ)) z := by
  cases z with
  | inl z =>
    rw [left]
    change div u v (x k j) z + _ + _ + _ = _
    rw [balance]
    simp [next,link,netAt,boundary]
    split_ifs <;> omega
  | inr z =>
    rw [right]
    change div C.tail C.head C.ref z - _ - _ = _
    rw [ok.input]
    simp [next,link,netAt]
    split_ifs <;> omega

def extend (p : Fin 3 → A → ℤ) (i : Fin 3) : Bigger A → ℤ
  | .inl e => witness i e
  | .inr (.inl e) => p i e
  | .inr (.inr a) => if a = 2 then 1 else 0

theorem live_next {p : Fin 3 → A → ℤ} (h : C.live (k+j) p) :
    (C.next k j).live (k+j) (extend p) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rintro (a|a|l)
    · exact bits i a
    · exact h.1 i a
    simp [extend]; tauto
  · intro i z
    cases z with
    | inl z =>
      rw [left]
      change div u v (witness i) z + _ + _ + _ = _
      rw [witness_flow]
      simp +decide [extend,next,endpointBalance]
    | inr z =>
      rw [right]
      change div C.tail C.head (p i) z - _ - _ = _
      rw [h.2.1]
      simp +decide [extend,next,endpointBalance]
  rintro (e|e|l)
  · exact witness_strict k j e
  · exact h.2.2 e
  fin_cases l <;> simp +decide [amount,Fin.sum_univ_three,w,extend,next,abs_lt] <;> omega

variable {p : Fin 3 → Bigger A → ℤ}
def front (p : Fin 3 → Bigger A → ℤ) (i : Fin 3) (e : Wire) := p i (localArc e)
def back (p : Fin 3 → Bigger A → ℤ) (i : Fin 3) (e : A) := p i (rest e)

def Crosses (C : Circuit V A) (k j : ℕ) (p : Fin 3 → Bigger A → ℤ) :=
  ∀ i z, div (C.next k j).tail (C.next k j).head (p i) z =
    endpointBalance (C.next k j).src ((C.next k j).goal i) 1 z

theorem front_eq (hp : Crosses C k j p) (i : Fin 3) (z : Place) :
    div u v (front p i) z = boundary 1 (p i (link 0)) (p i (link 1)) (p i (link 2)) z := by
  have h := hp i (.inl z)
  rw [left] at h
  change div u v (front p i) z + _ + _ + _ = _ at h
  have he : (C.next k j).goal i = .inr (C.goal i) := by by_cases e : i = 2 <;> simp [goal,next,e]
  rw [he] at h
  simp [endpointBalance,next] at h
  unfold boundary
  omega

theorem later_eq (hp : Crosses C k j p) (i : Fin 3) (z : V) :
    div C.tail C.head (back p i) z =
      -(if z = C.goal i then 1 else 0) + (if z = C.early then p i (link 0) else 0) +
      (if z = C.src then p i (link 1) + p i (link 2) else 0) := by
  have h := hp i (.inr z)
  rw [right] at h
  change div C.tail C.head (back p i) z - _ - _ = _ at h
  have he : (C.next k j).goal i = .inr (C.goal i) := by by_cases e : i = 2 <;> simp [goal,next,e]
  rw [he] at h
  simp [endpointBalance,next] at h
  omega

theorem front_sum (hp : Crosses C k j p) (i : Fin 3) :
    p i (link 0) + p i (link 1) + p i (link 2) = 1 := by
  have h := sum_div_eq_zero u v (front p i)
  simp_rw [front_eq hp,boundary] at h
  simp [sum_sub_distrib] at h
  omega

theorem cannot_exit (ok : C.Works (k+j) k) (hb : bit p) (hp : Crosses C k j p)
    (h : within (k+j) (C.next k j).ref p) (i : Fin 3) : p i (link 0) = 0 := by
  by_cases hi : i = 2
  · subst i
    have s : Starts (front p) := by
      intro i z hz
      have nz : ∀ z : Place, z.val < 47 → z ≠ 47 ∧ z ≠ 48 ∧ z ≠ 49 := by decide
      obtain ⟨a,b,c⟩ := nz z hz
      simp [front_eq hp,boundary,a,b,c]
    have h0 := exclusion (f:=front p) (k:=k) (j:=j) (fun i e => hb i (localArc e))
      (fun e => h (localArc e)) s
    have l := front_eq hp 2 47
    rw [net_eq,net,show atNode 47 = (∅,{70}) by decide] at l
    simp +decide [boundary,h0] at l
    omega
  have hn (e) : 0 ≤ back p i e := by
    rcases hb i (rest e) with hl|hl <;> simp [back,hl]
  have ne := ok.early _ hn
  rw [later_eq hp] at ne
  simp [goal,hi,ok.sep.2.2,ok.sep.1.symm] at ne
  rcases hb i (link 0) with h|h <;> omega

theorem extend_ok (ok : C.Works (k+j) k) : (C.next k j).Works (k+j) (k+1) := by
  refine ⟨rank _ _ _ ok,by simp [next,ok.sep.2.2],?_,?_,?_,input ok,?_,?_⟩
  · rintro (e|e|i)
    · simp [next]
    · simpa [next] using ok.stop e
    simp [next]
  · intro y
    change div (C.next k j).tail (C.next k j).head y (.inr C.last) = _
    rw [right,ok.endEq,if_neg ok.sep.2.2.symm,if_neg ok.sep.2.1.symm]
    simp [next]
  · rintro (e|e|i)
    · exact positive k j e
    · exact ok.positive e
    fin_cases i <;> simp [next] <;> omega
  · obtain ⟨p,hp⟩ := ok.realizes
    exact ⟨extend p,live_next hp⟩
  intro p hb hp h
  apply ok.rejects (back p) (fun i e => hb i (rest e)) _ (fun e => h (rest e))
  intro i z
  have hz := cannot_exit ok hb hp h i
  have hs := front_sum (C:=C) (k:=k) (j:=j) hp i
  have h1 : p i (link 1) + p i (link 2) = 1 := by omega
  rw [later_eq (C:=C) (k:=k) (j:=j) hp,hz,h1]
  simp [endpointBalance,sub_eq_add_neg,add_comm]

theorem exists_chain (n m : ℕ) (le : m ≤ n+1) :
    ∃ (V A : Type) (_fv : Fintype V) (_fa : Fintype A) (_ev : DecidableEq V) (_ea : DecidableEq A),
      ∃ C : Circuit V A, C.Works n m := by
  induction m with
  | zero => exact ⟨Fin 3,Unit,inferInstance,inferInstance,inferInstance,inferInstance,_,zero n⟩
  | succ k ih =>
    obtain ⟨V,A,fv,fa,ev,ea,C,ok⟩ := ih (by omega)
    letI := fv
    letI := fa
    letI := ev
    letI := ea
    have eq : k + (n-k) = n := by omega
    have h := extend_ok (k:=k) (j:=n-k) (C:=C) (by rw [eq]; exact ok)
    rw [eq] at h
    exact ⟨Place ⊕ V,Bigger A,inferInstance,inferInstance,inferInstance,inferInstance,_,h⟩

end Msverify.Toll.Circuit
