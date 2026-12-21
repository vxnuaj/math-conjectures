/- Two witnesses. Each uses constant bit patterns across middle blocks.
   The zero-cost witness has just one exceptional arc, P row 8. -/
import Msverify.EstablishedBounds.UnboundedBound

namespace Msverify.Unbounded

variable {n : ℕ}

def wp (cheap : Bool) : Fin 4 → Fin 23 → ℤ :=
  if cheap then
      ![![1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0],
        ![0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
        ![0,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0],
        ![0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,1,0,0,1,0,1,1,0]]
  else
      ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
        ![0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
        ![0,0,1,0,0,0,0,0,0,0,1,0,0,1,1,1,0,0,1,1,0,0,0],
        ![0,0,0,1,0,1,0,0,1,1,0,0,0,0,0,0,0,0,1,0,1,1,0]]

def wm (cheap : Bool) : Fin 4 → Fin 38 → ℤ :=
  if cheap then
      ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,1,0,0,1,0],
        ![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,0,0,1,0,0,1,0,1,1,1,0,0,0,0,0],
        ![0,0,0,0,0,0,0,1,0,0,1,1,1,0,0,0,0,0,0,0,1,0,0,0,1,1,0,0,1,1,0,0,0,1,0,0,0,1],
        ![1,0,0,0,1,1,0,0,0,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]]
  else
      ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
        ![0,0,0,1,1,1,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0],
        ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,1,0,0,1,0,0,1,1,0,0,0,1,0,0,1,0],
        ![1,0,0,0,1,0,1,1,0,0,1,1,1,0,0,0,0,0,0,0,1,0,0,0,1,1,0,0,1,1,0,0,0,0,1,1,0,0]]

def wt (cheap : Bool) : Fin 4 → Fin 15 → ℤ :=
  if cheap then
      ![![0,0,0,0,0,0,1,0,0,0,0,0,0,0,1],
        ![0,1,0,0,0,0,0,0,1,0,0,1,1,1,1],
        ![0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
        ![0,0,0,1,1,1,0,0,0,1,0,0,0,0,0]]
  else
      ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
        ![1,0,0,0,1,1,0,0,0,0,1,1,1,1,1],
        ![0,0,0,0,0,0,1,0,0,0,0,0,0,0,1],
        ![0,0,1,0,0,0,0,0,0,0,0,0,1,1,1]]

def wi (cheap : Bool) : Fin 4 → Fin 4 → ℤ :=
  if cheap then
      ![![0,0,1,0],
        ![0,1,0,0],
        ![1,0,0,0],
        ![0,0,0,1]]
  else
      ![![0,0,0,0],
        ![0,1,0,0],
        ![0,0,1,0],
        ![0,0,0,1]]

def unit (i j : Fin 4) : ℤ := if i = j then 1 else 0
def bits (cheap : Bool) (n : ℕ) (i : Fin 4) : Arc n → ℤ :=
  pack (wp cheap i) (fun _ => wm cheap i) (wt cheap i)

theorem prev_bits (c : Bool) (i : Fin 4) (j : Fin (n+1)) :
    prev (bits c n i) j = wi c i := by
  induction j using Fin.cases with
  | zero =>
    rw [prev_zero,edgeP]
    funext b
    cases c <;> fin_cases b <;> fin_cases i <;> rfl
  | succ k =>
    rw [prev_succ,edgeM]
    funext b
    cases c <;> fin_cases b <;> fin_cases i <;> rfl

theorem bits_positive (c : Bool) (i : Fin 4) (a : Arc n) : 0 ≤ bits c n i a := by
  have p : ∀ b j a, 0 ≤ wp b j a := by decide +kernel
  have m : ∀ b j a, 0 ≤ wm b j a := by decide +kernel
  have t : ∀ b j a, 0 ≤ wt b j a := by decide +kernel
  rcases a with e|⟨_,e⟩|e
  · exact p c i e
  · exact m c i e
  · exact t c i e

set_option maxHeartbeats 1000000 in
theorem bits_balanced (c : Bool) (i : Fin 4) (w : Node n) :
    div (tail n) (head n) (bits c n i) w = endpointBalance none (sink i) 1 w := by
  have eq : intMultiflowBalance none sink (unit i) w = endpointBalance none (sink i) 1 w := by
    unfold intMultiflowBalance
    rw [Finset.sum_eq_single i]
    · simp [unit]
    · intro j _ h
      simp [unit,h.symm,endpointBalance]
    · simp
  rw [← eq]
  apply (balance _ _).mp _ w
  simp_rw [prev_bits]
  change RP (wp c i) (unit i) ∧ (∀ _k : Fin n, RM (wm c i) (wi c i)) ∧ RT (wt c i) (wi c i)
  refine ⟨?_,fun _ => ?_,?_⟩ <;> cases c <;> fin_cases i <;> constructor <;> decide +kernel

theorem witness (n : ℕ) (c : Bool) : ∃ p : Routes n, ∀ i a, bits c n i a = (p i).flow a := by
  have path (i : Fin 4) := exists_directedPath_eq_integerUnitFlow
    (tail n) (head n) (off i) (dag n) (bits c n i) (bits_positive c i) (bits_balanced c i)
  choose p hp using path
  exact ⟨p,hp⟩

def achieved {a : ℕ} (d : ℤ) (b : Fin 4 → Fin a → ℤ) (e : Fin a) : ℤ :=
  ∑ i, qty d i * b i e

def radius (d : ℤ) (c : Bool) : ℤ := if c then d-1 else d-5

theorem errorP (d : ℤ) (hd : 21 ≤ d) (c : Bool) (e : Fin 23)
    (ok : c = true → e ≠ 8) :
    |achieved d (wp c) e - px d e| ≤ radius d c := by
  rw [abs_le]
  cases c <;> fin_cases e <;> simp [achieved,Fin.sum_univ_four,qty,wp,px,radius] at * <;> omega

set_option maxHeartbeats 1000000 in
theorem errorM (d h : ℤ) (hd : 21 ≤ d) (hh : 3 ≤ h ∧ h ≤ d-19) (c : Bool) (e : Fin 38) :
    |achieved d (wm c) e - mx d h e| ≤ radius d c := by
  rw [abs_le]
  cases c <;> fin_cases e <;> simp [achieved,Fin.sum_univ_four,qty,wm,mx,radius] <;> omega

theorem errorT (d : ℤ) (hd : 21 ≤ d) (c : Bool) (e : Fin 15) :
    |achieved d (wt c) e - tx d e| ≤ radius d c := by
  rw [abs_le]
  cases c <;> fin_cases e <;> simp [achieved,Fin.sum_univ_four,qty,wt,tx,radius] <;> omega

theorem witness_bounds (n : ℕ) (c : Bool) :
    ∃ p : Routes n, (c = true → load p (.inl 22) = 0 ∧ load p (.inl 8) = 0) ∧
      ∀ a, (c = true → a ≠ .inl 8) → |load p a - x n a| ≤ (radius (D n) c : ℝ) := by
  obtain ⟨p,hp⟩ := witness n c
  refine ⟨p,?_,?_⟩
  · intro h
    subst c
    simp only [← cast_whole,whole,intRoutingLoad,← hp]
    simp [bits,pack,wp,Fin.sum_univ_four]
  have err (a : Arc n) (ok : c = true → a ≠ .inl 8) :
      |whole p a - ref n a| ≤ radius (D n) c := by
    unfold whole intRoutingLoad
    simp_rw [← hp]
    rcases a with e|⟨j,e⟩|e
    · exact errorP _ (minD n) c e (fun h he => ok h (congrArg Sum.inl he))
    · exact errorM _ _ (minD n) (range_gap j) c e
    · exact errorT _ (minD n) c e
  intro a ok
  rw [← cast_whole,x]
  exact_mod_cast err a ok

theorem strict_witness (n : ℕ) :
    ∃ p : Routes n, ∀ a, |load p a - x n a| ≤ (n:ℝ) + 16 := by
  obtain ⟨p,_,hp⟩ := witness_bounds n false
  refine ⟨p,fun a => ?_⟩
  have e := hp a (by simp)
  simp [radius,D] at e
  linarith

open EstablishedBounds

theorem free_witness (n : ℕ) :
    ∃ p : Routes n, cost price (load p) = 0 ∧
      load p (.inl 8) - x n (.inl 8) = -((n:ℝ) + 22) ∧
      ∀ a, a ≠ .inl 8 → |load p a - x n a| ≤ (n:ℝ) + 20 := by
  obtain ⟨p,h,hp⟩ := witness_bounds n true
  obtain ⟨hz,he⟩ := h rfl
  refine ⟨p,by rw [paid,hz],?_,fun a ha => ?_⟩
  · rw [he]
    change 0 - ((D n + 1 : ℤ) : ℝ) = _
    unfold D
    push_cast
    ring
  have e := hp a (fun _ => ha)
  simp [radius,D] at e
  linarith

end Msverify.Unbounded
