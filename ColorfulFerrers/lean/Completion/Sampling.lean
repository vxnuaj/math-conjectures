import Compression.Upper

/-! Fitting with a selection event on the ordered sample, including nonsymmetric events. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist Leave

variable {A : Type} [Fintype A] {m : ℕ}

/-- The ordered training sample. -/
def draws (w : Dist A) (m : ℕ) := tensor (V := fun _ : Fin m => A) (fun _ => w)

def empirical (hm : 0 < m) (x : Fin m → A) : Dist A where
  p a := ∑ j, if x j = a then 1/(m:ℝ) else 0
  nn _ := sum_nonneg fun _ _ => by split <;> positivity
  total := by
    rw [sum_comm]
    simp [show (m:ℝ) ≠ 0 by positivity]

theorem empirical_support (hm : 0 < m) (x : Fin m → A) (a : A) :
    0 < (empirical hm x).p a ↔ ∃ j, x j = a := by
  constructor
  · intro h
    by_contra! none
    simp [empirical,none] at h
  rintro ⟨j,rfl⟩
  simp only [empirical]
  apply sum_pos'
  · intro i _; split <;> positivity
  exact ⟨j,mem_univ _,by rw [if_pos rfl]; positivity⟩

/-- Removing position h leaves a sample in the original order. -/
def remaining (h : Fin (m+1)) (x : Fin (m+1) → A) (i : Fin m) := x (h.succAbove i)

theorem empirical_remaining (hm : 0 < m) (h : Fin (m+1)) (x : Fin (m+1) → A) :
    empirical hm (remaining h x) = training hm h x := by
  have aux (a : A) : (empirical hm (remaining h x)).p a = (training hm h x).p a := by
    simp only [empirical, training, Dist.mass, Dist.avg]
    rw [Fin.sum_univ_succAbove _ h]
    simp [indices,remaining,Fin.succAbove_ne]
  cases u : empirical hm (remaining h x) with
  | mk a _ _ =>
    cases v : training hm h x with
    | mk b _ _ =>
      simp only [u,v] at aux
      simp only [Dist.mk.injEq]
      exact funext aux

theorem remaining_avg (w : Dist A) (h : Fin (m+1)) (G : (Fin m → A) → A → ℝ) :
    (iid w m).avg (fun x => G (remaining h x) (x h)) =
      (draws w m).avg (fun u => w.avg (G u)) := by
  rw [(draws w m).swap w, ← times_avg w _ (fun z => G z.2 z.1)]
  let e := (Fin.insertNthEquiv (fun _ => A) h).symm
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  change (∏ j, w.p (x j)) * G (remaining h x) (x h) =
    (w.p (x h) * ∏ i : Fin m, w.p (x (h.succAbove i))) * G (remaining h x) (x h)
  rw [Fin.prod_univ_succAbove _ h]

/-- A selected sample can be chosen with small average held-out cost.
The event can distinguish permutations of the same multiset of labels. -/
theorem select_event (w : Dist A) (hm : 0 < m) (event : (Fin m → A) → Prop)
    (half : 1 / 2 ≤ (draws w m).mass event)
    (T : Dist A → A → ℝ)
    (count : ∀ x : Fin (m+1) → A,
      (∑ h, if event (remaining h x) then T (training hm h x) (x h) else 0) ≤ 3) :
    ∃ u, event u ∧ w.avg (T (empirical hm u)) ≤ 6 / (m:ℝ) := by
  let G := fun (u : Fin m → A) a => if event u then T (empirical hm u) a else 0
  have hm' : (0:ℝ) < m := by positivity
  by_contra! h
  have low (i : Fin (m+1)) : 3 / (m:ℝ) ≤
      (iid w m).avg (fun x => G (remaining i x) (x i)) := by
    rw [remaining_avg]
    calc
      _ = 6 / (m:ℝ) * (1 / 2) := by ring
      _ ≤ 6 / (m:ℝ) * (draws w m).mass event := mul_le_mul_of_nonneg_left half (by positivity)
      _ ≤ _ := by
        rw [← Dist.scale]
        apply Dist.mono
        intro x
        by_cases g : event x
        · simpa only [G,if_pos g] using (h _ g).le
        simp [G,g]
  have high (x : Fin (m+1) → A) : (∑ i, G (remaining i x) (x i)) ≤ 3 := by
    simpa only [G,empirical_remaining] using count x
  have hs := sum_le_sum (s := univ) fun i _ => low i
  rw [sum_avg (iid w m) (fun i x => G (remaining i x) (x i))] at hs
  have hl := hs.trans ((iid w m).upper high)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hl
  rw [← mul_div_assoc,div_le_iff₀ hm'] at hl
  linarith

end Ferrers.Stab
