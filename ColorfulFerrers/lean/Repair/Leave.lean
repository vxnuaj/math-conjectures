import Repair.Average

/-! Leave-one-out sampling with a restriction on the empirical two-draw cost. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
namespace Leave

variable {A : Type} [Fintype A] {m : ℕ}

def indices (hm : 0 < m) (h : Fin (m+1)) : Dist (Fin (m+1)) where
  p k := if k = h then 0 else 1/(m:ℝ)
  nn k := by split <;> positivity
  total := by
    have hm' : (0:ℝ) < m := by positivity
    rw [← add_sum_erase _ _ (mem_univ h)]
    simp only [if_pos, zero_add]
    rw [sum_congr rfl (g := fun _ => 1/(m:ℝ))
      (fun i hi => if_neg (mem_erase.mp hi).1)]
    simp [card_erase_of_mem, hm'.ne']

def training (hm : 0 < m) (h : Fin (m+1)) (x : Fin (m+1) → A) : Dist A where
  p a := (indices hm h).mass fun i => x i = a
  nn a := Dist.mass_nn _ _
  total := by
    simp only [Dist.mass, Dist.avg]
    rw [sum_comm]
    simp [Dist.total]

theorem training_avg (hm : 0 < m) (h : Fin (m+1)) (x : Fin (m+1) → A)
    (F : A → ℝ) :
    (training hm h x).avg F = (indices hm h).avg (fun i => F (x i)) := by
  simp only [Dist.avg, training, Dist.mass, sum_mul]
  rw [sum_comm]
  simp

theorem atom (hm : 0 < m) (h : Fin (m+1)) (x : Fin (m+1) → A)
    (i : Fin (m+1)) (hi : h ≠ i) : 1/(m:ℝ) ≤ (training hm h x).p (x i) := by
  have hl := (indices hm h).atom_le (P := fun j => x j = x i) (x := i) rfl
  simpa only [indices, if_neg (Ne.symm hi), training] using hl

theorem min_atom (hm : 0 < m) (h : Fin (m+1)) (x : Fin (m+1) → A)
    (a : A) (ha : 0 < (training hm h x).p a) : 1 ≤ (m:ℝ) * (training hm h x).p a := by
  rw [mul_comm, ← div_le_iff₀ (by positivity : (0:ℝ) < m)]
  simp only [training, Dist.mass, Dist.avg] at ha
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ha.ne'
  by_cases e : h = i
  · subst i; simp [indices] at hi
  by_cases g : x i = a
  · subst a; exact atom hm h x i e
  simp [g] at hi

theorem training_update (hm : 0 < m) (h : Fin (m+1)) (x : Fin (m+1) → A)
    (a : A) : training hm h (update x h a) = training hm h x := by
  have e : ∀ b, (training hm h (update x h a)).p b = (training hm h x).p b := by
    intro b
    simp only [training, Dist.mass, Dist.avg]
    apply sum_congr rfl
    intro i _
    by_cases g : i = h
    · subst i; simp [indices]
    simp [update_of_ne g]
  generalize training hm h (update x h a) = q₁ at *
  generalize training hm h x = q₂ at *
  cases q₁; cases q₂
  simp only [Dist.mk.injEq]
  exact funext e

def iid (w : Dist A) (m : ℕ) :=
  Dist.tensor (V := fun _ : Fin (m+1) => A) (fun _ => w)

theorem hold_avg (w : Dist A) (hm : 0 < m) (h : Fin (m+1))
    (G : Dist A → A → ℝ) :
    (iid w m).avg (fun x => G (training hm h x) (x h)) =
      (iid w m).avg (fun x => w.avg (G (training hm h x))) := by
  unfold iid
  rw [Dist.redraw _ h]
  simp only [training_update, update_self]

def pair (q : Dist A) (f : A → A → ℝ) := q.avg (fun a => q.avg (f a))

theorem coord_pair (w : Dist A) (i j : Fin (m+1))
    (f : A → A → ℝ) (hd : ∀ a b, f a a ≤ f a b) :
    (iid w m).avg (fun x => f (x i) (x j)) ≤ pair w f := by
  unfold iid
  rw [Dist.reset _ i]
  apply w.mono
  intro a
  by_cases e : j = i
  · rw [e]
    simp only [update_self, Dist.const]
    exact (w.const (f a a)).symm.le.trans (w.mono (hd a))
  simp only [update_self, update_of_ne e]
  rw [Dist.reset _ j]
  simp only [update_self, Dist.const]
  exact le_rfl

theorem hold_pair (w : Dist A) (hm : 0 < m) (h : Fin (m+1))
    (f : A → A → ℝ) (hd : ∀ a b, f a a ≤ f a b) :
    (iid w m).avg (fun x => pair (training hm h x) f) ≤ pair w f := by
  simp only [pair, training_avg]
  rw [(iid w m).swap (indices hm h)]
  apply Dist.upper
  intro i
  rw [(iid w m).swap (indices hm h)]
  exact Dist.upper _ fun j => coord_pair w i j f hd

theorem half_good (w : Dist A) (F : A → ℝ) (hf : ∀ a, 0 ≤ F a)
    (c : ℝ) (hc : 0 ≤ c) (h : w.avg F ≤ c) :
    1 / 2 ≤ w.mass (fun a => F a ≤ 2 * c) := by
  rcases hc.eq_or_lt with hz|hp
  · have hz' := (w.nonneg hf).antisymm (h.trans_eq hz.symm)
    refine (show (1:ℝ) / 2 ≤ 1 by norm_num).trans ?_
    rw [← w.const 1]
    apply w.mono'
    intro a ha
    have e := (sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (w.nn a) (hf a))).mp hz'.symm a (mem_univ a)
    have fa := (mul_eq_zero.mp e).resolve_left ha.ne'
    simp [fa, ← hz]
  have e := w.threshold (fun a => ¬ F a ≤ 2 * c)
    (show 0 < 2 * c by positivity) hf (fun _ ha => (not_le.mp ha).le)
  have hs : w.mass (fun a => F a ≤ 2 * c) + w.mass (fun a => ¬ F a ≤ 2 * c) = 1 := by
    rw [Dist.mass, Dist.mass, ← Dist.add, ← w.const 1]
    apply w.congr
    intro a
    by_cases ha : F a ≤ 2 * c <;> simp [ha]
  have he : w.avg F / (2 * c) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem sum_avg (w : Dist A) {B : Type} [Fintype B] (F : B → A → ℝ) :
    ∑ b, w.avg (F b) = w.avg (fun a => ∑ b, F b a) := by
  simp only [Dist.avg, mul_sum]
  rw [sum_comm]

end Leave
open Leave

/-- Select an empirical law from a leave-one-out bound on a test statistic.
Only samples meeting the pair cost threshold enter the assumed bound. -/
theorem select_hold {A : Type} [Fintype A] (w : Dist A) (m : ℕ) (hm : 0 < m)
    (f : A → A → ℝ) (hn : ∀ a b, 0 ≤ f a b) (hd : ∀ a b, f a a ≤ f a b)
    (T : Dist A → A → ℝ) (ht : ∀ q a, 0 ≤ T q a)
    (count : ∀ (x : Fin (m+1) → A) (q : Fin (m+1) → Dist A),
      (∀ h a, 0 < (q h).p a → 1 ≤ (m:ℝ)*(q h).p a) →
      (∀ h k, h ≠ k → 0 < (q h).p (x k)) →
      (∑ h, if (q h).avg (fun a => (q h).avg (f a)) ≤ 2 * w.avg (fun a => w.avg (f a))
        then T (q h) (x h) else 0) ≤ 3) :
    ∃ q : Dist A, (∀ a, 0 < q.p a → 1 ≤ (m:ℝ) * q.p a) ∧
      q.avg (fun a => q.avg (f a)) ≤ 2 * w.avg (fun a => w.avg (f a)) ∧
      w.avg (T q) ≤ 6/(m:ℝ) := by
  have hm' : (0:ℝ) < m := by positivity
  let G := fun (q : Dist A) a =>
    if pair q f ≤ 2 * pair w f then T q a else 0
  have hpair (q : Dist A) : 0 ≤ pair q f :=
    q.nonneg fun a => q.nonneg (hn a)
  by_contra! h
  have low (i : Fin (m+1)) : 3 / (m:ℝ) ≤
      (iid w m).avg (fun x => G (training hm i x) (x i)) := by
    rw [hold_avg w hm i G]
    let u := iid w m
    let good := fun x => pair (training hm i x) f ≤ 2 * pair w f
    have hh : 1 / 2 ≤ u.mass good := half_good u _ (fun x => hpair (training hm i x))
      (pair w f) (hpair _) (hold_pair w hm i f hd)
    calc
      _ = 6 / (m:ℝ) * (1 / 2) := by ring
      _ ≤ 6 / (m:ℝ) * u.mass good := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by
        rw [← u.scale]
        apply u.mono
        intro x
        by_cases hg : good x
        · rw [if_pos hg]
          apply le_trans (h _ (min_atom hm i x) hg).le
          exact w.mono fun a => by simp only [G, if_pos (show pair _ _ ≤ _ from hg), le_refl]
        · rw [if_neg hg]
          exact w.nonneg fun a => by unfold G; split <;> [exact ht _ _; exact le_rfl]
  have high (x : Fin (m+1) → A) :
      (∑ h, G (training hm h x) (x h)) ≤ 3 := by
    apply count x (fun h => training hm h x) (fun h => min_atom hm h x)
    exact fun h k hk => lt_of_lt_of_le (by positivity) (atom hm h x k hk)
  have hs := sum_le_sum (s := univ) (fun i _ => low i)
  rw [sum_avg (iid w m) (fun h x => G (training hm h x) (x h))] at hs
  have hl := hs.trans ((iid w m).upper high)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hl
  rw [← mul_div_assoc, div_le_iff₀ hm'] at hl
  linarith

end Ferrers.Stab
