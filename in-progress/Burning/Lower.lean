import Burning.Tree

namespace Burning
open SimpleGraph
variable {h : ℕ}

private def row (h x : ℕ) := if x < 4*h then x else (x-4*h)/4

-- On a path center a one-step ball can reach only the two inner vertices.
-- On an arm it can reach only that arm among the off-path vertices.
private def Near (h x t : ℕ) : Prop :=
  (x < 4*h ∧ t/4 = x ∧ t%2 = 0) ∨ (4*h ≤ x ∧ t/2 = (x-4*h)/2)

private def Far (h x t : ℕ) : Prop :=
  t/4 = row h x ∨ (t%2 = 0 ∧ t/4 ≤ row h x + 1 ∧ row h x ≤ t/4+1)

private lemma near {x v : V h} {t : ℕ} (hv : v.val = 4*h+t)
    (p : (family h).Walk x v) (hp : p.length ≤ 1) : Near h x.val t := by
  cases p with
  | nil => unfold Near; omega
  | @cons _ y _ e q =>
    cases q with
    | nil =>
      rw [family,fromRel_adj] at e
      unfold Near
      rcases e.2 with e|e <;> unfold parent at e <;> split_ifs at e <;> omega
    | cons => simp at hp

private lemma far {x v : V h} {t : ℕ} (hv : v.val = 4*h+t)
    (p : (family h).Walk x v) (hp : p.length ≤ 2) : Far h x.val t := by
  cases p with
  | nil => unfold Far row; split <;> omega
  | @cons _ y _ e q =>
    have hn := near hv q (by simp at hp; omega)
    rw [family,fromRel_adj] at e
    unfold Far row
    unfold Near at hn
    rcases e.2 with e|e <;> unfold parent at e <;> split_ifs at * <;> omega

private def rank2 (h x t : ℕ) : ℕ :=
  if t/4 = row h x then t%4 else if t/4 < row h x then 4+t%4/2 else 6+t%4/2

private def rank1 (h x t : ℕ) : ℕ :=
  if x < 4*h then t%4/2 else t%2

private lemma inj2 {x t u : ℕ} (ht : Far h x t) (hu : Far h x u)
    (he : rank2 h x t = rank2 h x u) : t = u := by
  unfold Far at *
  unfold rank2 at he
  split_ifs at he <;> omega

private lemma inj1 {x t u : ℕ} (ht : Near h x t) (hu : Near h x u)
    (he : rank1 h x t = rank1 h x u) : t = u := by
  unfold Near at *
  unfold rank1 at he
  split at he <;> omega

private def slot (h r i x t : ℕ) : ℕ :=
  if i < r then 8*i + rank2 h x t
  else if i < r+5*h then 8*r + 2*(i-r) + rank1 h x t
  else 8*r + 10*h + (i-(r+5*h))

private lemma cap2 (h x t : ℕ) : rank2 h x t < 8 := by
  unfold rank2
  split_ifs <;> omega

private lemma cap1 (h x t : ℕ) : rank1 h x t < 2 := by
  unfold rank1
  split <;> omega

private lemma slot_unique {r i j x y t u : ℕ}
    (he : slot h r i x t = slot h r j y u) : i = j := by
  have := cap2 h x t
  have := cap2 h y u
  have := cap1 h x t
  have := cap1 h y u
  unfold slot at he
  split_ifs at he <;> omega

private lemma short {w k n b : ℕ} (hk : w*k ≤ b)
    (hb : b < w * (n+1)) : k ≤ n :=
  Nat.le_of_not_gt fun h => (Nat.not_le_of_lt hb) ((Nat.mul_le_mul_left w h).trans hk)

theorem capacity (r : ℕ) (hr : r ≤ 5*h)
    (hc : CanFinish (family h) (5*h) (10*h+r)) : 16*h ≤ 8*r+15*h := by
  obtain ⟨c,hc⟩ := hc
  let outer (t : Fin (16*h)) : V h := ⟨4*h+t.val, by omega⟩
  choose i p hp using fun t => hc (outer t)
  let code (t : Fin (16*h)) : Fin (8*r+15*h) :=
    ⟨slot h r (i t).val (c (i t)).val t.val, by
      have := cap1 h (c (i t)).val t.val
      have := cap2 h (c (i t)).val t.val
      have := (i t).isLt
      unfold slot
      split_ifs <;> omega⟩
  suffices Function.Injective code by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code this
  intro t u he
  have hs : slot h r (i t).val (c (i t)).val t.val =
      slot h r (i u).val (c (i u)).val u.val := congrArg Fin.val he
  have hi : i t = i u := Fin.ext (slot_unique hs)
  have handle (v : Fin (16*h)) (j : Fin (10*h+r)) (hj : i v = j) :
      ∃ q : (family h).Walk (c j) (outer v), 5*h*q.length ≤ 10*h+r-(j.val+1) := by
    subst j
    exact ⟨p v, hp v⟩
  obtain ⟨q,hq⟩ := handle u (i t) hi.symm
  rw [← hi] at hs
  have ht := hp t
  apply Fin.ext
  unfold slot at hs
  split_ifs at hs with h1 h2
  · apply inj2 (far (v := outer t) (t := t.val) rfl (p t)
      (short ht (by omega))) (far (v := outer u) (t := u.val) rfl q
      (short hq (by omega)))
    omega
  · apply inj1 (near (v := outer t) (t := t.val) rfl (p t)
      (short ht (by omega))) (near (v := outer u) (t := u.val) rfl q
      (short hq (by omega)))
    omega
  · have hl : (p t).length ≤ 0 := short ht (by omega)
    have hl' : q.length ≤ 0 := short hq (by omega)
    have eq0 {x y : V h} (w : (family h).Walk x y) (hw : w.length ≤ 0) : x = y := by
      cases w with
      | nil => rfl
      | cons => simp at hw
    have eq := congrArg Fin.val ((eq0 (p t) hl).symm.trans (eq0 q hl'))
    dsimp [outer] at eq
    omega

theorem lower (hh : 0 < h) {B : ℕ} (hc : CanFinish (family h) (5*h) B) :
    10*h+(h+7)/8 ≤ B := by
  haveI : Nonempty (V h) := ⟨⟨0, by omega⟩⟩
  by_contra! hb
  have := capacity ((h+7)/8-1) (by omega) (hc.mono (by omega))
  omega
end Burning
