import FiniteCuts
noncomputable section
open Finset Real
namespace Mass.Info

/-- The right-closed version of the common-offset rounder, for offsets in (0,1]. -/
def bump (s t : ℝ) := ⌈t+s⌉ - 1

theorem bumpMono (s : ℝ) : Monotone (bump s) :=
  fun _ _ h => sub_le_sub (Int.ceil_mono (add_le_add_left h _)) le_rfl

theorem bumpAdd (s t : ℝ) (j : ℤ) : bump s (t+j) = bump s t + j := by
  unfold bump
  rw [add_right_comm,Int.ceil_add_intCast]
  omega

theorem bumpInt {s : ℝ} (h : 0 < s ∧ s ≤ 1) (k : ℤ) : bump s k = k := by
  have l := Int.lt_ceil.mpr (show (k:ℝ) < k+s by linarith [h.1])
  have u := Int.ceil_le.mpr (show (k:ℝ)+s ≤ ((k+1:ℤ):ℝ) by push_cast; linarith [h.2])
  unfold bump
  omega

theorem bumpNear {s : ℝ} (h : 0 < s ∧ s ≤ 1) (t : ℝ) :
    ⌊t⌋ ≤ bump s t ∧ bump s t ≤ ⌈t⌉ := by
  have l := bumpMono s (Int.floor_le t)
  have u := bumpMono s (Int.le_ceil t)
  rw [bumpInt h] at l u
  exact ⟨l,u⟩

theorem bumpDiff {s : ℝ} (_h : 0 < s ∧ s ≤ 1) (t u : ℝ) :
    ⌊t-u⌋ ≤ bump s t - bump s u ∧ bump s t - bump s u ≤ ⌈t-u⌉ := by
  have l := bumpMono s (show u+↑⌊t-u⌋ ≤ t by linarith [Int.floor_le (t-u)])
  have r := bumpMono s (show t ≤ u+↑⌈t-u⌉ by linarith [Int.le_ceil (t-u)])
  rw [bumpAdd] at l r
  omega

def threshold (t : ℝ) := (⌊t⌋:ℝ) + 1 - t

theorem bumpLaw (C : Finset ℝ) :
    ∃ (S : Finset ℝ) (p : ℝ → ℝ), Cuts S p ∧
      ∀ t ∈ C, ∑ s ∈ S, p s * (bump s t:ℝ) = t := by
  obtain ⟨S,p,c,e⟩ := cuts (C.image threshold)
  refine ⟨S,p,c,fun t ht => ?_⟩
  have v := e _ (mem_image_of_mem threshold ht) (sub_nonneg.mpr (Int.lt_floor_add_one t).le)
    (show threshold t ≤ 1 by unfold threshold; linarith [Int.floor_le t])
  have eq (s) (hs : s ∈ S) : p s * (bump s t:ℝ) =
      p s * ((⌊t⌋:ℝ)+1) - if s ≤ threshold t then p s else 0 := by
    have a := bumpNear (c.range s hs) t
    have d : bump s t ≤ ⌊t⌋ ↔ s ≤ threshold t := by
      unfold bump threshold
      rw [sub_le_iff_le_add,Int.ceil_le]
      push_cast; constructor <;> intro h <;> linarith
    split
    · rename_i h
      rw [le_antisymm (d.mpr h) a.1]; ring
    rename_i h
    have ll := lt_of_not_ge (mt d.mp h)
    have u := a.2.trans (Int.ceil_le_floor_add_one t)
    rw [show bump s t = ⌊t⌋+1 by omega]; push_cast; ring
  rw [sum_congr rfl eq,sum_sub_distrib,← sum_mul,c.law.norm,one_mul,← sum_filter,v]
  unfold threshold
  ring

def hit (x y : ℤ) : ℝ := if x = y then 1 else 0

theorem collide {S : Finset ℝ} {u : ℝ → ℝ} (c : Cuts S u) {x y : ℝ} (xy : x ≤ y)
    (hx : ∑ s ∈ S, u s * (bump s x:ℝ) = x) (hy : ∑ s ∈ S, u s * (bump s y:ℝ) = y) :
    ∑ s ∈ S, u s * hit (bump s x) (bump s y) = max (1+x-y) 0 := by
  rcases le_total y (x+1) with lo|hi
  · have eq (s) (_ : s ∈ S) : hit (bump s x) (bump s y) =
        1+(bump s x:ℝ)-(bump s y:ℝ) := by
      have a := bumpMono s xy
      have b := bumpMono s lo
      rw [show bump s (x+1) = bump s x + 1 by simpa using bumpAdd s x 1] at b
      unfold hit
      split
      · rename_i h; rw [h]; ring
      rw [show bump s y = bump s x + 1 by omega]; push_cast; ring
    rw [sum_congr rfl (fun s hs => congrArg (u s * ·) (eq s hs)),max_eq_left (by linarith)]
    simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,hx,hy,c.law.norm]
  rw [max_eq_right (by linarith)]
  apply sum_eq_zero
  intro s _
  have a := bumpMono s hi
  rw [show bump s (x+1) = bump s x + 1 by simpa using bumpAdd s x 1] at a
  simp [hit,show bump s x ≠ bump s y by omega]
end Mass.Info
