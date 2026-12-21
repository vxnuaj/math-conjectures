/- Sharp tradeoff on a family having only one positive arc price. -/
import Msverify.EstablishedBounds.OnePriceBound

namespace Msverify.OnePrice

open EstablishedBounds

def price (e : Arc) : ℝ := if e = 23 then 1 else 0
theorem paid (f : Arc → ℝ) : cost price f = f 23 := by simp [cost,price]

theorem price_nonneg (e : Arc) : 0 ≤ price e := by unfold price; split <;> norm_num

theorem reference (n : ℝ) : cost price (x n) = 49 + 10*n := by
  rw [paid,x,show base 23 = 49 by decide,show growth 23 = 10 by decide]
  push_cast
  ring

theorem demanded {n : ℝ} (hn : 0 ≤ n) (i) : 0 < demand n i :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr ((by decide : ∀ j, 0 < qty j) i))
    (mul_nonneg hn (Nat.cast_nonneg _))

theorem largest {n : ℝ} (hn : 0 ≤ n) : C1.largest (demand n) = 18 + 4*n := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    unfold demand qty inc
    split_ifs <;> push_cast <;> linarith
  have h := Finset.le_sup' (demand n) (Finset.mem_univ (0:Fin 3))
  have eq : demand n 0 = 18 + 4*n := by
    rw [demand,show qty 0 = 18 by decide,show inc 0 = 4 by decide]
    push_cast
    ring
  rw [← eq]
  exact h

def way (payLess : Bool) : Fin 3 → List Arc :=
  if payLess then ![[23,16,9,5,3,0],[19,15,14,12,7,1],[23,22,21,18,10,2]]
  else ![[23,16,9,5,3,0],[23,22,21,18,17,9,8,1],[23,22,21,20,15,14,12,11,2]]

theorem ne : ∀ b j, way b j ≠ [] := by decide +kernel

def witness (b : Bool) (i : Fin 3) : DirectedPath tail head source (sink i) := by
  have h₁ : ∀ b j, (way b j).Nodup := by decide +kernel
  have h₂ : ∀ b j, tail ((way b j).head (ne b j)) = source := by decide +kernel
  have h₃ : ∀ b j, head ((way b j).getLast (ne b j)) = sink j := by decide +kernel
  have h₄ : ∀ b j, (way b j).IsChain (fun a b => head a = tail b) := by decide +kernel
  have h₅ : ∀ b j, (source :: (way b j).map head).Nodup := by decide +kernel
  exact ⟨way b i,ne b i,h₁ b i,h₂ b i,h₃ b i,h₄ b i,h₅ b i⟩

theorem affine {p : Routes} {R S : ℕ}
    (check : ∀ e, y p e ≤ base e + R ∧ dy p e ≤ growth e + S)
    {n : ℝ} (hn : 0 ≤ n) (e) :
    load n p e - x n e ≤ (R:ℝ) + n * S := by
  have hb : (y p e:ℝ) ≤ (base e:ℝ) + R := by exact_mod_cast (check e).1
  have hg : (dy p e:ℝ) ≤ (growth e:ℝ) + S := by exact_mod_cast (check e).2
  rw [expand,x]
  nlinarith [mul_le_mul_of_nonneg_left hg hn]

theorem affine_lower {p : Routes} {R S : ℕ}
    (check : ∀ e, base e ≤ y p e + R ∧ growth e ≤ dy p e + S)
    {n : ℝ} (hn : 0 ≤ n) (e) :
    -((R:ℝ) + n * S) ≤ load n p e - x n e := by
  have hb : (base e:ℝ) ≤ (y p e:ℝ) + R := by exact_mod_cast (check e).1
  have hg : (growth e:ℝ) ≤ (dy p e:ℝ) + S := by exact_mod_cast (check e).2
  rw [expand,x]
  nlinarith [mul_le_mul_of_nonneg_left hg hn]

theorem unpriced {n : ℝ} (hn : 0 ≤ n) :
    (∀ p, ∃ e, 13 + 3*n ≤ |load n p e - x n e|) ∧
    (∀ e, |load n (witness false) e - x n e| ≤ 13 + 3*n) := by
  constructor
  · intro p
    by_contra! h
    apply no_smaller hn (p:=p)
    intro e
    push_cast
    linarith [h e]
  intro e
  have u := affine (R:=13) (S:=3) (p:=witness false) (by decide +kernel) hn e
  have l := affine_lower (R:=13) (S:=3) (p:=witness false) (by decide +kernel) hn e
  push_cast at u l
  rw [abs_le]
  constructor <;> linarith

theorem full {n : ℝ} (hn : 0 ≤ n) (p : Routes)
    (h : ∀ e, |load n p e - x n e| < 19 + 4*n) :
    cost price (load n p) = 50 + 11*n := by
  have h0 : y p 19 = 0 := by
    apply drain hn
    intro e
    push_cast
    linarith [h e]
  have hy : y p 23 = 50 := by simpa [h0] using total p
  have hd : dy p 23 = 11 := by
    have t := columns p 23
    omega
  rw [paid,expand,hy,hd]
  push_cast
  ring

theorem cheap {n : ℝ} (hn : 0 ≤ n) :
    cost price (load n (witness true)) = 36 + 8*n ∧
    cost price (load n (witness true)) ≤ cost price (x n) ∧
    (∀ e, load n (witness true) e ≤ x n e + C1.largest (demand n)) ∧
    (∀ e, |load n (witness true) e - x n e| ≤ 19 + 4*n) := by
  have eq : cost price (load n (witness true)) = 36 + 8*n := by
    rw [paid,expand,show y (witness true) 23 = 36 by decide +kernel,
      show dy (witness true) 23 = 8 by decide +kernel]
    push_cast
    ring
  refine ⟨eq,by rw [eq,reference]; linarith,?_,?_⟩
  · intro e
    have u := affine (R:=14) (S:=3) (p:=witness true) (by decide +kernel) hn e
    push_cast at u
    rw [largest hn]
    linarith
  intro e
  have u := affine (R:=14) (S:=3) (p:=witness true) (by decide +kernel) hn e
  have l := affine_lower (R:=19) (S:=4) (p:=witness true) (by decide +kernel) hn e
  push_cast at u l
  rw [abs_le]
  constructor <;> linarith

theorem lower {n : ℝ} (hn : 0 ≤ n) (p : Routes)
    (h : cost price (load n p) ≤ cost price (x n)) :
    ∃ e, 19 + 4*n ≤ |load n p e - x n e| := by
  by_contra! bad
  rw [full hn p bad,reference] at h
  linarith

theorem loss {r : ℝ} (hr : r < 11/10) :
    ∃ n : ℕ, (∀ e, |load n (witness false) e - x n e| ≤ C1.largest (demand n)) ∧
      ∀ p, (∀ e, |load n p e - x n e| ≤ C1.largest (demand n)) →
        r * cost price (x n) < cost price (load n p) := by
  have pos : 0 < 11 - 10*r := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((49*r-50)/(11-10*r))
  have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rw [div_lt_iff₀ pos] at hn
  refine ⟨n,fun e => ?_,fun p h => ?_⟩
  · rw [largest nn]
    linarith [(unpriced nn).2 e]
  rw [reference,full nn p]
  · nlinarith
  intro e
  have t := h e
  rw [largest nn] at t
  linarith

end Msverify.OnePrice
