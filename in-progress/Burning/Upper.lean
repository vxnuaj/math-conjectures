import Burning.Lower
import Mathlib.Data.Fin.VecNotation

namespace Burning
open SimpleGraph
variable {h : ℕ}

/-- Allow a zero-length step in a certificate. -/
def step (h x y : ℕ) : Prop := x = y ∨ parent h x = y ∨ parent h y = x

instance (h x y : ℕ) : Decidable (step h x y) := by unfold step; infer_instance

private lemma travel {x y : V h} (he : step h x.val y.val) :
    ∃ p : (family h).Walk x y, p.length ≤ 1 := by
  by_cases heq : x = y
  · subst y
    exact ⟨.nil, by simp⟩
  have ha : (family h).Adj x y :=
    (fromRel_adj _ _ _).mpr ⟨heq, he.resolve_left (fun ht => heq (Fin.ext ht))⟩
  exact ⟨.cons ha .nil, by simp⟩

private def Covered (h s : ℕ) (f : ℕ → ℕ) (v : ℕ) : Prop :=
  (∃ i, i < 10*h+s ∧ f i = v) ∨
  (∃ i, i < 5*h+s ∧ step h (f i) v) ∨
  ∃ i, i < s ∧ ∃ y, y < 20*h ∧ step h (f i) y ∧ step h y v

private theorem finish (s : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 10*h+s, f i < 20*h)
    (hc : ∀ v < 20*h, Covered h s f v) : CanFinish (family h) (5*h) (10*h+s) := by
  let x (i : Fin (10*h+s)) : V h := ⟨f i.val, hf _ i.isLt⟩
  refine ⟨x, fun v => ?_⟩
  rcases hc v.val v.isLt with ⟨i,hi,he⟩ | ⟨i,hi,he⟩ | ⟨i,hi,y,hy,he,he'⟩
  · refine ⟨⟨i,hi⟩, ?_⟩
    rw [show x ⟨i,hi⟩ = v from Fin.ext he]
    exact ⟨.nil, by simp⟩
  · let j : Fin (10*h+s) := ⟨i, by omega⟩
    obtain ⟨p,hp⟩ := travel (x := x j) (y := v) he
    have := Nat.mul_le_mul_left (5*h) hp
    exact ⟨j,p, by dsimp [j]; omega⟩
  · let j : Fin (10*h+s) := ⟨i, by omega⟩
    let w : V h := ⟨y,hy⟩
    obtain ⟨p,hp⟩ := travel (x := x j) (y := w) he
    obtain ⟨q,hq⟩ := travel (x := w) (y := v) he'
    have := Nat.mul_le_mul_left (5*h) (show p.length + q.length ≤ 2 by omega)
    exact ⟨j,p.append q, by rw [Walk.length_append]; dsimp [j]; omega⟩

def centers11 : Fin 11 → V 1 := ![1, 3, 5, 7, 13, 15, 17, 19, 1, 1, 1]

theorem eleven : CanFinish (family 1) 5 11 := by
  let f := fun i : ℕ => if hi : i < 11 then (centers11 ⟨i,hi⟩).val else 1
  apply finish (h := 1) 1 f (by intro i hi; dsimp [f]; split <;> omega)
  intro v hv
  have c : ∀ v : Fin 20, (∃ i : Fin 11, centers11 i = v) ∨
      (∃ i : Fin 6, step 1 (centers11 ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩).val v.val) ∨
      (∃ y : Fin 20, step 1 1 y.val ∧ step 1 y.val v.val) := by decide +kernel
  rcases c ⟨v,hv⟩ with ⟨i,hi⟩|⟨i,hi⟩|⟨y,h1,h2⟩
  · exact Or.inl ⟨i.val,i.isLt, by simp [f, i.isLt, hi]⟩
  · exact Or.inr (Or.inl ⟨i.val,i.isLt, by simpa [f,show i.val < 11 by omega] using hi⟩)
  · exact Or.inr (Or.inr ⟨0,by decide,y.val,y.isLt,h1,h2⟩)

-- For h ≥ 2 use the first s centers on triples, then take one arm per
-- remaining path vertex before choosing a second one at the first h+3s.
private def schedule (h s i : ℕ) : ℕ :=
  if i < s then 3*i+1
  else if i < 4*h-2*s then 4*h + 4*(i+2*s)
  else if i < 5*h+s then 4*h + 4*(i+5*s-4*h)+2
  else if i < 5*h+5*s then
    let k := i-(5*h+s)
    4*h + 12*(k/4) + 8*((k%4)/2) + 2*(k%2)+1
  else if i < 11*h-7*s then
    let k := i-(5*h+5*s)
    4*h + 4*(h+6*s+k/2)+2+k%2
  else 0

private lemma valid (hh : 2 ≤ h) {s : ℕ} (hs : 2*s ≤ h) :
    ∀ i < 10*h+s, schedule h s i < 20*h := by
  intro i hi
  unfold schedule
  split_ifs <;> (try dsimp only) <;> omega

set_option maxHeartbeats 2000000 in
private lemma cover (hh : 2 ≤ h) {s : ℕ} (hs : 2*s ≤ h) (ht : h ≤ 8*s) :
    ∀ v < 20*h, Covered h s (schedule h s) v := by
  intro v hv
  by_cases hc : v < 4*h
  · by_cases hj : v < 3*s
    · refine Or.inr (Or.inl ⟨v/3, by omega, ?_⟩)
      simp only [schedule, if_pos (show v/3 < s by omega)]
      unfold step parent
      split_ifs <;> omega
    · refine Or.inr (Or.inl ⟨v-2*s, by omega, ?_⟩)
      simp only [schedule, if_neg (show ¬v-2*s < s by omega),
        if_pos (show v-2*s < 4*h-2*s by omega)]
      unfold step parent
      split_ifs <;> omega
  let j := (v-4*h)/4
  have hj : 4*h+4*j ≤ v ∧ v < 4*h+4*j+4 := by unfold j; omega
  by_cases hj' : j < 3*s
  · by_cases hm : j%3 = 1
    · refine Or.inr (Or.inr ⟨j/3, by omega, v-v%2, by omega, ?_⟩)
      simp only [schedule, if_pos (show j/3 < s by omega)]
      unfold step parent
      split_ifs <;> omega
    by_cases hi : v%2 = 0
    · refine Or.inr (Or.inr ⟨j/3, by omega, j, by omega, ?_⟩)
      simp only [schedule, if_pos (show j/3 < s by omega)]
      unfold step parent
      split_ifs <;> omega
    · let i := 5*h+s+4*(j/3)+2*((j%3)/2)+(v%4)/2
      refine Or.inl ⟨i, by unfold i; omega, ?_⟩
      unfold schedule i
      split_ifs <;> (try dsimp only) <;> omega
  by_cases hi : v < 4*h+4*j+2
  · refine Or.inr (Or.inl ⟨j-2*s, by omega, ?_⟩)
    simp only [schedule, if_neg (show ¬j-2*s < s by omega),
      if_pos (show j-2*s < 4*h-2*s by omega)]
    unfold step parent
    split_ifs <;> omega
  by_cases hj'' : j < h+6*s
  · refine Or.inr (Or.inl ⟨j+4*h-5*s, by omega, ?_⟩)
    simp only [schedule, if_neg (show ¬j+4*h-5*s < s by omega),
      if_neg (show ¬j+4*h-5*s < 4*h-2*s by omega),
      if_pos (show j+4*h-5*s < 5*h+s by omega)]
    unfold step parent
    split_ifs <;> omega
  · let i := 5*h+5*s+2*(j-(h+6*s))+v%2
    refine Or.inl ⟨i, by unfold i; omega, ?_⟩
    unfold schedule i
    split_ifs <;> (try dsimp only) <;> omega

theorem exact_number (hh : 0 < h) :
    IsLeast {B | CanFinish (family h) (5*h) B} (10*h+(h+7)/8) := by
  refine ⟨?_, fun _ hc => lower hh hc⟩
  by_cases he : h = 1
  · subst h; exact eleven
  · exact finish _ _ (valid (by omega) (by omega)) (cover (by omega) (by omega) (by omega))

def edges : List (V 1 × V 1) :=
  [(0,1),(1,2),(2,3),(0,4),(4,5),(0,6),(6,7),(1,8),(8,9),(1,10),(10,11),
   (2,12),(12,13),(2,14),(14,15),(3,16),(16,17),(3,18),(18,19)]

def G : SimpleGraph (V 1) := fromRel fun u v => (u,v) ∈ edges

theorem witness : G.IsTree ∧ ¬ CanFinish G 5 10 ∧ CanFinish G 5 11 ∧
    IsLeast {B | CanFinish G 5 B} 11 ∧ (9^2 < Fintype.card (V 1)*5 ∧
      Fintype.card (V 1)*5 = 10^2) := by
  have he : G = family 1 := by
    ext x y
    exact (show ∀ a b : V 1, G.Adj a b ↔ (family 1).Adj a b from by
      unfold G
      decide +kernel) x y
  rw [he]
  exact ⟨tree (by decide), fun hc => (by decide : ¬11 ≤ 10) (lower (h:=1) (by decide) hc),
    eleven, exact_number (h:=1) (by decide), by rw [Fintype.card_fin]; decide⟩
end Burning
