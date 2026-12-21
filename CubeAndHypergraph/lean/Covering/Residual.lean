import Covering.TileSlice
import Covering.Precision

/-! Count residual letters in all words of a row. Charging each small
component at every residual position avoids a binomial tail estimate. -/
open Finset Classical
noncomputable section
namespace Cube.Tiles
variable {n q R m r : ℕ} [NeZero R] {D : Finset (Fin n)} {i : Fin n}

lemma residual_eq {a b : Fin q} (ha : ¬complete R a) (hb : ¬complete R b)
    (he : residue R a = residue R b) : a = b := by
  have h1 : a.val/R = q/R :=
    Nat.le_antisymm (Nat.div_le_div_right a.isLt.le) (le_of_not_gt ha)
  have h2 : b.val/R = q/R :=
    Nat.le_antisymm (Nat.div_le_div_right b.isLt.le) (le_of_not_gt hb)
  have h3 : a.val%R = b.val%R := congrArg Fin.val he
  apply Fin.ext
  rw [← Nat.mod_add_div a.val R,h1,h3,← h2,Nat.mod_add_div]

lemma residual_at (R : ℕ) [NeZero R] (hi : i ∈ D) (x : Word n q) :
    ((face D x).filter fun y => ¬complete R (y i)).card ≤ R*q^(D.card-1) := by
  have hc : R*q^(D.card-1) = ((univ : Finset (Fin R)) ×ˢ face (D.erase i) x).card := by
    rw [card_product,card_univ,Fintype.card_fin,faceCard,card_erase_of_mem hi]
  rw [hc]
  apply card_le_card_of_injOn (fun y => (residue R (y i),Function.update y i (x i)))
  · intro y hy
    refine mem_product.mpr ⟨mem_univ _,onFace.mpr ?_⟩
    intro j hj
    by_cases he : j = i
    · simp [he]
    dsimp only
    rw [Function.update_of_ne he]
    exact onFace.mp (mem_filter.mp hy).1 j (fun h => hj (mem_erase.mpr ⟨he,h⟩))
  intro y hy z hz he
  funext j
  by_cases hj : j=i
  · subst j
    exact residual_eq (mem_filter.mp hy).2 (mem_filter.mp hz).2 (congrArg Prod.fst he)
  have h : Function.update y i (x i) j = Function.update z i (x i) j :=
    congrFun (congrArg Prod.snd he) j
  simpa [hj] using h

def residual (R : ℕ) (D : Finset (Fin n)) (x : Word n q) :=
  D.filter fun i => ¬complete R (x i)

lemma total_residual (R : ℕ) [NeZero R] (D : Finset (Fin n)) (x : Word n q) :
    ∑ y ∈ face D x, (residual R D y).card ≤ D.card*(R*q^(D.card-1)) := by
  unfold residual
  simp_rw [card_filter]
  rw [sum_comm]
  apply le_trans _ (sum_const_nat (s:=D) (f:=fun _ => R*q^(D.card-1)) (by intros; rfl)).le
  exact sum_le_sum fun i hi => by simpa only [card_filter] using residual_at R hi x

lemma large_components (hm : 0 < m) (hd : D.card = m) (hq : 2*r*R ≤ q)
    (x : Word n q) :
    r*((face D x).filter fun y => ¬m/2 ≤ (free R D y).card).card ≤ q^m := by
  let A := (face D x).filter fun y => ¬m/2 ≤ (free R D y).card
  have h : A.card*m ≤ 2*∑ y ∈ A, (residual R D y).card := by
    rw [mul_sum]
    apply (sum_const_nat (s:=A) (f:=fun _ => m) (by intros; rfl)).symm.le.trans
    apply sum_le_sum
    intro y hy
    have he : (free R D y).card+(residual R D y).card = D.card :=
      card_filter_add_card_filter_not (fun i => complete R (y i))
    have hb := (mem_filter.mp hy).2
    omega
  have hh := total_residual R D x
  rw [hd] at hh
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ h).trans
  have hb : ∑ y ∈ A, (residual R D y).card ≤ m*(R*q^(m-1)) :=
    (sum_le_sum_of_subset (filter_subset ..)).trans hh
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hb)).trans
  calc
    _ = (2*r*R)*q^(m-1)*m := by ring
    _ ≤ q*q^(m-1)*m := by gcongr
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hm]

lemma usable_fraction (hr : 64 ≤ r) (hm : 0 < m) (hd : D.card = m)
    (hq : 2*r*R ≤ q) (x : Word n q) :
    (1-err r)*(q:ℝ)^m ≤ (usable R (m/2) D x).card := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  let A := (face D x).filter fun y => ¬m/2 ≤ (free R D y).card
  have h : (usable R (m/2) D x).card + A.card = q^m :=
    (card_filter_add_card_filter_not (fun y => m/2 ≤ (free R D y).card)).trans
      ((faceCard _ _).trans (by rw [hd]))
  have hc : ((usable R (m/2) D x).card:ℝ) + A.card = (q:ℝ)^m := by exact_mod_cast h
  have he : (r:ℝ)*A.card ≤ (q:ℝ)^m := by exact_mod_cast large_components hm hd hq x
  rw [sub_mul,one_mul,err,one_div,inv_mul_eq_div,sub_le_comm,le_div_iff₀ hr']
  rw [← hc,add_sub_cancel_left,mul_comm]
  exact he.trans_eq hc.symm

end Cube.Tiles
