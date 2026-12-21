import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace Cube
noncomputable section
open Classical
variable {n q : ℕ}
abbrev Word (n q : ℕ) := Fin n → Fin q

def face (D : Finset (Fin n)) (x : Word n q) : Finset (Word n q) :=
  univ.filter fun y => ∀ i, i ∉ D → y i = x i

lemma onFace {D : Finset (Fin n)} {x y : Word n q} :
    y ∈ face D x ↔ ∀ i, i ∉ D → y i = x i := by simp [face]

lemma faceCard (D : Finset (Fin n)) (x : Word n q) :
    (face D x).card = q ^ D.card := by
  let f := fun y : Word n q => fun i : D => y i.val
  have eq : (face D x).card = (univ : Finset (D → Fin q)).card := by
    apply card_bij (fun y _ => f y) (fun _ _ => mem_univ _)
    · intro a ha b hb e
      funext i
      by_cases h : i ∈ D
      · exact congrFun e ⟨i,h⟩
      · exact (onFace.mp ha i h).trans (onFace.mp hb i h).symm
    · intro z _
      let y : Word n q := fun i => if h : i ∈ D then z ⟨i,h⟩ else x i
      refine ⟨y,onFace.mpr (fun i hi => dif_neg hi),?_⟩
      funext i
      simp [f,y,i.property]
  simpa [Fintype.card_fun] using eq

lemma parallel (D : Finset (Fin n)) (S : Finset (Word n q)) :
    ∑ x : Word n q, (S ∩ face D x).card = S.card * q ^ D.card := by
  have eq (x : Word n q) : (S ∩ face D x).card =
      ∑ y ∈ S, if x ∈ face D y then 1 else (0 : ℕ) := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext y
    simp [onFace,eq_comm]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_const_nat
  intro y _
  rw [sum_ite_mem,univ_inter]
  simp [faceCard]

/-- For each star set, store one representative per face, with star entries zero. -/
def Valid (z : Fin q) (S : Finset (Fin n) → Finset (Word n q)) : Prop :=
  ∀ A, S A ⊆ face Aᶜ (fun _ => z)

def Hits (S : Finset (Fin n) → Finset (Word n q)) (d l t : ℕ) : Prop :=
  ∀ D : Finset (Fin n), D.card = d → ∀ x : Word n q,
    t ≤ ∑ A ∈ D.powersetCard l, (S A ∩ face D x).card

def total (S : Finset (Fin n) → Finset (Word n q)) (l : ℕ) :=
  ∑ A ∈ univ.powersetCard l, (S A).card

theorem allFaces (z : Fin q) (l : ℕ) :
    total (n := n) (fun A => face Aᶜ (fun _ => z)) l = n.choose l * q^(n-l) := by
  unfold total
  rw [sum_const_nat (m := q^(n-l)),card_powersetCard,card_univ,Fintype.card_fin]
  intro A hA
  rw [faceCard,card_compl,Fintype.card_fin,(mem_powersetCard.mp hA).2]

lemma above (A : Finset (Fin n)) (d : ℕ) (ha : A.card ≤ d) :
    ((univ.powersetCard d).filter fun D => A ⊆ D).card =
    (n-A.card).choose (d-A.card) := by
  have eq : ((univ.powersetCard d).filter fun D => A ⊆ D).card =
      (Aᶜ.powersetCard (d-A.card)).card := by
    apply card_bij (fun D _ => D \ A)
    · intro D hD
      obtain ⟨h1,h2⟩ := mem_filter.mp hD
      exact mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,
        by rw [card_sdiff_of_subset h2,(mem_powersetCard.mp h1).2]⟩
    · intro D hD E hE e
      rw [← sdiff_union_of_subset (mem_filter.mp hD).2, e,
        sdiff_union_of_subset (mem_filter.mp hE).2]
    · intro B hB
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hB
      have dis : Disjoint B A := disjoint_left.mpr fun _ h => mem_compl.mp (sub h)
      refine ⟨B ∪ A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        subset_union_right⟩,?_⟩
      · rw [card_union_of_disjoint dis,sz,Nat.sub_add_cancel ha]
      · ext i
        simp only [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,mem_compl.mp (sub h)⟩⟩
  rw [eq,card_powersetCard,card_compl,Fintype.card_fin]

theorem counting (z : Fin q) (S : Finset (Fin n) → Finset (Word n q))
    {d l t : ℕ} (hd : d ≤ n) (hl : l ≤ d) (_valid : Valid z S) (hits : Hits S d l t) :
    t * (n.choose l * q^(n-l)) ≤ total S l * (d.choose l * q^(d-l)) := by
  let Ds := (univ : Finset (Fin n)).powersetCard d
  let As := (univ : Finset (Fin n)).powersetCard l
  have one (D) (hD : D ∈ Ds) :
      q^n * t ≤ ∑ A ∈ As, if A ⊆ D then (S A).card * q^d else 0 := by
    have sz := (mem_powersetCard.mp hD).2
    have bound := sum_le_sum (s := (univ : Finset (Word n q))) (fun x _ => hits D sz x)
    rw [sum_comm] at bound
    simp_rw [parallel,sz] at bound
    rw [← sum_filter]
    have eq : As.filter (· ⊆ D) = D.powersetCard l := by
      ext A
      simp [As,mem_powersetCard,and_comm]
    rw [eq]
    simpa [Word,Fintype.card_fun] using bound
  have bound := sum_le_sum one
  rw [sum_comm] at bound
  have eq (A) (hA : A ∈ As) : (∑ D ∈ Ds, if A ⊆ D then (S A).card * q^d else 0) =
      (n-l).choose (d-l) * ((S A).card * q^d) := by
    have sz := (mem_powersetCard.mp hA).2
    unfold Ds
    rw [← sum_filter,sum_const_nat (m := (S A).card * q^d) (by intros; rfl),
      above A d (sz.trans_le hl),sz]
  rw [sum_congr rfl eq,← mul_sum _ _ ((n-l).choose (d-l)),← sum_mul As _ (q^d)] at bound
  have b : n.choose d * (q^n*t) ≤ (n-l).choose (d-l) * (total S l * q^d) := by
    simpa [total,Ds,As,card_powersetCard] using bound
  have qpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) z.isLt
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.choose_pos hd) (Nat.pow_pos (n := l) qpos))
  have eq1 : q^n = q^(n-l) * q^l := by rw [← pow_add,Nat.sub_add_cancel (hl.trans hd)]
  have eq2 : q^d = q^(d-l) * q^l := by rw [← pow_add,Nat.sub_add_cancel hl]
  rw [eq1,eq2] at b
  have id := Nat.choose_mul (n := n) hl
  apply le_trans _ (le_trans (Nat.mul_le_mul_left (n.choose l) b) _)
  · simp only [mul_comm,mul_left_comm,mul_assoc, le_refl]
  · rw [← mul_assoc (n.choose l),← id]
    simp only [mul_comm,mul_left_comm,mul_assoc, le_refl]

def vertexHits (S : Finset (Word n q)) (d t : ℕ) : Prop :=
  ∀ D : Finset (Fin n), D.card = d → ∀ x : Word n q, t ≤ (S ∩ face D x).card

theorem slice (hq : 0 < q) (S : Finset (Word n q)) {a d s : ℕ} (ha : a ≤ d)
    (h : vertexHits S a s) : vertexHits S d (q^(d-a)*s) := by
  intro D hd x
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (ha.trans_eq hd.symm)
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hA
  let T := S ∩ face D x
  have one : ∀ y ∈ face D x, s ≤ (T ∩ face A y).card := by
    intro y hy
    apply (h A sz y).trans
    apply card_le_card
    intro z hz
    obtain ⟨hs,hz⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hs,onFace.mpr fun i hi =>
      (onFace.mp hz i (fun hi' => hi (sub hi'))).trans (onFace.mp hy i hi)⟩,hz⟩
  have b := (sum_le_sum one).trans (sum_le_sum_of_subset (subset_univ _))
  rw [parallel,sz,sum_const_nat (m := s) (by intros; rfl), faceCard,hd] at b
  have pos : 0 < q := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := q) (n := a) pos)
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel ha]
  exact b
