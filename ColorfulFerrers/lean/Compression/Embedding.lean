import Compression.Shape

/-! Disjoint levels in the ordered tail of a product. -/
open Finset Function
namespace Ferrers.Stab.Compression

def level (m : ℕ) {n : ℕ} (l : Fin n) : ℕ := 4*m*n + l.val

def height {m n : ℕ} (x : Tail m n) : ℕ := ∑ j, (x j).val

theorem height_strict {m n : ℕ} : StrictMono (height (m := m) (n := n)) := by
  intro x y h
  obtain ⟨le,i,lt⟩ := Pi.lt_def.mp h
  exact sum_lt_sum (fun j _ => le j) ⟨i,mem_univ i,lt⟩

/-- Choose m coordinates freely in the first 4n positions, then fill the
last coordinate to the desired height. There is room for 4n^m such points. -/
theorem embed_level {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (l : Fin n) :
    ∃ f : Fin (4*n^m) ↪ Tail m n, ∀ b, height (f b) = level m l := by
  have hsize : Fintype.card (Fin (4*n^m)) ≤ Fintype.card (Fin m → Fin (4*n)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow hm.ne' 4)
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le hsize
  let s (b) := ∑ j : Fin m, (g b j).val
  have hs (b) : s b ≤ level m l := by
    calc
      s b ≤ ∑ _ : Fin m, 4*n := sum_le_sum fun j _ => (g b j).isLt.le
      _ = 4*m*n := by simp; ring
      _ ≤ level m l := Nat.le_add_right _ _
  have hl : level m l < (4*m+2)*n := by
    unfold level
    rw [add_mul]
    omega
  have small : 4*n ≤ (4*m+2)*n :=
    Nat.mul_le_mul_right n (by omega)
  let fill (b : Fin (4*n^m)) : Tail m n
    | none => ⟨level m l - s b, (Nat.sub_le _ _).trans_lt hl⟩
    | some j => ⟨(g b j).val,(g b j).isLt.trans_le small⟩
  have inj : Injective fill := by
    intro b c e
    apply g.injective
    funext j
    exact Fin.ext (congrArg (fun x : Tail m n => (x (some j)).val) e)
  refine ⟨⟨fill,inj⟩,fun b => ?_⟩
  rw [height,Fintype.sum_option]
  exact Nat.sub_add_cancel (hs b)

end Ferrers.Stab.Compression
