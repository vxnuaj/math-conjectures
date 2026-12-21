import LayerSequence
import MarginMatrix
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables.Binary
open Stable Assignment
variable {h m : ℕ}

abbrev Rows (h m : ℕ) := Fin m → Word h
abbrev W (h m : ℕ) := Fin (h*m) → ℤ → ℝ

def words (y : Vec (h+m)) (j : Fin m) := layer h (y (Fin.natAdd h j))

def family (y : Vec (h+m)) := Fintype.piFinset (words (h := h) (m := m) y)

def d (x : Rows h m) : Fin h → ℕ := counts (fun _ => e) x

def row (y : Vec (h+m)) (i : Fin h) := (y (Fin.castAdd m i)).toNat

def actual (x : Rows h m) := flatten (fun j i => (e (x j) i : ℤ))

def colW (w : W h m) (j : Fin m) (i : Fin h) (a : Bool) := w (cell i j) a.toNat

def weightAll (w : W h m) (x : Rows h m) := ∏ j, weight (colW w j) (x j)

def point (y : Vec (h+m)) := (fiber (marginMatrix h m) (Icc 0 1) y).Nonempty

theorem applyCell (x : Rows h m) (i : Fin h) (j : Fin m) : actual x (cell i j) =
    (e (x j) i:ℤ) := flatCell _ _ _

theorem inside (x : Rows h m) : actual x ∈ Icc 0 1 := by
  apply mem_Icc.mpr
  constructor <;> intro r <;> obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective r
  · exact Int.natCast_nonneg _
  change actual x (cell i j) ≤ 1
  rw [applyCell]
  exact_mod_cast small (x j) i

theorem injective : Function.Injective (actual (h := h) (m := m)) := by
  intro x y eq
  ext j i
  have a := congrFun eq (cell i j)
  rw [applyCell,applyCell,e,e] at a
  cases ax : x j i <;> cases ay : y j i <;> simp_all

theorem realize {X : Vec (h*m)} (hx : X ∈ Icc 0 1) :
    ∃ x : Rows h m, actual x = X := by
  obtain ⟨l,u⟩ := mem_Icc.mp hx
  refine ⟨fun j i => decide (X (cell i j) = 1),gridExt fun i j => ?_⟩
  have a : 0 ≤ X (cell i j) := l _
  have b : X (cell i j) ≤ 1 := u _
  rw [applyCell,e]
  rcases show X (cell i j) = 0 ∨ X (cell i j) = 1 by omega with f|f <;> simp [f]

variable {y : Vec (h+m)}

theorem actualMargin (x : Rows h m) :
    marginMatrix h m *ᵥ actual x = y ↔
      (∀ i, (d x i:ℤ) = y (Fin.castAdd m i)) ∧ x ∈ family (h := h) (m := m) y := by
  rw [satisfies]
  simp only [applyCell,← Nat.cast_sum,family,Fintype.mem_piFinset,words,layer,mem_filter,
    mem_univ,true_and,d,counts,size]

theorem existsWord (hy : point (h := h) (m := m) y) :
    ∃ x ∈ family (h := h) (m := m) y, ∀ i, (d x i:ℤ) = y (Fin.castAdd m i) := by
  obtain ⟨X,hX⟩ := hy
  obtain ⟨l,e⟩ := mem_filter.mp hX
  obtain ⟨x,rfl⟩ := realize (h := h) (m := m) l
  exact ⟨x,((actualMargin x).mp e).symm⟩

theorem onRow (hy : point (h := h) (m := m) y) (i : Fin h) :
    (row y i:ℤ) = y (Fin.castAdd m i) := by
  obtain ⟨x,_,r⟩ := existsWord hy
  simp only [row,← r i,Int.toNat_natCast]

theorem inhabited (hy : point (h := h) (m := m) y) (j : Fin m) :
    (words y j).Nonempty := by
  obtain ⟨x,hx,_⟩ := existsWord hy
  exact ⟨_,Fintype.mem_piFinset.mp hx j⟩

theorem onCol (hy : point (h := h) (m := m) y) (j : Fin m) :
    0 ≤ y (Fin.natAdd h j) ∧ y (Fin.natAdd h j) ≤ h := by
  obtain ⟨v,hv⟩ := inhabited hy j
  rw [← (mem_filter.mp hv).2]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast sizeLe v⟩

theorem wholeWeight (w : W h m) (x : Rows h m) : wt w (actual x) = weightAll w x := by
  rw [wt,← finProdFinEquiv.prod_comp (fun r => w r (actual x r)),Fintype.prod_prod_type_right]
  unfold weightAll
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  change w (cell i j) (actual x (cell i j)) = _
  rw [applyCell]
  rfl

theorem identify (w : W h m) (hy : point (h := h) (m := m) y) :
    count (marginMatrix h m) 0 1 w y =
      ∑ x ∈ family (h := h) (m := m) y with d x = row y, weightAll w x := by
  have equivalence (x : Rows h m) :
      actual x ∈ fiber (marginMatrix h m) (Icc 0 1) y ↔ x ∈ family y ∧ d x = row y := by
    rw [fiber,mem_filter,and_iff_right (inside _),actualMargin,and_comm]
    exact and_congr_right fun _ => by simp only [funext_iff,← onRow hy,Nat.cast_inj]
  have eq : fiber (marginMatrix h m) (Icc 0 1) y =
      ((family (h := h) (m := m) y).filter (fun x => d x = row y)).image actual := by
    ext X
    rw [mem_image]
    constructor
    · intro hX
      obtain ⟨x,rfl⟩ := realize (h := h) (m := m) (mem_filter.mp hX).1
      exact ⟨x,mem_filter.mpr ((equivalence x).mp hX),rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact (equivalence x).mpr (mem_filter.mp hx)
  rw [count,eq,sum_image injective.injOn]
  exact sum_congr rfl fun x _ => wholeWeight w x

theorem fixedDegree (hy : point (h := h) (m := m) y) :
    total (family (h := h) (m := m) y) d (∑ i, row y i) := by
  obtain ⟨v,hv,r⟩ := existsWord hy
  have eq : row (h := h) (m := m) y = d v := by
    ext i
    simp only [row,← r i,Int.toNat_natCast]
  intro x hx
  rw [eq]
  unfold d counts
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset (Fin m)))]
  refine sum_congr rfl fun j _ => ?_
  have a := (mem_filter.mp (Fintype.mem_piFinset.mp hx j)).2
  have b := (mem_filter.mp (Fintype.mem_piFinset.mp hv j)).2
  exact Nat.cast_injective (R := ℤ) (a.trans b.symm)
end Mass.Tables.Binary
