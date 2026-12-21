import Gaussian

noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass
variable {n r : ℕ}

def plusRow : Mat 1 2 := Matrix.of fun _ _ => 1

theorem plusTU : plusRow.IsTotallyUnimodular := rowTU _ fun _ => ⟨.pos,rfl⟩

theorem plusAction (x : Vec 2) (i : Fin 1) : (plusRow *ᵥ x) i = x 0 + x 1 := by
  simp [plusRow,mulVec,dotProduct,Fin.sum_univ_two]

def splitSet (l u t : Vec n) := Icc (l ⊔ (t-u)) (t - (l ⊔ (t-u)))
theorem splitMem {l u t x : Vec n} :
    x ∈ splitSet l u t ↔ x ∈ Icc l u ∧ t-x ∈ Icc l u := by
  simp only [splitSet,mem_Icc, sup_le_iff, Pi.le_def, Pi.sub_apply, Pi.sup_apply]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨⟨a,fun i => ?_⟩,fun i => ?_,fun i => ?_⟩
    all_goals specialize c i; specialize b i; omega
  · rintro ⟨⟨a,b⟩,c,d⟩
    refine ⟨⟨a,fun i => ?_⟩,fun i => ?_⟩
    all_goals specialize b i; specialize c i; specialize d i; omega

namespace SupportBox
variable {p : Fin n → Law} {l u : Vec n}

theorem twice (h : SupportBox p l u) (i : Fin n) :
    SupportBox (fun _ : Fin 2 => p i) (fun _ => l i) (fun _ => u i) :=
  ⟨fun _ => h.site i,fun _ => h.outside i⟩

def doubled (h : SupportBox p l u) (i : Fin n) := (h.twice i).projected plusTU

variable (h : SupportBox p l u)
include h

theorem doubleMean (i : Fin n) : (h.doubled i).mean = (p i).mean + (p i).mean := by
  rw [doubled,projectedMean]
  simp [liftA,plusRow,mulVec,dotProduct,two_mul]

theorem doubleVar (i : Fin n) : (h.doubled i).variance = 2*(p i).variance := by
  rw [doubled,projectedVar]
  simp [liftA,plusRow,two_mul]

theorem doubleCentral {A : Mat r n} {b : Vec r} (hb : Central A p b) :
    Central A h.doubled (b+b) := by
  change liftA A *ᵥ means p = liftV b at hb
  have e : means h.doubled = means p + means p := funext h.doubleMean
  change liftA A *ᵥ means h.doubled = liftV (b+b)
  rw [e,mulVec_add,hb]
  ext; simp [liftV]

theorem doubleAtom (i : Fin n) (k : ℤ) :
    (h.doubled i).p k = ∑ a ∈ Icc (max (l i) (k-u i)) (k - max (l i) (k-u i)),
      (p i).p a * (p i).p (k-a) := by
  change mass plusRow (fun _ => p i) (fun _ => k) = _
  rw [(h.twice i).event, count]
  apply sum_bij' (fun x _ => x 0) (fun a _ => ![a,k-a])
  · intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    have m := congrFun e 0
    rw [plusAction] at m
    have m0 := mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)
    have m1 := mem_Icc.mp (Fintype.mem_piFinset.mp hx 1)
    change x 0 + x 1 = k at m
    change l i ≤ x 0 ∧ x 0 ≤ u i at m0
    change l i ≤ x 1 ∧ x 1 ≤ u i at m1
    rw [mem_Icc]; omega
  · intro a ha
    rw [mem_Icc] at ha
    apply mem_filter.mpr
    constructor
    · apply mem_Icc.mpr
      constructor <;> intro j <;> fin_cases j <;> simp <;> omega
    · ext j; simp [plusAction]
  · intro x hx
    have e := congrFun (mem_filter.mp hx).2 0
    rw [plusAction] at e
    change x 0 + x 1 = k at e
    ext j; fin_cases j <;> simp; omega
  · intros; rfl
  · intro x hx
    have e := congrFun (mem_filter.mp hx).2 0
    rw [plusAction] at e
    change x 0 + x 1 = k at e
    rw [show k - x 0 = x 1 by omega]
    simp [wt,Fin.prod_univ_two]

theorem doubleBox : SupportBox h.doubled (l+l) (u+u) := by
  constructor
  · intro i
    refine ⟨fun k hk hu => ?_,fun k _ _ => (h.doubled i).lc k⟩
    rw [h.doubleAtom]
    simp only [Pi.add_apply] at hk hu
    apply sum_pos
    · intro j hj
      rw [mem_Icc] at hj
      exact mul_pos ((h.site i).pos _ (by omega) (by omega))
        ((h.site i).pos _ (by omega) (by omega))
    exact nonempty_Icc.mpr (by omega)
  · intro i k hk
    simp only [mem_Icc,Pi.add_apply] at hk
    rw [h.doubleAtom,Icc_eq_empty_of_lt (by omega),sum_empty]

theorem jointDouble (t : Vec n) :
    joint h.doubled t = ∑ x ∈ splitSet l u t, joint p x * joint p (t-x) := by
  simp only [joint,h.doubleAtom]
  rw [prod_univ_sum (fun i => Icc (max (l i) (t i-u i)) (t i - max (l i) (t i-u i)))
    (fun i a => (p i).p a * (p i).p (t i - a))]
  simp only [prod_mul_distrib]
  rfl
end SupportBox
end Mass
