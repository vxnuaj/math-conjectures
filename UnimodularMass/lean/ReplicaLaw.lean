import ConvexOrder
import InfiniteMaximum

/-! The aggregate product for a rectangular array of independent copies. -/
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {r n : ℕ} {p : Fin n → Law} {l u : Vec n}

abbrev Sheet (n k : ℕ) := Fin n → Vec k

def row (k : ℕ) : Mat 1 k := Matrix.of fun _ _ => 1

theorem rowTU (k : ℕ) : (row k).IsTotallyUnimodular := Mass.rowTU _ fun _ => ⟨.pos,rfl⟩

theorem action {k : ℕ} (x : Vec k) : (row k *ᵥ x) 0 = ∑ j, x j := by
  simp [row,mulVec,dotProduct]

def band (k : ℕ) (l u : ℤ) : Finset (Vec k) :=
  Icc (fun _ => l) (fun _ => u)

theorem bandMem {k : ℕ} {a b : ℤ} {x : Vec k} :
    x ∈ band k a b ↔ ∀ j, x j ∈ Icc a b := by
  simp [band,Pi.le_def,forall_and]

theorem within {k : ℕ} {a b : ℤ} {x : Vec k} (hx : x ∈ band k a b) :
    ∑ j, x j ∈ Icc (k • a) (k • b) := by
  rw [mem_Icc]
  have h := bandMem.mp hx
  have hl := sum_le_sum (s := univ) fun i _ => (mem_Icc.mp (h i)).1
  have hu := sum_le_sum (s := univ) fun i _ => (mem_Icc.mp (h i)).2
  simpa only [sum_const,card_univ,Fintype.card_fin] using And.intro hl hu

variable (h : SupportBox p l u) (k : ℕ)
include h

theorem siteBox (i : Fin n) : SupportBox (fun _ : Fin k => p i)
    (fun _ => l i) (fun _ => u i) :=
  ⟨fun _ => h.site i, fun _ => h.outside i⟩

def conv (b : SupportBox p l u) (k : ℕ) (i : Fin n) : Law :=
  (siteBox b k i).projected (rowTU k)

theorem atom (i : Fin n) (t : ℤ) :
    (conv h k i).p t = ∑ v ∈ band k (l i) (u i) with ∑ j, v j = t,
      ∏ j, (p i).p (v j) := by
  simpa only [action] using! (siteBox h k i).atomSum (row k) t

theorem corner (i : Fin n) (t : ℤ) (ht : t ∈ Icc (l i) (u i)) :
    0 < (conv h k i).p (k • t) := by
  rw [atom]
  apply sum_pos' (fun v _ => prod_nonneg (fun j _ => (p i).nonneg _))
  exact ⟨fun _ => t,mem_filter.mpr ⟨bandMem.mpr (fun _ => ht), by simp⟩,
    prod_pos fun _ _ => h.positive i _ ht⟩

theorem box : SupportBox (conv h k) (k • l) (k • u) := by
  constructor
  · intro i
    refine ⟨fun t ht hu => (conv h k i).interval _ _ _ ht hu ?_ ?_,
      fun i _ _ => (conv h k _).lc i⟩
    · exact corner h k i _ (left_mem_Icc.mpr (h.endpoints i))
    · exact corner h k i _ (right_mem_Icc.mpr (h.endpoints i))
  · intro i t ht
    rw [atom]
    apply sum_eq_zero
    intro x hx
    obtain ⟨m,rfl⟩ := mem_filter.mp hx
    exact (ht (within m)).elim

theorem mean (i : Fin n) : (conv h k i).mean = k * (p i).mean := by
  simpa [conv,liftA,row,mulVec,dotProduct] using (siteBox h k i).projectedMean (rowTU k)

theorem variance (i : Fin n) : (conv h k i).variance = k * (p i).variance := by
  simpa [conv,liftA,row] using (siteBox h k i).projectedVar (rowTU k)

theorem center {A : Mat r n} {b : Vec r} (hb : Central A p b) :
    Central A (conv h k) (k • b) := by
  change liftA A *ᵥ means p = liftV b at hb
  have e : means (conv h k) = (k:ℝ) • means p := funext (mean h k)
  change liftA A *ᵥ means (conv h k) = liftV (k • b)
  rw [e,mulVec_smul,hb]
  ext; simp [liftV]

end Mass.Replicas
