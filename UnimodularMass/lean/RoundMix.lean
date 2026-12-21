import BranchEntropy
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Info
variable {n r : ℕ} {B : Finset (Vec n)} {A : Mat r n} {b : Vec r} {p q : Vec n → ℝ}
    {T : Finset ℝ} {u : ℝ → ℝ} {i : Fin n} {k : Vec r → ℝ → ℤ}

def coord (i : Fin n) (x : Vec n) : ℤ := x i

def coordMean (B : Finset (Vec n)) (p : Vec n → ℝ) (i : Fin n) :=
  ∑ x ∈ B, p x * (coord i x:ℝ)

theorem meanCoord (B : Finset (Vec n)) (p : Vec n → ℝ) (i : Fin n) :
    coordMean B p i = bary B p i :=
  sum_congr rfl fun _ _ => mul_comm _ _

/-- Invariant under successive splittings. Coordinates already determined
by the demand are rounded between the two nearest integers to their means. -/
structure Ruled (A : Mat r n) (B : Finset (Vec n)) (b : Vec r)
    (p q : Vec n → ℝ) : Prop where
  law : OnSet B q
  onFiber : ∀ x, A *ᵥ x ≠ b → q x = 0
  order : boxOrder B p q
  retains : ∀ i, fixed p A.mulVec (coord i) → Near B q (coord i) (coordMean B p i)

def decodes (p : Vec n → ℝ) (A : Mat r n) (J : Finset (Fin n)) : Prop :=
  ∀ x, p x ≠ 0 → ∀ y, p y ≠ 0 → A *ᵥ x = A *ᵥ y → (∀ i ∈ J, x i = y i) → x = y

theorem determined (_hp : OnSet B p) (d : decodes p A ∅) : Hcond A B p = 0 := by
  rw [Dual.sumEnergy]
  apply sum_eq_zero
  intro x hx
  by_cases e : p x = 0
  · simp [e]
  have v : pushed A B p (A *ᵥ x) = p x := by
    refine sum_eq_single_of_mem x (mem_filter.mpr ⟨hx,rfl⟩) (fun y hy ne => ?_)
    by_contra nz
    exact ne (d y nz x e (mem_filter.mp hy).2 (by simp))
  rw [v,sub_self,mul_zero]

theorem branchDecodes {J : Finset (Fin n)} (d : decodes p A (insert i J)) (B : Finset (Vec n))
    (k : Vec r → ℝ → ℤ) (t : ℝ) :
    decodes (branch B p A.mulVec (coord i) k t) A J := by
  intro x hx y hy e h
  refine d x (branchSupport hx).1 y (branchSupport hy).1 e ?_
  intro j hj
  rcases mem_insert.mp hj with rfl|m
  · exact branchFixed _ _ _ _ k t _ hx _ hy e
  exact h j m

theorem sameMean (hm : meanOutput A B p b) (e : push B q A.mulVec = push B p A.mulVec) :
    meanOutput A B q b := by
  intro j
  have eq (w : Vec n → ℝ) : ∑ x ∈ B, ((A *ᵥ x) j:ℝ)*w x =
      ∑ y ∈ B.image A.mulVec, push B w A.mulVec y * (y j:ℝ) := by
    rw [expect]; exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq,e,← eq]
  exact hm j

theorem Qbranch (hp : OnSet B p) (h : JointCuts B p A.mulVec (coord i) T u k)
    {v : ℝ → Vec n → ℝ}
    (hv : ∀ t ∈ T, Ruled A B b (branch B p A.mulVec (coord i) k t) (v t)) :
    Ruled A B b p (mix T u v) := by
  let w := branch B p A.mulVec (coord i) k
  have hn : ∀ t ∈ T, OnSet B (v t) := fun _ ht => (hv _ ht).law
  refine ⟨mixLaw h.cuts.law hn,fun x hx => ?_,fun j g hg => ?_,fun j d => ?_⟩
  · exact sum_eq_zero fun t ht => by rw [(hv _ ht).onFiber x hx,mul_zero]
  · have eq := mix_expect B T u w (fun x => g (x j))
    rw [show mix T u w = p from branchMix hp h] at eq
    rw [eq,mix_expect B T u v (fun x => g (x j))]
    exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ((hv _ ht).order _ g hg)
      (h.cuts.law.nn t)
  apply mixNear h.cuts.law hn
  intro t ht
  have eq : coordMean B (w t) j = coordMean B p j := meanFixed (branchPush hp h ht)
    (fun _ nz => (branchSupport nz).1) d
  rw [← eq]
  exact (hv t ht).retains _ (fixedInherit d (fun _ nz => (branchSupport nz).1))

theorem branchProjection (hp : OnSet B p) (h : JointCuts B p A.mulVec (coord i) T u k)
    {v : ℝ → Vec n → ℝ}
    (hv : ∀ t ∈ T, Ruled A B b (branch B p A.mulVec (coord i) k t) (v t)) :
    (∑ a ∈ support B p A.mulVec, push B p A.mulVec a * H T u (k a)) ≤
      H B (mix T u v) (coord i) := by
  refine scalarRound h.cuts.law (suppLaw hp _) h.order (fun _ ht => (hv _ ht).law) ?_
  intro t ht
  have eq : coordMean B (branch B p A.mulVec (coord i) k t) i =
      average (support B p A.mulVec) (push B p A.mulVec) k t := branchMean hp h ht
  rw [← eq]
  exact (hv t ht).retains i (branchFixed _ _ _ _ _ _)

theorem branchConditional (hp : OnSet B p) (h : JointCuts B p A.mulVec (coord i) T u k) :
    Hcond A B p = (∑ t ∈ T, u t * Hcond A B (branch B p A.mulVec (coord i) k t)) +
      ∑ a ∈ support B p A.mulVec, push B p A.mulVec a * H T u (k a) := by
  let w := branch B p A.mulVec (coord i) k
  have e (t) (ht : t ∈ T) : u t * Hcond A B (w t) =
      u t * Hfin B (w t) - u t * H B p A.mulVec := by
    change u t * (Hfin B (w t) - H B (w t) A.mulVec) = _
    rw [entSame (branchPush hp h ht),mul_sub]
  change Hfin B p - H B p A.mulVec = _
  rw [sum_congr rfl e,sum_sub_distrib,← sum_mul,h.cuts.law.norm,one_mul,branchEntropy hp h]
  unfold w; ring

end Mass.Info
