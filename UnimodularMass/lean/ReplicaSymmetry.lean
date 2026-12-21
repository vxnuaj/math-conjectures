import ReplicaPush

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n k r : ℕ} {l u : Vec n} {p : Fin n → Law} {A : Mat r n}
  {b : Vec r} {a : Param n}

def perm (e : Equiv.Perm (Fin k)) (x : Sheet n k) : Sheet n k :=
  fun i j => x i (e j)

theorem totalPerm (e : Equiv.Perm (Fin k)) (x : Sheet n k) : total (perm e x) = total x :=
  funext fun i => Equiv.sum_comp e (x i)

theorem permMem (e : Equiv.Perm (Fin k)) {x : Sheet n k} (hx : x ∈ pool A k l u b) :
    perm e x ∈ pool A k l u b := by
  obtain ⟨m,v⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem.mpr (fun i j => mem.mp m i (e j)),by rwa [totalPerm]⟩

theorem weightPerm (p : Fin n → Law) (a : Param n) (e : Equiv.Perm (Fin k)) (x : Sheet n k) :
    weight p a (perm e x) = weight p a x := by
  rw [weight,weight,totalPerm]
  congr 1
  exact prod_congr rfl fun i _ => Equiv.prod_comp e (fun j => (p i).p (x i j))

def av (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (a : Param n)
    (g : Sheet n k → ℝ) := ∑ x ∈ pool A k l u b, g x * weight p a x

theorem exchange (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (a : Param n)
    (e : Equiv.Perm (Fin k)) (g : Sheet n k → ℝ) :
    av A p l u b a (fun x => g (perm e x)) = av A p l u b a g := by
  apply sum_bij' (fun x _ => perm e x) (fun x _ => perm e.symm x)
    (fun x hx => permMem e hx) (fun x hx => permMem e.symm hx)
    (fun x _ => by funext i j; simp [perm]) (fun x _ => by funext i j; simp [perm])
  intro x _
  rw [weightPerm]

variable {h : SupportBox p l u}

def MinTilt {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (A : Mat r n) (b : Vec r) (k : ℕ) (a : Param n) :=
  ∀ d, Z h A b k a ≤ Z h A b k d

theorem existsTilt (h : SupportBox p l u) (tu : A.IsTotallyUnimodular)
    (hb : Central A p b) (k : ℕ) : ∃ a, MinTilt h A b k a :=
  (box h k).optimizer tu (center h k hb)

theorem pos (h : SupportBox p l u) (tu : A.IsTotallyUnimodular)
    (hb : Central A p b) (k : ℕ) (a : Param n) : 0 < Z h A b k a :=
  (box h k).partPos tu (center h k hb) a

theorem centered (m : MinTilt h A b k a) (i : Fin n) (j : Fin k) :
    av A p l u b a (fun x : Sheet n k => Trunc.x (p i) (x i j)) = 0 := by
  have v : av A p l u b a (fun x : Sheet n k => ∑ t, Trunc.x (p i) (x i t)) = 0 := by
    have eq (x : Sheet n k) : ∑ t, Trunc.x (p i) (x i t) =
        Trunc.x (conv h k i) (total x i) := by
      simp [Trunc.x,total,mean,sum_sub_distrib]
    simp only [av,eq]
    rw [push h A b k a (fun t => Trunc.x (conv h k i) (t i))]
    exact stationary (A := A) (p := conv h k) (l := k • l) (u := k • u) (b := k • b)
      (a := a) m i
  have eq (t : Fin k) :
      av A p l u b a (fun x : Sheet n k => Trunc.x (p i) (x i t)) =
      av A p l u b a (fun x : Sheet n k => Trunc.x (p i) (x i j)) := by
    simpa only [perm,Equiv.swap_apply_left] using
      exchange A p l u b a (Equiv.swap j t) (fun x => Trunc.x (p i) (x i j))
  simp only [av,sum_mul] at v
  rw [sum_comm] at v
  change ∑ t, av A p l u b a (fun x : Sheet n k => Trunc.x (p i) (x i t)) = 0 at v
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  exact (mul_eq_zero.mp v).resolve_left (by exact_mod_cast (Nat.ne_of_gt (Fin.pos j)))

theorem centeredSum (m : MinTilt h A b k a) (i : Fin n) (j : Fin k) :
    ∑ x ∈ pool A k l u b, (x i j:ℝ) * weight p a x = (p i).mean * Z h A b k a := by
  have v := centered m i j
  simp only [av,Trunc.x,sub_mul,sum_sub_distrib,← mul_sum,norm h] at v
  exact sub_eq_zero.mp v

end Mass.Replicas
