import ReplicaHalves

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n m r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r} {a : Param n}

theorem evenZ (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (m : ℕ) (a : Param n) :
    Z h A b (m+m) a =
      ∑ v ∈ halves A (m • l) (m • u) (m • b), W (conv h m) a v := by
  simpa only [av,one_mul,norm h] using bothPush h A b m a (fun _ => 1)

variable {h : SupportBox p l u}

theorem doublePart (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (m : ℕ) (a : Param n) :
    Z h A b (m+m) a = part A (box h m).doubled (m • l + m • l) (m • u + m • u)
      (m • b + m • b) a :=
  (evenZ h A b m a).trans ((box h m).pairNorm A (m • b) a)

theorem doubleMin (o : MinTilt h A b (m+m) a) (d : Param n) :
    part A (box h m).doubled (m • l + m • l) (m • u + m • u) (m • b + m • b) a ≤
      part A (box h m).doubled (m • l + m • l) (m • u + m • u) (m • b + m • b) d := by
  rw [← doublePart,← doublePart]
  exact o d

theorem momentBound (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (hm : 0 < m) (o : MinTilt h A b (m+m) a) (i : Fin n) :
    ∑ v ∈ halves A (m • l) (m • u) (m • b), delta v i ^ 2 * W (conv h m) a v ≤
    factor m * (p i).variance * ∑ v ∈ halves A (m • l) (m • u) (m • b), W (conv h m) a v := by
  rw [← bothPush h A b m a (fun v => delta v i ^ 2),← evenZ]
  exact deltaBound tu hb hm o i

theorem pairedLaw (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (m : ℕ) (a : Param n)
    (g : Pair n → ℝ) :
    ∑ x ∈ pool A (m+m) l u b, g (both x) * law h A b (m+m) a x =
    ∑ v ∈ halves A (m • l) (m • u) (m • b), g v * (W (conv h m) a v / Z h A b (m+m) a) := by
  rw [sum_congr rfl (g := fun x => g (both x) * (weight p a x / Z h A b (m+m) a))
    (fun x hx => by rw [onFiber h a hx])]
  simp only [← mul_div_assoc,← sum_div]
  exact congrArg (· / Z h A b (m+m) a) (bothPush h A b m a g)

end Mass.Replicas
