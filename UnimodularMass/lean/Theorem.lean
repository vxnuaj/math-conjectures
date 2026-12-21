import AllLaws

noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass
variable {n r : ℕ}

theorem entropyFloor {A : Mat r n} {p : Fin n → Law} {b : Vec r} {q : Vec n → ℝ}
    (h : Witness A p b q) (hp : 0 < mass A p b) {d : ℝ}
    (sum : HasSum (fun x => relative (q x) (joint p x)) d) : -log (mass A p b) ≤ d := by
  let P := mass A p b
  let f (x : Vec n) := if A *ᵥ x = b then joint p x else 0
  have fnn (x) : 0 ≤ f x := by unfold f; split <;> simp [nn]
  have fs : Summable f := (normalized p).summable.of_nonneg_of_le fnn
    (fun x => by unfold f; split <;> simp [nn])
  have e : HasSum f P := fs.hasSum
  have v := h.prob.sub (e.div_const P)
  have u := sum.add (h.prob.mul_left (log P))
  have a : 1 - P / P ≤ d + log P * 1 := by
    apply hasSum_le _ v u
    intro x
    by_cases z : q x = 0
    · simpa only [z,relative,zero_mul,mul_zero,add_zero,zero_sub,neg_nonpos] using
        (div_nonneg (fnn x) hp.le)
    have m : A *ᵥ x = b := Classical.byContradiction fun a => z (h.onFiber x a)
    have p0 := (nn p x).lt_of_ne fun e => z (h.ac x e.symm)
    have cond := div_pos p0 hp
    have H := divergenceNN (h.nonneg x) cond.le (fun e => (cond.ne' e).elim)
    rw [divergenceTerm,relative,log_div z cond.ne',log_div p0.ne' hp.ne'] at H
    simp only [f,m,if_true,relative,log_div z p0.ne',P]
    linarith
  rw [div_self hp.ne'] at a
  unfold P at a
  linarith

theorem Witness.rawMean {A : Mat r n} {p : Fin n → Law} {b : Vec r} {q : Vec n → ℝ}
    (h : Witness A p b q) (i : Fin n) :
    HasSum (fun x => (x i:ℝ) * q x) (p i).mean := by
  have s := (h.mean i).add (h.prob.mul_left (p i).mean)
  rw [zero_add,mul_one] at s
  exact s.congr_fun fun x => by simp [Trunc.x]; ring

theorem supremumUpper {A : Mat r n} (tu : A.IsTotallyUnimodular) (p : Fin n → Law) :
    (⨆ y, mass A p y) ≤ (4*√(exp 1))^r / √(S A p).det :=
  ciSup_le (upper tu p)

/-- The original display, including the supremum, and the stronger fiber law. -/
theorem localMass {A : Mat r n} (tu : A.IsTotallyUnimodular) (p : Fin n → Law)
    (b : Vec r) (hb : Central A p b) :
    1 / (√(4 * π * exp 1))^r / √(S A p).det ≤ mass A p b ∧
    mass A p b ≤ (⨆ y, mass A p y) ∧
    (⨆ y, mass A p y) ≤ 8^r / √(S A p).det ∧
    ∃ q : Vec n → ℝ, Witness A p b q ∧
      ∃ d : ℝ, HasSum (fun x => q x * log (q x / joint p x)) d ∧
        -log (mass A p b) ≤ d ∧ d ≤ (log (S A p).det + r * log (4*π*exp 1))/2 := by
  obtain ⟨up,lo⟩ := original r n A tu p
  obtain ⟨q,h⟩ := fiberWitness tu hb
  obtain ⟨d,hd,s⟩ := h.entropy
  exact ⟨lo b hb,le_ciSup (show BddAbove (Set.range (mass A p)) from
    ⟨_,by rintro _ ⟨y,rfl⟩; exact up y⟩) b,ciSup_le up,q,h,d,s,
    entropyFloor h (massPositive tu hb) s,hd⟩

end Mass
