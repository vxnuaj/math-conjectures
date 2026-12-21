import Triples

noncomputable section
open Matrix
namespace Mass.Triples

variable {k : ℕ}
abbrev Sol (k : ℕ) (b : Row k → ℤ) :=
  {v : Col k ⊕ Row k → ℤ // 0 ≤ v ∧ M k *ᵥ v = b}
abbrev Core (k : ℕ) (d r : ℤ) :=
  {x : Col k → ℤ // ∀ i, admissible d r (vec x none) (vec x (some i))}
def countAt (k : ℕ) (d r : ℤ) := Nat.card (Sol k (rhs k d r))

def strip (hk : 0 < k) (d r : ℤ) : Sol k (rhs k d r) ≃ Core k d r where
  toFun v := ⟨v.1 ∘ Sum.inl, (feas hk _).mp (by
    refine ⟨fun i => v.2.1 _, ?_⟩
    have e : M k *ᵥ v.val = rhs k d r := v.2.2
    unfold M at e
    rw [fromCols_mulVec,one_mulVec] at e
    exact (le_add_of_nonneg_right (show 0 ≤ v.val ∘ Sum.inr from fun i => v.2.1 _)).trans e.le )⟩
  invFun x := ⟨Sum.elim x.1 (rhs k d r - B k *ᵥ x.1), by
    obtain ⟨a,b⟩ := (feas hk _).mpr x.2
    constructor
    · rintro (i|i)
      · exact a i
      · exact sub_nonneg.mpr (b i)
    · rw [M,fromCols_mulVec,one_mulVec]
      exact add_sub_cancel _ _⟩
  left_inv v := by
    have e : M k *ᵥ v.val = rhs k d r := v.2.2
    unfold M at e
    rw [fromCols_mulVec,one_mulVec] at e
    apply Subtype.ext
    funext i
    cases i with
    | inl => rfl
    | inr i => exact congrFun (sub_eq_of_eq_add' e.symm) i
  right_inv _ := by apply Subtype.ext; rfl

def encode {m t : ℕ} (z : Fin m → V) (x : Fin m → Fin t → V)
    (a : Fin m × (Fin k → Fin t)) : Col k → ℤ
  | (none,j) => z a.1 j
  | (some i,j) => x a.1 (a.2 i) j

theorem table {m t : ℕ} (hk : 0 < k) (d r : ℤ) (z : Fin m → V)
    (x : Fin m → Fin t → V)
    (hz : Function.Injective z) (hx : ∀ j, Function.Injective (x j))
    (ok : ∀ i j, admissible d r (z i) (x i j))
    (all : ∀ u v, admissible d r u v → ∃ i j, u = z i ∧ v = x i j) :
    countAt k d r = m * t^k := by
  let f (a : Fin m × (Fin k → Fin t)) : Core k d r :=
    ⟨encode z x a, fun i => ok _ (a.2 i)⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a,g⟩ ⟨b,h⟩ E
      have e := congrArg Subtype.val E
      have ab : a = b := hz (funext fun j => congrFun e (none,j))
      subst b
      have gh : g = h := funext fun i => hx a (funext fun j => congrFun e (some i,j))
      rw [gh]
    · intro y
      choose a j he ge using fun i => all _ _ (y.2 i)
      let o : Fin k := ⟨0,hk⟩
      refine ⟨(a o,j),Subtype.ext ?_⟩
      funext w
      obtain ⟨_|i,l⟩ := w
      · exact congrFun (he o).symm l
      · change x (a o) (j i) l = _
        rw [hz ((he o).symm.trans (he i))]
        exact congrFun (ge i).symm l
  rw [countAt,Nat.card_congr (strip hk d r),← Nat.card_congr (Equiv.ofBijective _ bij),
    Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_fin]

private def choices : Fin 3 → V := ![![0,0],![0,1],![1,0]]

theorem leftCount (hk : 0 < k) : countAt k 0 1 = 3^k := by
  rw [← one_mul (3^k)]
  apply table hk 0 1 (fun _ => ![0,0]) (fun _ => choices)
  · exact Function.injective_of_subsingleton _
  · intro j a b; fin_cases a <;> fin_cases b <;> decide
  · intro i j; fin_cases i; fin_cases j <;> unfold admissible <;> decide
  · intro u v h
    simp only [Fin.exists_fin_succ,funext_iff,Fin.forall_fin_succ,choices,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.exists_fin_zero,Fin.forall_fin_zero,
      admissible] at *
    simp [show (Fin.succ (0 : Fin 1)) = 1 by rfl]
    omega

theorem middleCount (hk : 0 < k) : countAt k 0 2 = 3^k := by
  rw [← one_mul (3^k)]
  apply table hk 0 2 (fun _ => ![0,0]) (fun _ => ![![0,1],![1,0],![1,1]])
  · exact Function.injective_of_subsingleton _
  · intro j a b; fin_cases a <;> fin_cases b <;> decide
  · intro i j; fin_cases i; fin_cases j <;> unfold admissible <;> decide
  · intro u v h
    simp only [Fin.exists_fin_succ,funext_iff,Fin.forall_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.exists_fin_zero,Fin.forall_fin_zero,
      admissible] at *
    simp [show (Fin.succ (0 : Fin 1)) = 1 by rfl]
    omega


theorem rightCount (hk : 0 < k) : countAt k 3 3 = 1 := by
  have e : countAt k 3 3 = 1*1^k := by
    apply table hk 3 3 (fun _ => ![1,1]) (fun _ _ => ![1,1])
    · exact Function.injective_of_subsingleton _
    · intro; exact Function.injective_of_subsingleton _
    · intro i j; unfold admissible; decide
    · intro u v h
      refine ⟨0,0,?_,?_⟩ <;> funext i <;> fin_cases i <;>
        simp [admissible] at * <;> omega
  simpa using e

private def leaves : Fin 3 → Fin 2 → V :=
  ![![![0,1],![1,0]],![![0,1],![1,1]],![![1,0],![1,1]]]

theorem centerCount (hk : 0 < k) : countAt k 1 2 = 3*2^k := by
  apply table hk 1 2 choices leaves
  · intro a b; fin_cases a <;> fin_cases b <;> decide
  · intro a i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> unfold admissible <;> decide
  · intro u v h
    simp only [Fin.exists_fin_succ,funext_iff,Fin.forall_fin_succ,choices,leaves,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.exists_fin_zero,Fin.forall_fin_zero,
      admissible] at *
    simp [show (Fin.succ (0 : Fin 1)) = 1 by rfl]
    omega

theorem tripleMean (k : ℕ) :
    rhs k 0 1 + rhs k 0 2 + rhs k 3 3 = (3:ℤ) • rhs k 1 2 := by
  funext i
  rcases i with _|⟨i,j⟩
  · rfl
  · fin_cases j <;> rfl

theorem gap (hk : 0 < k) :
    countAt k 0 1 * countAt k 0 2 * countAt k 3 3 = 9^k ∧
    countAt k 1 2 ^ 3 = 27 * 8^k := by
  rw [leftCount hk,middleCount hk,rightCount hk,centerCount hk,mul_one,← mul_pow,
    mul_pow 3 (2^k),pow_right_comm]
  exact ⟨rfl,rfl⟩

/-- A three-point violation in nonnegative standard form. Nonzero Nat.card
guarantees finiteness as well as nonemptiness, even for these unbounded domains. -/
theorem counterexample :
    ∃ (A : Matrix (Row 28) (Col 28 ⊕ Row 28) ℤ)
      (a b c m : Row 28 → ℤ), A.IsTotallyUnimodular ∧
      a+b+c = (3:ℤ) • m ∧
      let N := fun y => Nat.card {x // 0 ≤ x ∧ A *ᵥ x = y}
      0 < N m ∧ N m ^ 3 < N a * N b * N c := by
  refine ⟨M 28,_,_,_,_,matrixTU 28,tripleMean 28,?_⟩
  change 0 < countAt 28 1 2 ∧ countAt 28 1 2 ^ 3 <
    countAt 28 0 1 * countAt 28 0 2 * countAt 28 3 3
  have g := gap (k := 28) (by decide)
  rw [g.1,g.2,centerCount (by decide)]
  decide

end Mass.Triples
