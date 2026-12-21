import Characters

noncomputable section
open Matrix Finset Real Filter
open scoped Matrix ComplexConjugate
namespace Mass
variable {r n N : ℕ}

theorem rowTU (A : Mat 1 n) (e : ∀ j, A 0 j ∈ Set.range SignType.cast) :
    A.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k f g
  match k with
  | 0 => exact ⟨.pos,by rw [det_isEmpty]; rfl⟩
  | 1 => rw [det_fin_one,submatrix_apply,Subsingleton.elim (f 0) 0]; exact e _
  | k+2 =>
    refine ⟨.zero,?_⟩
    rw [det_zero_of_row_eq (show (0 : Fin (k+2)) ≠ 1 by simp) (by
      ext j; simp [Subsingleton.elim (f 0) (f 1)])]
    rfl

def signs (k : ℕ) : Mat 1 (k+k) :=
  Matrix.of fun _ i => Sum.elim (fun _ => (1:ℤ)) (fun _ => -1) (finSumFinEquiv.symm i)

theorem signsTU (k : ℕ) : (signs k).IsTotallyUnimodular := by
  apply rowTU
  intro i
  simp only [signs,of_apply]
  cases finSumFinEquiv.symm i with
  | inl => exact ⟨.pos,rfl⟩
  | inr => exact ⟨.neg,rfl⟩

theorem phiConj (p : Law) (l u : ℤ) (t : R N) :
    phi p l u (-t) = conj (phi p l u t) := by
  simp [phi,chi,AddChar.map_neg_eq_conj]

theorem phiNorm {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (i : Fin n) (t : R N) : ‖phi (p i) (l i) (u i) t‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← h.coord i]
  apply sum_le_sum
  intro k _
  simp [chi,ZMod.stdAddChar_apply,abs_of_nonneg ((p i).nonneg k)]

theorem signsProd (k : ℕ) (p : Law) (l u : ℤ) (t : Grid N 1) :
    ∏ i, phi p l u (freq (signs k) t i) = (↑((‖phi p l u (t 0)‖^2)^k) : ℂ) := by
  rw [← Equiv.prod_comp (finSumFinEquiv (m := k) (n := k)), Fintype.prod_sum_type]
  simp only [freq,signs,of_apply,Fin.sum_univ_one,Equiv.symm_apply_apply, Sum.elim_inl,
    Sum.elim_inr,Int.cast_one,Int.cast_neg,mul_one,mul_neg,phiConj,prod_const,
    card_univ,Fintype.card_fin,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

theorem signsVar (k : ℕ) (p : Law) :
    ∑ i, (liftA (signs k) 0 i)^2 * p.variance = 2*k*p.variance := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := k) (n := k)), Fintype.sum_sum_type]
  simp only [liftA,signs,map_apply,of_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  simp
  ring

def moment (N : ℕ) (p : Law) (l u : ℤ) (k : ℕ) :=
  (∑ t : R N, (‖phi p l u t‖^2)^k) / ((N+1:ℕ) : ℝ)

theorem momentEstimate {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (i : Fin n) (k : ℕ) : ∀ᶠ N in atTop,
    (moment N (p i) (l i) (u i) k)^2 * (2*k*(p i).variance) ≤ 1 := by
  have H : SupportBox (fun _ : Fin (k+k) => p i) (fun _ => l i) (fun _ => u i) :=
    ⟨fun _ => h.site i,fun _ => h.outside i⟩
  let q := H.projected (signsTU k)
  have v : q.variance = 2*k*(p i).variance :=
    (H.projectedVar (signsTU k)).trans (signsVar k (p i))
  filter_upwards [inversion H (signs k)] with N hN
  have E : moment N (p i) (l i) (u i) k = q.p 0 := by
    rw [moment, div_eq_iff (by positivity),mul_comm]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
    rw [pow_one] at hN
    refine Eq.trans ?_ hN
    symm
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (R N))
    intro t
    rw [transformProd H]
    exact signsProd k (p i) (l i) (u i) t
  rw [E,← v]
  exact (atomVariance q 0).trans (sub_le_self _ (q.nonneg 0))

def times (a : ℝ) : ℕ := ⌊1/a⌋₊

theorem timesLow {a : ℝ} (ha : 0 ≤ a) : (times a:ℝ) * a ≤ 1 := by
  rcases ha.eq_or_lt with e | e
  · simp [← e]
  exact (le_div_iff₀ e).mp (Nat.floor_le (by positivity))

theorem timesHigh {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) : 1 ≤ 2 * (times a:ℝ) * a := by
  have h : 1 ≤ (times a:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff (1/a)).mpr ((le_div_iff₀ ha).mpr (by linarith))
  have z : 1/a < (times a:ℝ)+1 := Nat.lt_floor_add_one _
  exact (div_le_iff₀ ha).mp (by linarith)

theorem basisAverage {A : Mat r n} {v : Fin n → ℝ} (tu : A.IsTotallyUnimodular)
    (hv : ∀ i, 0 ≤ v i) (hd : 0 < (gram A v).det)
    (f : Fin n → ℝ) (hn : ∀ i, 0 ≤ f i) (hl : ∀ i, f i ≤ 1) :
    ∏ i, f i ≤ ∑ s ∈ bases A, basisProb A v s *
      ∏ i ∈ s, (f i) ^ times (inclusion A v i) := by
  let g := fun i => f i ^ times (inclusion A v i)
  have gn (i) : 0 ≤ g i := pow_nonneg (hn i) _
  refine le_trans ?_ (geom_mean_le_arith_mean_weighted (bases A) (basisProb A v)
    (fun s => ∏ i ∈ s, g i) (fun s _ => probNonneg hv hd s) (basisTotal tu hd)
    (fun s _ => prod_nonneg fun i _ => gn i))
  calc
    _ ≤ ∏ i, (g i) ^ inclusion A v i := by
      apply prod_le_prod (fun i _ => hn i)
      intro i _
      rw [show g i = _ from rfl,← rpow_natCast_mul (hn i)]
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge_of_imp
        (hn i) (hl i) (timesLow (inclBounds tu hv hd i).1) (by simp)
    _ = _ := by
      have e (i) : g i ^ inclusion A v i =
          ∏ s ∈ bases A, if i ∈ s then g i ^ basisProb A v s else 1 := by
        unfold inclusion
        rw [rpow_sum_of_nonneg (gn i) (fun s _ => by split <;> simp [probNonneg hv hd])]
        apply prod_congr rfl
        intro s _
        split <;> simp
      simp_rw [e]
      rw [Finset.prod_comm]
      apply prod_congr rfl
      intro s _
      rw [← prod_filter,show (univ.filter fun i => i ∈ s) = s by ext; simp]
      exact finsetProd_rpow _ _ (fun i _ => gn i) _

theorem momentProduct {A : Mat r n} {v M : Fin n → ℝ}
    (tu : A.IsTotallyUnimodular) (hv : ∀ i, 0 ≤ v i) (hd : 0 < (gram A v).det)
    (h : ∀ i, M i ^ 2 * (2*(times (inclusion A v i):ℝ)*v i) ≤ 1)
    (s : Finset (Fin n)) (hs : s ∈ bases A) :
    (∏ i ∈ s, v i) * (∏ i ∈ s, M i)^2 ≤ ∏ i ∈ s, inclusion A v i := by
  by_cases z : ∏ i ∈ s, v i = 0
  · rw [z,zero_mul]
    exact prod_nonneg fun i _ => (inclBounds tu hv hd i).1
  have pos : 0 < basisProb A v s :=
    div_pos (lt_of_le_of_ne (prod_nonneg fun i _ => hv i) (Ne.symm z)) hd
  rw [← Finset.prod_pow,← prod_mul_distrib]
  apply prod_le_prod (fun i _ => mul_nonneg (hv i) (sq_nonneg _))
  intro i hi
  have g : 0 < inclusion A v i := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun b => if i ∈ b then basisProb A v b else 0)
      (fun b _ => by split <;> simp [probNonneg hv hd]) hs)
    simpa [hi]
  let a := inclusion A v i
  have low := timesHigh g (inclBounds tu hv hd i).2
  calc
    _ ≤ v i * M i ^ 2 * (2*(times a:ℝ)*a) :=
      le_mul_of_one_le_right (mul_nonneg (hv i) (sq_nonneg _)) low
    _ = M i ^ 2 * (2*(times a:ℝ)*v i) * a := by ring
    _ ≤ a := mul_le_of_le_one_left g.le (h i)

theorem collisionStep {A : Mat r n} {p : Fin n → Law} {l u : Vec n}
    (tu : A.IsTotallyUnimodular) (h : SupportBox p l u)
    (hd : 0 < (gram A (fun i => (p i).variance)).det) :
    UpperStep r (gram A (fun i => (p i).variance)).det (collision A p l u) := by
  let v := fun i => (p i).variance
  let k := fun i => times (inclusion A v i)
  have hv (i) : 0 ≤ v i := (p i).vnn
  obtain ⟨N,hN,H⟩ := ((parseval h A).and (eventually_all.mpr
    (fun i => momentEstimate h i (k i)))).exists
  let M := fun i => moment N (p i) (l i) (u i) (k i)
  refine lowStep tu hv hd _ (sum_nonneg fun _ _ => sq_nonneg _) (fun s => ∏ i ∈ s, M i)
    (momentProduct (M := M) tu hv hd H) ?_
  let g (i : Fin n) (a : R N) := (‖phi (p i) (l i) (u i) a‖^2) ^ k i
  apply le_of_mul_le_mul_left _ (show 0 < ((N+1:ℕ):ℝ)^r by positivity)
  rw [← hN,mul_sum]
  refine (sum_le_sum (fun t _ => basisAverage tu hv hd
    (fun i => ‖phi (p i) (l i) (u i) (freq A t i)‖^2) (fun i => sq_nonneg _)
    (fun i => pow_le_one₀ (norm_nonneg _) (phiNorm h i _) ))).trans ?_
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro s hs
  rw [← mul_sum,gridBasis tu hs g,mul_left_comm]
  congr 1
  simp only [M,moment,prod_div_distrib,prod_const,(mem_powersetCard.mp (mem_filter.mp hs).1).2]
  rw [mul_div_cancel₀ _ (by positivity)]


theorem upperFinite {A : Mat r n} (tu : A.IsTotallyUnimodular) {p : Fin n → Law}
    (hp : Bounded p) (y : Vec r) :
    mass A p y ≤ (4 * √(exp 1))^r / √(S A p).det := by
  obtain ⟨l,u,H⟩ := supportBox (paddedBounded hp r)
  have D := detPositive A p
  have b := (collisionStep (extendTU tu) H (D.trans_le (padDet tu p))).bound
  let Q := collision (extend A) (padded p r) l u
  have e : (Q * √(S A p).det)^2 ≤ ((√(exp 1))^r)^2 := by
    rw [mul_pow,sq_sqrt D.le,mul_comm,pow_right_comm,sq_sqrt (exp_pos _).le,
      ← exp_nat_mul,mul_one]
    exact (mul_le_mul_of_nonneg_right (padDet tu p) (sq_nonneg Q)).trans b
  refine (byCollision tu hp H y).trans ((le_div_iff₀ (sqrt_pos.mpr D)).mpr ?_)
  rw [mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq e (by positivity)) (by positivity)

theorem upper {A : Mat r n} (tu : A.IsTotallyUnimodular) (p : Fin n → Law) (y : Vec r) :
    mass A p y ≤ (4 * √(exp 1))^r / √(S A p).det := by
  choose f finite _ atoms vars using fun i => approximation (p i)
  let q (k : ℕ) (i : Fin n) := f i k
  have m := massLimit A p q atoms y
  have d := (detLimit A p q vars).sqrt
  have pos := (sqrt_pos.mpr (detPositive A p)).ne'
  apply le_of_tendsto_of_tendsto m (tendsto_const_nhds.div d pos)
  filter_upwards with k
  exact upperFinite tu (p := q k) (fun i => finite i k) y

theorem originalUpper (r n : ℕ) (A : Mat r n) (tu : A.IsTotallyUnimodular)
    (p : Fin n → Law) (y : Vec r) : mass A p y ≤ 8^r / √(S A p).det := by
  refine (upper tu p y).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ?_ r) (sqrt_nonneg _))
  have h : √(exp 1) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [exp_one_lt_d9]⟩
  linarith

end Mass
