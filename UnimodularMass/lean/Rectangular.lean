import TreeCounts

/- Independent statement check for the weighted part of Theorem 8.1.
   The entry point below uses ordinary rectangular arrays and genuine
   convergence of the product over finite subsets of the demand space. -/

noncomputable section
set_option autoImplicit false
open Filter Finset Real
open scoped Topology
namespace RefereeCheck

/-- A finite positive log moment suffices for convergence of the products.
    In particular the limit is zero for a divergent negative log part. -/
theorem geometric {α : Type} (f : α → ℝ)
    (pos : Summable (fun a => max (f a) 0)) :
    ∃ g : ℝ, HasProd (fun a => Real.exp (f a)) g ∧
      (∀ z, HasSum f z → g = Real.exp z) ∧ (¬ Summable f → g = 0) := by
  classical
  have hp (g : ℝ) (hg : Tendsto (fun s : Finset α => Real.exp (∑ a ∈ s, f a))
      atTop (𝓝 g)) : HasProd (fun a => Real.exp (f a)) g := by
    change Tendsto (fun s : Finset α => ∏ a ∈ s, Real.exp (f a)) atTop (𝓝 g)
    simpa only [Real.exp_sum] using hg
  by_cases h : Summable f
  · exact ⟨_,hp _ (Real.continuous_exp.continuousAt.tendsto.comp h.hasSum),
      fun _ hs => congrArg Real.exp (h.hasSum.unique hs),fun nh => (nh h).elim⟩
  let u := fun a => max (f a) 0
  let v := fun a => u a - f a
  have vn (a) : 0 ≤ v a := sub_nonneg.mpr (le_max_left _ _)
  have diverges : ¬ Summable v := by
    intro hv
    apply h
    have e : f = fun a => u a - v a := by
      funext a
      exact (sub_sub_cancel _ _).symm
    rw [e]
    exact pos.sub hv
  have bot : Tendsto (fun s : Finset α => ∑ a ∈ s, f a) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    obtain ⟨t, ht⟩ : ∃ t : Finset α, (∑' a, u a) - b < ∑ a ∈ t, v a := by
      by_contra! hn
      exact diverges (summable_of_sum_le vn hn)
    refine eventually_atTop.2 ⟨t, fun s ts => ?_⟩
    have a := sum_le_sum_of_subset_of_nonneg ts (fun i _ _ => vn i)
    have c : ∑ i ∈ s, u i ≤ ∑' i, u i :=
      pos.sum_le_tsum s (fun _ _ => le_max_right _ _)
    have e : ∑ i ∈ s, v i = ∑ i ∈ s, u i - ∑ i ∈ s, f i := sum_sub_distrib u f
    linarith
  exact ⟨0,hp 0 (Real.tendsto_exp_atBot.comp bot),fun _ hs => (h hs.summable).elim,fun _ => rfl⟩

abbrev Table (h m : ℕ) := Fin h → Fin m → ℤ
abbrev Margins (h m : ℕ) := (Fin h → ℤ) × (Fin m → ℤ)

variable {h m : ℕ}

def margins (x : Table h m) : Margins h m := (fun i => ∑ j, x i j, fun j => ∑ i, x i j)

def contribution (w : Fin h → Fin m → ℤ → ℝ) (y : Margins h m) (x : Table h m) : ℝ :=
  if margins x = y then ∏ i, ∏ j, w i j (x i j) else 0

def atom (m : ℕ) : ℝ :=
  if m = 0 then 1 else
    let j := m / 2
    let p := (j : ℝ) / m
    (m.choose j : ℝ) * p^j * (1 - p)^(m-j)

private def arrays (h m : ℕ) : (Fin (h*m) → ℤ) ≃ Table h m where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by funext k; simp only [Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv x := by funext i j; simp

private def demands (h m : ℕ) : (Fin (h+m) → ℤ) ≃ Margins h m where
  toFun y := (fun i => y (Fin.castAdd m i), fun j => y (Fin.natAdd h j))
  invFun y := Fin.addCases y.1 y.2
  left_inv y := by funext k; cases k using Fin.addCases <;> simp
  right_inv y := by ext <;> simp

private theorem readMargins (x : Fin (h*m) → ℤ) :
    margins (arrays h m x) = demands h m (Matrix.mulVec (Mass.marginMatrix h m) x) := by
  apply Prod.ext
  · exact funext (fun i => (Mass.Tables.rowSum x i).symm)
  · exact funext (fun j => (Mass.Tables.colSum x j).symm)

private def weight (w : Fin h → Fin m → ℤ → ℝ) (k : Fin (h*m)) :=
  w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private theorem compareTerms (w : Fin h → Fin m → ℤ → ℝ)
    (nonneg : ∀ i j t, 0 ≤ w i j t) (y : Fin (h+m) → ℤ) :
    contribution w (demands h m y) ∘ (arrays h m) =
      Mass.Counting.term (Mass.marginMatrix h m) (fun k => {t | 0 < weight w k t})
        (weight w) y := by
  classical
  funext x
  have flatten : Mass.wt (weight w) x = ∏ i, ∏ j, w i j (arrays h m x i j) := by
    unfold Mass.wt
    rw [← finProdFinEquiv.prod_comp (fun k => weight w k (x k)), Fintype.prod_prod_type]
    simp [weight, arrays]
  simp only [Function.comp_apply, contribution, readMargins, Equiv.apply_eq_iff_eq,
    Mass.Counting.term, Mass.Counting.points, Set.mem_setOf_eq]
  by_cases hy : Matrix.mulVec (Mass.marginMatrix h m) x = y
  · rw [if_pos hy, ← flatten]
    split
    · rfl
    · rename_i e
      have bad : ¬ ∀ k, 0 < weight w k (x k) := fun ok => e ⟨ok,hy⟩
      obtain ⟨k,hk⟩ := not_forall.mp bad
      exact prod_eq_zero (mem_univ k) (le_antisymm (le_of_not_gt hk) (nonneg _ _ _))
  · rw [if_neg hy,if_neg (fun e => hy e.2)]

private theorem atom_eq (m : ℕ) : atom m = Mass.Bits.peak m := by
  by_cases hm : m = 0
  · subst m
    norm_num [atom, Mass.Bits.peak, Mass.Bits.mass]
  let k := m / 2
  have hk : k ≤ m := Nat.div_le_self m 2
  have he := Nat.add_sub_of_le hk
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have e : 1 - (k:ℝ) / m = ((m-k:ℕ):ℝ) / m := by
    rw [Nat.cast_sub hk,sub_div,div_self hm']
  unfold atom Mass.Bits.peak Mass.Bits.mass
  rw [if_neg hm]
  dsimp only
  rw [← Nat.cast_add,he,e,div_pow,div_pow,mul_assoc,div_mul_div_comm,
    ← pow_add,he,← mul_div_assoc,← mul_assoc]

/-- Theorem 8.1 in matrix coordinates. Positive supports are intervals but
may be unbounded, and individual cells may have arbitrary distributions of
weights satisfying the stated log-concavity condition. The p=0 factors are
one. Convergence and the bound do not presume that log Z is integrable. -/
theorem rectangular (w : Fin h → Fin m → ℤ → ℝ)
    (nonneg : ∀ i j t, 0 ≤ w i j t)
    (interval : ∀ i j a b c, a ≤ b → b ≤ c → 0 < w i j a → 0 < w i j c → 0 < w i j b)
    (lc : ∀ i j t, w i j (t-1) * w i j (t+1) ≤ w i j t ^ 2)
    (p : Margins h m → ℝ) (nn : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Margins h m)
    (rows : ∀ i, HasSum (fun y => (y.1 i:ℝ) * p y) (b.1 i:ℝ))
    (cols : ∀ j, HasSum (fun y => (y.2 j:ℝ) * p y) (b.2 j:ℝ))
    (finite : ∀ y, 0 < p y → ∃ v : ℝ, 0 < v ∧ HasSum (contribution w y) v) :
    ∃ (Z : Margins h m → ℝ) (g : ℝ),
      (∀ y, HasSum (contribution w y) (Z y)) ∧
      (∀ y, 0 < p y → 0 < Z y) ∧ 0 < Z b ∧
      Summable (fun y => max (Real.log (Z y) * p y) 0) ∧
      HasProd (fun y => Z y ^ (p y)) g ∧
      (∀ v, HasSum (fun y => Real.log (Z y) * p y) v → g = Real.exp v) ∧
      (¬ Summable (fun y => Real.log (Z y) * p y) → g = 0) ∧
      g ≤ (1 / atom m)^(h-2) * Z b ∧
      (0 < m → (1 / atom m)^(h-2) ≤ (√(2*(m:ℝ)))^(h-2)) := by
  classical
  let E := demands h m
  let W := weight w
  let I := fun k => {t | 0 < W k t}
  have box : ∀ k, (I k).OrdConnected := by
    intro k
    refine Set.ordConnected_def.2 ?_
    intro a ha c hc z hz
    exact interval _ _ a z c hz.1 hz.2 ha hc
  have site (k) (l u : ℤ) (sub : Set.Icc l u ⊆ I k) : Mass.Site (W k) l u :=
    ⟨fun t x y => sub ⟨x,y⟩, fun t _ _ => lc _ _ t⟩
  have mean (i : Fin (h+m)) :
      HasSum (fun y => (y i : ℝ) * (p ∘ E) y) ((E.symm b i):ℝ) := by
    cases i using Fin.addCases with
    | left i =>
      have a := E.hasSum_iff.mpr (rows i)
      simpa only [E,demands,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
        Function.comp_def,Fin.addCases_left] using a
    | right j =>
      have a := E.hasSum_iff.mpr (cols j)
      simpa only [E,demands,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
        Function.comp_def,Fin.addCases_right] using a
  have data (y) (hy : 0 < (p ∘ E) y) :
      (Mass.Counting.points (Mass.marginMatrix h m) I y).Nonempty ∧
        Summable (Mass.Counting.term (Mass.marginMatrix h m) I W y) := by
    obtain ⟨v,hv,hs⟩ := finite (E y) hy
    have hs' := (arrays h m).hasSum_iff.mpr hs
    rw [compareTerms w nonneg] at hs'
    refine ⟨?_,hs'.summable⟩
    by_contra empty
    have e : Mass.Counting.term (Mass.marginMatrix h m) I W y = 0 := by
      funext x
      exact if_neg (fun a => empty ⟨x,a⟩)
    change HasSum (Mass.Counting.term (Mass.marginMatrix h m) I W y) v at hs'
    rw [e] at hs'
    exact hv.ne' (hs'.unique hasSum_zero)
  obtain ⟨V,hV,hb,sp,bound⟩ := Mass.Tables.treeSeries box site (p ∘ E)
    (fun y => nn (E y)) (E.hasSum_iff.mpr norm) (E.symm b) mean data
  let Z := V ∘ E.symm
  have all (y) : HasSum (contribution w y) (Z y) := by
    apply (arrays h m).hasSum_iff.mp
    have eq : contribution w y ∘ (arrays h m) =
        Mass.Counting.term (Mass.marginMatrix h m) I W (E.symm y) := by
      have a := compareTerms w nonneg (E.symm y)
      change contribution w (E (E.symm y)) ∘ (arrays h m) = _ at a
      rw [E.apply_symm_apply] at a
      exact a
    rw [eq]
    exact hV _
  have positive (y) (hy : 0 < p y) : 0 < Z y := by
    obtain ⟨v,a,c⟩ := finite y hy
    exact a.trans_eq (c.unique (all y))
  let f := fun y => Real.log (Z y) * p y
  have plus : Summable (fun y => max (f y) 0) := by
    apply E.summable_iff.mp
    simpa only [f,Z,Function.comp_def,E.symm_apply_apply] using sp
  obtain ⟨g,hg,relation,divergent⟩ := geometric f plus
  have factor : (1 / atom m)^(h-2) = Mass.Tables.treeFactor h m := by
    rw [atom_eq,one_div]
    rfl
  refine ⟨Z,g,all,positive,hb,plus,?_,relation,divergent,?_,?_⟩
  · have pw : (fun y => Z y ^ (p y)) = fun y => Real.exp (f y) := by
      funext y
      rcases (nn y).eq_or_lt with a|a
      · simp [f,← a]
      · exact Real.rpow_def_of_pos (positive y a) _
    rw [pw]
    exact hg
  · rw [factor]
    by_cases hs : Summable f
    · rw [relation _ hs.hasSum]
      apply bound
      simpa only [f,Z,Function.comp_def,E.symm_apply_apply] using E.hasSum_iff.mpr hs.hasSum
    · rw [divergent hs,← Mass.Tables.treeExp]
      exact mul_nonneg (Real.exp_pos _).le hb.le
  · rw [factor]
    exact Mass.Tables.treeLe h m

end RefereeCheck
