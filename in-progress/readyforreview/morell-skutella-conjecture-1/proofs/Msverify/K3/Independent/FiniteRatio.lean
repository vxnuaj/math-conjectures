import Msverify.K3.Independent.FiniteStrict

namespace Msverify.K3.Game.Ratio

open C1 Finset

def vector (N b : ℕ) : Fin 3 → ℕ := ![N,N,b]

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {I : K3Instance u v} {N b R : ℕ}

omit [Fintype V] in
/-- Reweight all three normalized flows without changing their destinations. -/
theorem change (X : K3FractionalFlow u v I) (w : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    FractionalMultiflow u v I.source I.terminal w
      (fun a => ∑ i, w i * X.normalized i a) := by
  apply realSTFlow_sum
  intro i
  refine ⟨fun a => mul_nonneg (hw i) (X.normalized_nonneg i a),fun z => ?_⟩
  rw [div_const_mul,X.div_normalized,realEndpointBalance_mul,mul_one]

theorem restore (X : K3FractionalFlow u v I)
    (p : Routing u v I.source I.terminal) (a : A) (w : Fin 3 → ℝ)
    (h0 : w 0 = I.d2) (h1 : w 1 = I.d2) :
    |routingLoad u v I.demand p a - X.aggregate a| ≤
      |routingLoad u v w p a - ∑ i, w i * X.normalized i a| +
      (I.d1-I.d2) + |I.d3-w 2| := by
  let z (i) := ((p i).flow a : ℝ) - X.normalized i a
  have hz (i) : |z i| ≤ 1 := by
    obtain ⟨hl,hh⟩ := X.windows.normalized_bounds i a
    rcases (p i).flow_eq_zero_or_one a with h|h <;>
      simp only [z,h,Int.cast_zero,Int.cast_one] <;> rw [abs_le] <;> constructor <;> linarith
  have ha : |(I.d1-I.d2)*z 0| ≤ I.d1-I.d2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr I.d2_le_d1)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr I.d2_le_d1) (hz _)
  have hb : |(I.d3-w 2)*z 2| ≤ |I.d3-w 2| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz _)
  let e := routingLoad u v w p a - ∑ i, w i * X.normalized i a
  have eq : routingLoad u v I.demand p a - X.aggregate a =
      (e + (I.d1-I.d2)*z 0) + (I.d3-w 2)*z 2 := by
    simp only [e,z,routingLoad,K3FractionalFlow.aggregate,Fin.sum_univ_three,
      X.commodity_eq_demand_mul_normalized,h0,h1,K3Instance.d1,K3Instance.d2,K3Instance.d3]
    ring
  rw [eq]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add le_rfl ha)) hb)

theorem local_bound (X : K3FractionalFlow u v I) (hN : 0 < N)
    (test : checkVector (vector N b) R = true) :
    ∃ p : Routing u v I.source I.terminal, (∀ i, Omit.Supported X.aggregate (p i)) ∧
      ∀ a, |routingLoad u v I.demand p a - X.aggregate a| <
        I.d2/N*R + (I.d1-I.d2) + |I.d3-I.d2/N*b| := by
  have h : 0 < I.d2/N := div_pos I.d2_pos (by positivity)
  let w (i) := I.d2/N*(vector N b i : ℝ)
  have hw (i) : 0 ≤ w i := mul_nonneg h.le (by positivity)
  obtain ⟨l,hc,hwin⟩ := (vector_iff ..).mp test
  obtain ⟨p,hp,he⟩ := route hc hwin I.dag I.terminal_ne_source h (change X w hw)
  have hw0 : w 0 = I.d2 := div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)
  have hw1 : w 1 = I.d2 := hw0
  refine ⟨p,fun i a ha => ?_,fun a => ?_⟩
  · have hpos := hp i a ha
    by_contra! hz
    apply hpos.not_ge
    refine le_of_eq (sum_eq_zero fun j _ => ?_)
    have zero : X.commodity j a = 0 :=
      le_antisymm ((single_le_sum (f := fun k => X.commodity k a)
        (fun k _ => X.nonneg k a) (mem_univ j)).trans hz) (X.nonneg j a)
    rw [K3FractionalFlow.normalized,zero,zero_div,mul_zero]
  exact (restore X p a w hw0 hw1).trans_lt
    (add_lt_add_left (add_lt_add_left (he a) _) _)


/-- A single successful test gives a bound on every instance.
The two smaller demands control the approximation error. -/
theorem estimate (hN : 0 < N) (test : checkVector (vector N b) R = true)
    {s : V} {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (ac : Acyclic u v) (hi : Function.Injective t) (hn : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne u v s t d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) :
    ∃ p : Routing u v s t, ∀ a,
      |routingLoad u v d p a - x a| < largest d +
      d (σ 1) * ((R:ℝ)/N-1 + |d (σ 2)/d (σ 1) - (b:ℝ)/N|) := by
  let K : K3Instance u v :=
    ⟨s,t ∘ σ,d ∘ σ,(ranked_iff_acyclic u v).mpr ac,fun i => hn (σ i),
      fun i => hd (σ i),hs (by decide),hs (by decide)⟩
  have hf := (equationOne_iff hi hn).mp hx
  have flow : FractionalMultiflow u v s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1,fun w => ?_⟩
    rw [permute_balance,hf.2]
  obtain ⟨Y,hY⟩ := (K.fractional_iff_exists_aggregate u v x).mp flow
  obtain ⟨r,_,he⟩ := local_bound Y hN test
  obtain ⟨p,hp⟩ := unpermute (d := d) σ r
  refine ⟨p,fun a => ?_⟩
  rw [hp,sorted_maximum hs,← hY]
  refine (he a).trans_eq ?_
  change _ = K.d1 + K.d2 * ((R:ℝ)/N-1 + |K.d3/K.d2 - (b:ℝ)/N|)
  have eq : |K.d3-K.d2/N*b| = K.d2 * |K.d3/K.d2 - (b:ℝ)/N| := by
    rw [← abs_of_pos K.d2_pos,← abs_mul,abs_of_pos K.d2_pos]
    congr 1
    rw [mul_sub,mul_div_cancel₀ _ K.d2_pos.ne']
    ring
  rw [eq]
  ring

/-- If one instance fails, its ratio forces a whole region of failed tests.
Even test thresholds a little larger than N must fail there. -/
theorem region (bad : ¬ ThreeDemands) :
    ∃ t δ : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < δ ∧
      ∀ N b R : ℕ, 0 < N → (R:ℝ)/N-1 + |t - (b:ℝ)/N| < δ →
        checkVector (vector N b) R = false := by
  unfold ThreeDemands At at bad
  push Not at bad
  obtain ⟨V,A,fv,fa,ev,ea,u,v,s,l,d,x,ac,hi,hn,hd,hx,hbad⟩ := bad
  obtain ⟨q⟩ := Limit.seed ac hn hd ((equationOne_iff hi hn).mp hx)
  obtain ⟨ε,hε,hg⟩ := Limit.gap q hbad
  obtain ⟨σ,hs⟩ := exists_sort d
  have h2 := hd (σ 1)
  have h3 := hd (σ 2)
  refine ⟨d (σ 2)/d (σ 1),ε/d (σ 1),div_pos h3 h2,
    (div_le_one h2).mpr (hs (by decide : (1:Fin 3) ≤ 2)),div_pos hε h2,
    fun N b R hN close => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,hp⟩ := estimate hN h ac hi hn hd hx σ hs
  obtain ⟨a,ha⟩ := hg p
  have := ha.trans_lt (hp a)
  linarith [(lt_div_iff₀ h2).mp close]

theorem interval (bad : ¬ ThreeDemands) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ u < 1 ∧ ∃ M : ℕ, 0 < M ∧
      ∀ N b : ℕ, M ≤ N → l < (b:ℝ)/N → (b:ℝ)/N < u →
        checkVector (vector N b) (N+1) = false := by
  obtain ⟨t,δ,ht,ht',hd,h⟩ := region bad
  obtain ⟨l,hl,hlt⟩ := exists_between
    (max_lt ht (sub_lt_self t (half_pos hd)) : max 0 (t-δ/2) < t)
  obtain ⟨u,hlu,hut⟩ := exists_between hlt
  obtain ⟨M,hM⟩ := exists_nat_gt (2/δ)
  have hm : (0:ℝ) < M := (by positivity : (0:ℝ)<2/δ).trans hM
  refine ⟨l,u,(le_max_left ..).trans_lt hl,hlu,hut.trans_le ht',M,by exact_mod_cast hm,
    fun N b hn h1 h2 => ?_⟩
  have hN := (by exact_mod_cast hn : (M:ℝ) ≤ N)
  have hN' := hm.trans_le hN
  apply h _ _ _ (by exact_mod_cast hN')
  have small : 1/(N:ℝ) < δ/2 := by
    rw [div_lt_iff₀ hN']
    linarith [(div_lt_iff₀ hd).mp (hM.trans_le hN)]
  push_cast
  rw [add_div,div_self hN'.ne',abs_of_pos (sub_pos.mpr (h2.trans hut))]
  linarith [(le_max_right 0 (t-δ/2)).trans_lt hl]


def oddTests (m : ℕ) : Bool :=
  decide (∀ j : Fin m, checkVector (vector (2*m) (2*j.val+1)) (2*m+1) = true)

theorem true_of_three (h : ThreeDemands) (m : ℕ) : oddTests m = true := by
  rw [oddTests,decide_eq_true_eq]
  intro j
  rw [decision]
  have hj := j.isLt
  have hm : 0 < 2*m := by omega
  have hv : ∀ i, 0 < vector (2*m) (2*j.val+1) i := by
    intro i
    fin_cases i <;> simp [vector] <;> omega
  have he : univ.sup (vector (2*m) (2*j.val+1)) = 2*m := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [vector]
    exact le_sup (f := vector (2*m) (2*j.val+1)) (mem_univ 0)
  exact (passes_iff ..).mp ((all_grids 3).mp h _ hm) _ hv he

/-- Each point of (0,1] lies within half a mesh width of a midpoint. -/
theorem midpoint {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {m : ℕ} (hm : 0 < m) :
    ∃ j : Fin m, |t - ((2*j.val+1:ℕ) : ℝ)/(2*m:ℕ)| ≤ 1/(2*m:ℕ) := by
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hp := mul_pos ht hmp
  have h1 := Nat.ceil_pos.mpr hp
  have h2 : ⌈t*m⌉₊ ≤ m := Nat.ceil_le.mpr (by nlinarith)
  let j : Fin m := ⟨⌈t*m⌉₊-1,by omega⟩
  have hj : (j.val:ℝ)+1 = ⌈t*m⌉₊ := by
    exact_mod_cast (show j.val+1 = ⌈t*m⌉₊ by unfold j; simp; omega)
  refine ⟨j,?_⟩
  push_cast
  rw [← mul_div_cancel_right₀ t (by positivity : (2*(m:ℝ)) ≠ 0),
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2*(m:ℝ)))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [Nat.le_ceil (t*m),Nat.ceil_lt_add_one hp.le]

theorem mesh {m : ℕ} (hm : 0 < m) (tests : oddTests m = true)
    {s : V} {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (ac : Acyclic u v) (hi : Function.Injective t) (hn : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne u v s t d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) :
    ∃ p : Routing u v s t, ∀ a,
      |routingLoad u v d p a - x a| < largest d + d (σ 1)/m := by
  rw [oddTests,decide_eq_true_eq] at tests
  obtain ⟨j,hj⟩ := midpoint (div_pos (hd (σ 2)) (hd (σ 1)))
    ((div_le_one (hd (σ 1))).mpr (hs (by decide : (1:Fin 3) ≤ 2))) hm
  have hM : 0 < 2*m := by omega
  have hM' : (0:ℝ) < ((2*m:ℕ):ℝ) := by exact_mod_cast hM
  obtain ⟨p,hp⟩ := estimate hM (tests j) ac hi hn hd hx σ hs
  refine ⟨p,fun a => (hp a).trans_le ?_⟩
  rw [Nat.cast_add (2*m) 1,Nat.cast_one,add_div,div_self hM'.ne']
  have h := mul_le_mul_of_nonneg_left hj (hd (σ 1)).le
  rw [Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  have he : d (σ 1)/m = 2*d (σ 1)*(1/(2*m)) := by ring
  linarith

/-- One need only find arbitrarily large successful rows. -/
theorem sparse : ThreeDemands ↔ ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ oddTests m = true := by
  constructor
  · exact fun h M => ⟨M,le_rfl,true_of_three h M⟩
  intro tests
  by_contra bad
  obtain ⟨t,δ,ht,ht',hd,h⟩ := region bad
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ)
  obtain ⟨m,hm,hyes⟩ := tests M
  have big := hM.trans_le (by exact_mod_cast hm : (M:ℝ) ≤ m)
  have hmp : (0:ℝ) < m := (by positivity : (0:ℝ) < 1/δ).trans big
  have pos : 0 < m := by exact_mod_cast hmp
  obtain ⟨j,hj⟩ := midpoint ht ht' pos
  rw [oddTests,decide_eq_true_eq] at hyes
  have hn : 0 < 2*m := by omega
  have hn' : (0:ℝ) < ((2*m:ℕ):ℝ) := by exact_mod_cast hn
  have hp : 2 / ((2*m:ℕ):ℝ) < δ := by
    rw [div_lt_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat]
    linarith [(div_lt_iff₀ hd).mp big]
  refine Bool.false_ne_true ((h _ _ _ hn ?_).symm.trans (hyes j))
  rw [Nat.cast_add (2*m) 1,Nat.cast_one,add_div,div_self hn'.ne']
  rw [div_eq_mul_inv] at hp
  rw [one_div] at hj ⊢
  linarith


/-- One successful row also gives the exact weak guarantee on all
graphs up to an explicit arc budget. -/
theorem bounded {m : ℕ} (hm : 0 < m) (tests : oddTests m = true)
    (size : Signs.bound (3 + Fintype.card A) ≤ m)
    {s : V} {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (ac : Acyclic u v) (hi : Function.Injective t) (hn : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne u v s t d x) :
    Good u v s t d x := by
  obtain ⟨e,g,he,_,hf,heq⟩ := Signs.pattern hd ((equationOne_iff hi hn).mp hx)
  obtain ⟨σ,hs⟩ := exists_sort (Signs.lift e)
  have hp (i) : 0 < Signs.lift e i := by simpa [Signs.lift] using (he i).1
  obtain ⟨p,hr⟩ := mesh hm tests ac hi hn hp ((equationOne_iff hi hn).mpr hf) σ hs
  have hmax : largest (Signs.lift e) = (univ.sup e : ℕ) := scale_max e
  have hu : Signs.lift e (σ 1) / m ≤ 1 := by
    rw [div_le_one (by positivity : (0:ℝ) < m),Signs.lift]
    exact_mod_cast (he _).2.trans size
  refine ⟨p,fun a => ?_⟩
  have hw : |routingLoad u v (Signs.lift e) p a - Signs.lift g a| ≤ largest (Signs.lift e) := by
    rw [hmax]
    apply discrete
    rw [Nat.cast_add,Nat.cast_one,← hmax]
    exact (hr a).trans_le (add_le_add le_rfl hu)
  have h := abs_le.mp ((heq p a).2.mpr hw)
  constructor <;> linarith

end Msverify.K3.Game.Ratio
