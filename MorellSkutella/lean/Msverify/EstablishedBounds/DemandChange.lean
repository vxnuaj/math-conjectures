/- Signed cost and discrepancy under changes of demands. See DemandChange.md. -/
import Msverify.K2.Cost
import Msverify.ExternalInputs.CostTransfer

namespace Msverify.DemandChange
open EstablishedBounds
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {k : ℕ} {s : V} {t : Fin k → V} {u v : A → V} {x : A → ℝ}
  {d e : Fin k → ℝ} {R : ℝ}

/-- A fixed ordered list of demand values. The terminal map can vary. -/
def Bound (d : Fin k → ℝ) (R : ℝ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (x c : A → ℝ),
    IsRankedDAG u v → (∀ i, t i ≠ s) → FractionalMultiflow u v s t d x →
    ∃ p : Routing u v s t, (∀ a, |routingLoad u v d p a - x a| < R) ∧
      cost c (routingLoad u v d p) ≤ cost c x

theorem mixture (h : Bound d R) (hg : IsRankedDAG u v) (ht : ∀ i, t i ≠ s)
    (hx : FractionalMultiflow u v s t d x) :
    ∃ w : FiniteProbability (Routing u v s t),
      w.IsBarycenter (routingLoad u v d) x ∧
      ∀ p, 0 < w.weight p → ∀ a, |routingLoad u v d p a - x a| < R := by
  let Y := fun p : Routing u v s t => routingLoad u v d p
  let ok := fun p => ∀ a, |Y p a - x a| < R
  obtain ⟨w,hn,hw,hok,hm⟩ := (route_hull_iff_weights Y ok x).mp
    ((route_hull_iff_cost Y ok x).mpr (fun c => h V A u v s t x c hg ht hx))
  exact ⟨⟨w,hn,hw⟩,hm,fun p hp => hok p hp.ne'⟩

theorem supported (h : Bound d R) (hd : ∀ i, 0 < d i) (hg : IsRankedDAG u v)
    (ht : ∀ i, t i ≠ s) (hx : FractionalMultiflow u v s t d x) (c : A → ℝ) :
    ∃ p : Routing u v s t, (∀ a, |routingLoad u v d p a - x a| < R) ∧
      cost c (routingLoad u v d p) ≤ cost c x ∧
      ∀ a, x a = 0 → ∀ i, (p i).flow a = 0 := by
  obtain ⟨w,hm,hgood⟩ := mixture h hg ht hx
  obtain ⟨p,hp,hc⟩ := TwoCost.select (ok := fun p => 0 < w.weight p) w hm (fun _ h => h) c
  refine ⟨p,hgood p hp,hc,?_⟩
  intro a ha i
  rcases (p i).flow_eq_zero_or_one a with h0|h1
  · exact h0
  have hpos : 0 < routingLoad u v d p a := by
    unfold routingLoad
    exact Finset.sum_pos'
      (fun j _ => mul_nonneg (hd j).le (by exact_mod_cast (p j).flow_nonneg a))
      ⟨i,Finset.mem_univ _,by simpa [h1] using hd i⟩
  have pos : 0 < x a := by
    rw [← hm a]
    exact Finset.sum_pos' (fun q _ => mul_nonneg (w.nonneg q)
      (routingLoad_nonneg u v (fun j => (hd j).le) q a))
      ⟨p,Finset.mem_univ _,mul_pos hp hpos⟩
  exact (pos.ne' ha).elim

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem load_add (d e : Fin k → ℝ) (p : Routing u v s t) :
    routingLoad u v (d + e) p = routingLoad u v d p + routingLoad u v e p := by
  ext a
  simp [routingLoad,add_mul,Finset.sum_add_distrib]

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem balance_add (d e : Fin k → ℝ) (s : V) (t : Fin k → V) (j : V) :
    multiflowBalance s t (d + e) j = multiflowBalance s t d j + multiflowBalance s t e j := by
  unfold multiflowBalance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [realEndpointBalance,Pi.add_apply]
  split_ifs <;> ring

omit [Fintype V] [DecidableEq A] in
theorem divergence_add (u v : A → V) (f g : A → ℝ) (j : V) :
    div u v (f + g) j = div u v f j + div u v g j := by
  simp only [div,Pi.add_apply,Finset.sum_add_distrib]
  ring

omit [DecidableEq A] [Fintype V] in
theorem add {y : A → ℝ} (hx : FractionalMultiflow u v s t d x)
    (hy : FractionalMultiflow u v s t e y) :
    FractionalMultiflow u v s t (d + e) (x + y) :=
  ⟨fun a => add_nonneg (hx.1 a) (hy.1 a),fun j => by
    rw [divergence_add,hx.2,hy.2,balance_add]⟩

theorem cap (hd : ∀ i, 0 ≤ d i) (hg : IsRankedDAG u v)
    (ht : ∀ i, t i ≠ s) (hx : FractionalMultiflow u v s t d x) (a : A) :
    x a ≤ ∑ i, d i := by
  obtain ⟨g,hdc,hs⟩ := hx.exists_pathDecomposition u v hg ht hd
  rw [← hs a]
  exact Finset.sum_le_sum fun i _ => (hdc i).flow_le_value u v a

/-- Existence of some retained subflow before optimizing. -/
theorem subflow (hd : ∀ i, 0 < d i) (he : ∀ i, 0 ≤ e i) (hle : e ≤ d)
    (hg : IsRankedDAG u v) (ht : ∀ i, t i ≠ s) (hx : FractionalMultiflow u v s t d x) :
    ∃ y : A → ℝ, FractionalMultiflow u v s t e y ∧ y ≤ x := by
  obtain ⟨g,hg',hsum⟩ := hx.exists_pathDecomposition u v hg ht (fun i => (hd i).le)
  let w := fun i => e i / d i
  let g' := fun i a => w i * g i a
  have hw (i) : 0 ≤ w i := div_nonneg (he i) (hd i).le
  have dec (i) : PathDecomposition u v s (t i) (e i) (g' i) := by
    obtain ⟨p,hp,h1,h2⟩ := hg' i
    refine ⟨fun r => w i * p r,fun r => mul_nonneg (hw i) (hp r),?_,?_⟩
    · rw [← Finset.mul_sum,h1]
      exact div_mul_cancel₀ _ (hd i).ne'
    intro a
    unfold g'
    rw [h2,Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm
  refine ⟨fun a => ∑ i, g' i a,
    fractionalMultiflow_of_pathDecomposition u v dec (fun _ => rfl),fun a => ?_⟩
  rw [← hsum a]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left ((hg' i).flow_nonneg u v a)
    ((div_le_one (hd i)).mpr (hle i))

theorem optimize (hd : ∀ i, 0 < d i) (he : ∀ i, 0 ≤ e i) (hle : e ≤ d)
    (hg : IsRankedDAG u v) (ht : ∀ i, t i ≠ s) (hx : FractionalMultiflow u v s t d x)
    (c : A → ℝ) :
    ∃ y : A → ℝ, FractionalMultiflow u v s t e y ∧ y ≤ x ∧
      ∀ z, FractionalMultiflow u v s t (d-e) z →
        (∀ a, y a = 0 → z a = 0) → cost c z ≤ cost c (x-y) := by
  obtain ⟨f,hf,hfx⟩ := subflow hd he hle hg ht hx
  let K := Set.Icc (0 : A → ℝ) x ∩ {w | div u v w = multiflowBalance s t e}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    apply isClosed_eq _ continuous_const
    unfold div
    fun_prop
  have hmem : f ∈ K := ⟨⟨hf.1,hfx⟩,funext hf.2⟩
  have hc : Continuous (cost c) := by unfold cost; fun_prop
  obtain ⟨y,⟨⟨hl,hu⟩,hb⟩,ho⟩ := hK.exists_isMinOn ⟨f,hmem⟩ hc.continuousOn
  change div u v y = multiflowBalance s t e at hb
  refine ⟨y,⟨hl,congrFun hb⟩,hu,?_⟩
  intro z hz hs
  obtain ⟨ε,hε,hε1,hn⟩ := CostTransfer.small_step
    (x := x-y) (fun a => sub_nonneg.mpr (hu a)) (fun a => hl a) hs
  let w := fun a => y a + ε * ((x-y) a - z a)
  have hw : w ∈ K := by
    refine ⟨⟨hn,fun a => ?_⟩,?_⟩
    · change y a + ε * (x a - y a - z a) ≤ x a
      linarith [mul_nonneg hε.le (hz.1 a),
        mul_le_of_le_one_left (sub_nonneg.mpr (hu a)) hε1]
    change div u v w = multiflowBalance s t e
    funext j
    have hdiv : div u v (x-y) j = div u v z j := by
      have h1 := divergence_add u v (x-y) y j
      have h2 := balance_add (d-e) e s t j
      rw [sub_add_cancel,hx.2,hb] at h1
      rw [sub_add_cancel] at h2
      rw [hz.2]
      linarith
    rw [← hb]
    simp only [w,div,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib] at hdiv ⊢
    linarith [congrArg (fun r => ε*r) hdiv]
  have hc' : cost c w = cost c y + ε * (cost c (x-y) - cost c z) := by
    unfold cost w
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hwc : cost c y ≤ cost c w := ho hw
  rw [hc'] at hwc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ε * (cost c (x-y) - cost c z)) hε)

omit [Fintype V] [DecidableEq A] in
theorem residual {y : A → ℝ} (hx : FractionalMultiflow u v s t d x)
    (hy : FractionalMultiflow u v s t e y) (hle : y ≤ x) :
    FractionalMultiflow u v s t (d-e) (x-y) := by
  refine ⟨fun a => sub_nonneg.mpr (hle a),fun j => ?_⟩
  have h1 := divergence_add u v (x-y) y j
  have h2 := balance_add (d-e) e s t j
  rw [sub_add_cancel,hx.2,hy.2] at h1
  rw [sub_add_cancel] at h2
  linarith

theorem remove (h : Bound e R) (he : ∀ i, 0 < e i) (hle : e ≤ d) :
    Bound d (R + ∑ i, (d i - e i)) := by
  intro V A fv fa ev ea u v s t x c hg ht hx
  have hd : ∀ i, 0 < d i := fun i => (he i).trans_le (hle i)
  have hr : ∀ i, 0 ≤ (d-e) i := fun i => sub_nonneg.mpr (hle i)
  obtain ⟨y,hy,hu,ho⟩ := optimize hd (fun i => (he i).le) hle hg ht hx c
  obtain ⟨p,hp,hc,hs⟩ := supported h he hg ht hy c
  have hz := routingLoad_is_fractional u v hr p
  have hF := residual hx hy hu
  have hcost := ho _ hz (fun a ha => Finset.sum_eq_zero fun i _ => by
    rw [hs a ha i,Int.cast_zero,mul_zero])
  have eq := load_add e (d-e) p
  rw [add_sub_cancel] at eq
  refine ⟨p,fun a => ?_,?_⟩
  · have hm := cap hr hg ht hF a
    have hn := cap hr hg ht hz a
    have hl := hF.1 a
    simp only [Pi.sub_apply] at hm hn hl
    rw [eq,Pi.add_apply,abs_lt]
    constructor <;> linarith [abs_lt.mp (hp a),hz.1 a]
  · have hc' := (cost_linear c).map_add (x-y) y
    rw [sub_add_cancel] at hc'
    rw [eq,(cost_linear c).map_add]
    linarith

theorem augment (h : Bound e R) (hd : ∀ i, 0 < d i) (hle : d ≤ e) :
    Bound d (R + ∑ i, (e i - d i)) := by
  classical
  intro V A fv fa ev ea u v s t x c hg ht hx
  have hr : ∀ i, 0 ≤ (e-d) i := fun i => sub_nonneg.mpr (hle i)
  have hex (i : Fin k) : ∃ p : DirectedPath u v s (t i), ∀ a ∈ p.arcs, 0 < x a :=
    RealDecomposition.supported_path u v hx (fun j => (hd j).le) i (hd i) (ht i)
  choose q0 _ using hex
  let z := fun p : Routing u v s t => routingLoad u v (e-d) p
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ (fun p => cost c (z p))
    ⟨q0,Finset.mem_univ _⟩
  have hz := routingLoad_is_fractional u v hr q
  have aug := add hx hz
  rw [add_sub_cancel] at aug
  obtain ⟨p,hp,hc⟩ := h V A u v s t _ c hg ht aug
  have hf := routingLoad_is_fractional u v hr p
  have eq := load_add d (e-d) p
  rw [add_sub_cancel] at eq
  rw [eq,(cost_linear c).map_add,(cost_linear c).map_add] at hc
  refine ⟨p,fun a => ?_,?_⟩
  · have hm := cap hr hg ht hf a
    have hn := cap hr hg ht hz a
    have ha := hp a
    simp only [Pi.sub_apply] at hm hn
    rw [eq,Pi.add_apply,Pi.add_apply,abs_lt] at ha
    rw [abs_lt]
    constructor <;> linarith [hf.1 a,hz.1 a]
  · have hlo := hq p (Finset.mem_univ _)
    unfold z at hlo
    linarith

theorem transfer (h : Bound e R) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) :
    Bound d (R + ∑ i, |d i - e i|) := by
  let b := fun i => min (d i) (e i)
  have hb (i) : 0 < b i := lt_min (hd i) (he i)
  have hb' : b ≤ e := fun i => min_le_right _ _
  have hb'' : b ≤ d := fun i => min_le_left _ _
  have hsum : (∑ i, (e i - b i)) + (∑ i, (d i - b i)) = ∑ i, |d i - e i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold b
    rcases le_total (d i) (e i) with hl|hl
    · rw [min_eq_left hl,abs_of_nonpos (sub_nonpos.mpr hl)]
      ring
    rw [min_eq_right hl,abs_of_nonneg (sub_nonneg.mpr hl)]
    ring
  rw [← hsum,← add_assoc]
  exact remove (augment h hb hb') hb hb''

theorem chain {n : ℕ} {d : Fin (n+1) → ℝ} (hc : ExternalInputs.PositiveDivisibilityChain d) :
    Bound d (d 0) := by
  intro V A fv fa ev ea u v s t x c hg ht hx
  obtain ⟨p,hm,hp⟩ := morellSkutella4_strict u v hg ht hc hx
  exact TwoCost.select p hm hp c

end Msverify.DemandChange
