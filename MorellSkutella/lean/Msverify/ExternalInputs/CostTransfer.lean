/- Existence version of Swamy–Traub–Vargas Koch–Zenklusen,
   Theorems 2.2, 1.6 and Proposition 3.1. Signed costs, fixed demands. -/
import Msverify.EstablishedBounds.Separation

namespace Msverify.CostTransfer
open EstablishedBounds

variable {V A : Type} {s : V} {t : V} {tail head : A → V} {k : ℕ}

def liftPath {p : A → Prop}
    (P : DirectedPath (tail ∘ (@Subtype.val _ p)) (head ∘ Subtype.val) s t) :
    DirectedPath tail head s t where
  arcs := P.arcs.map Subtype.val
  arcs_ne_nil := fun h => P.arcs_ne_nil (List.map_eq_nil_iff.mp h)
  arc_nodup := P.arc_nodup.map Subtype.val_injective
  start_eq := by simpa only [List.head_map,Function.comp_apply] using P.start_eq
  end_eq := by simpa only [List.getLast_map,Function.comp_apply] using P.end_eq
  chain := (List.isChain_map _).mpr P.chain
  vertex_nodup := by rw [List.map_map]; exact P.vertex_nodup

variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem lift_present {p : A → Prop}
    (P : DirectedPath (tail ∘ (@Subtype.val _ p)) (head ∘ Subtype.val) s t)
    (a : Subtype p) : (liftPath P).flow a.val = P.flow a := by
  rw [DirectedPath.flow,DirectedPath.flow,arcListFlow_eq_indicator (liftPath P).arc_nodup,
    arcListFlow_eq_indicator P.arc_nodup]
  have he : a.val ∈ (liftPath P).arcs ↔ a ∈ P.arcs := by
    change _ ∈ P.arcs.map Subtype.val ↔ _
    rw [List.mem_map]
    exact ⟨fun ⟨b,hb,h⟩ => (Subtype.ext h : b = a) ▸ hb,fun ha => ⟨a,ha,rfl⟩⟩
  by_cases h : a ∈ P.arcs <;> simp only [he,h,↓reduceIte]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem lift_absent {p : A → Prop}
    (P : DirectedPath (tail ∘ (@Subtype.val _ p)) (head ∘ Subtype.val) s t)
    {a : A} (ha : ¬p a) : (liftPath P).flow a = 0 := by
  apply ((liftPath P).flow_eq_zero_iff_not_mem _).mpr
  change a ∉ P.arcs.map Subtype.val
  rw [List.mem_map]
  rintro ⟨b,_,rfl⟩
  exact ha b.property

omit [Fintype V] [DecidableEq A] in
theorem restrict_div (p : A → Prop) [DecidablePred p] (u v : A → V)
    (y : A → ℝ) (hy : ∀ a, ¬p a → y a = 0) (w : V) :
    div (u ∘ (@Subtype.val _ p)) (v ∘ Subtype.val) (y ∘ Subtype.val) w = div u v y w := by
  have he (f : A → V) :
      (∑ a : Subtype p, if f a.val = w then y a.val else 0) =
      ∑ a, if f a = w then y a else 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype p (fun a => if f a = w then y a else 0)]
    have h0 : (∑ a : {a // ¬p a}, if f a.val = w then y a.val else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hy a.val a.property]
    rw [h0,add_zero]
  simp only [div,Finset.sum_filter,Function.comp_apply,he]

/-- The hypothesis is uniform over graphs but demands and radius stay fixed. -/
def Rounds (d : Fin k → ℝ) (D : ℝ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (x : A → ℝ),
    C1.Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) →
    C1.EquationOne u v s t d x → ∃ p : Routing u v s t,
      ∀ a, x a - D ≤ routingLoad u v d p a ∧ routingLoad u v d p a ≤ x a + D

variable {d : Fin k → ℝ} {D : ℝ} {b : Fin k → V} {x : A → ℝ}

theorem supported (H : Rounds d D) (hD : 0 ≤ D)
    (hg : C1.Acyclic tail head) (hi : Function.Injective b) (hne : ∀ i, b i ≠ s)
    (hx : C1.EquationOne tail head s b d x) :
    ∃ P : Routing tail head s b, ∀ a,
      (x a - D ≤ routingLoad tail head d P a ∧ routingLoad tail head d P a ≤ x a + D) ∧
      (x a = 0 → routingLoad tail head d P a = 0) := by
  classical
  let p := fun a => x a ≠ 0
  let u := tail ∘ (@Subtype.val A p)
  let v := head ∘ (@Subtype.val A p)
  have ha : C1.Acyclic u v := by
    obtain ⟨r,hr⟩ := (C1.ranked_iff_acyclic _ _).mpr hg
    exact (C1.ranked_iff_acyclic _ _).mp ⟨r,fun a => hr a.val⟩
  have he : C1.EquationOne u v s b d (x ∘ Subtype.val) := by
    obtain ⟨hn,hd⟩ := (C1.equationOne_iff hi hne).mp hx
    apply (C1.equationOne_iff hi hne).mpr
    exact ⟨fun a => hn a.val,fun w =>
      (restrict_div p tail head x (fun _ h => not_not.mp h) w).trans (hd w)⟩
  obtain ⟨P,hP⟩ := H V (Subtype p) u v s b _ ha hi hne he
  let Q : Routing tail head s b := fun i => liftPath (P i)
  refine ⟨Q,fun a => ?_⟩
  by_cases hp : p a
  · have hh : routingLoad tail head d Q a = routingLoad u v d P ⟨a,hp⟩ := by
      unfold routingLoad
      exact Finset.sum_congr rfl (fun i _ => by rw [show (Q i).flow a = _ from
        lift_present (P i) ⟨a,hp⟩])
    rw [hh]
    exact ⟨hP ⟨a,hp⟩,fun h0 => (hp h0).elim⟩
  have hx0 : x a = 0 := not_not.mp hp
  have hh : routingLoad tail head d Q a = 0 := Finset.sum_eq_zero fun i _ => by
    rw [show (Q i).flow a = 0 from lift_absent (P i) hp,Int.cast_zero,mul_zero]
  rw [hh,hx0]
  exact ⟨⟨by linarith,by linarith⟩,fun _ => rfl⟩

omit [Fintype V] [DecidableEq A] in
theorem optimum (hx : ∀ a, 0 ≤ x a) (hD : 0 ≤ D) (c : A → ℝ) (u v : A → V) :
    ∃ y : A → ℝ, (∀ a, 0 ≤ y a) ∧ div u v y = div u v x ∧
      (∀ a, x a - D ≤ y a ∧ y a ≤ x a + D) ∧
      ∀ w : A → ℝ, (∀ a, 0 ≤ w a) → div u v w = div u v x →
      (∀ a, x a - D ≤ w a ∧ w a ≤ x a + D) → cost c y ≤ cost c w := by
  let l := fun a => max 0 (x a - D)
  let r := fun a => x a + D
  let K := Set.Icc l r ∩ {w | div u v w = div u v x}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    apply isClosed_eq _ continuous_const
    unfold div
    fun_prop
  have hmem : x ∈ K := ⟨⟨fun a => max_le (hx a) (sub_le_self _ hD),
    fun a => le_add_of_nonneg_right hD⟩,rfl⟩
  have hc : Continuous (cost c) := by unfold cost; fun_prop
  obtain ⟨y,⟨⟨hl,hu⟩,he⟩,ho⟩ := hK.exists_isMinOn ⟨x,hmem⟩ hc.continuousOn
  exact ⟨y,fun a => (max_le_iff.mp (hl a)).1,he,
    fun a => ⟨(max_le_iff.mp (hl a)).2,hu a⟩,
    fun _ hn hw h => ho ⟨⟨fun a => max_le (hn a) (h a).1,fun a => (h a).2⟩,hw⟩⟩

omit [DecidableEq A] in
theorem small_step {y z : A → ℝ} (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (hz : ∀ a, y a = 0 → z a = 0) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ a, 0 ≤ y a + e * (x a - z a) := by
  classical
  let B := Finset.univ.filter fun a => x a < z a
  by_cases h : B.Nonempty
  · let f := fun a => y a / (z a - x a)
    obtain ⟨a,ha,hm⟩ := Finset.exists_min_image B f h
    have hh := (Finset.mem_filter.mp ha).2
    have hp : 0 < f a := div_pos ((hy a).lt_of_ne (by
      intro h0
      linarith [hx a,hz a h0.symm])) (sub_pos.mpr hh)
    let e := min 1 (f a)
    have he : 0 < e := lt_min zero_lt_one hp
    refine ⟨e,he,min_le_left _ _,fun j => ?_⟩
    by_cases hj : x j < z j
    · have hle : e ≤ f j := (min_le_right _ _).trans
        (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
      linarith [(le_div_iff₀ (sub_pos.mpr hj)).mp hle]
    exact add_nonneg (hy j) (mul_nonneg he.le (sub_nonneg.mpr (le_of_not_gt hj)))
  refine ⟨1,zero_lt_one,le_rfl,fun j => ?_⟩
  have hj : z j ≤ x j := le_of_not_gt fun hj =>
    h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  linarith [hy j]

omit [Fintype V] [DecidableEq A] in
theorem step (y z : A → ℝ) (c : A → ℝ) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hy : ∀ a, x a - D ≤ y a ∧ y a ≤ x a + D)
    (hz : ∀ a, y a - D ≤ z a ∧ z a ≤ y a + D)
    (hd : div tail head z = div tail head x) :
    let w := fun a => y a + e * (x a - z a)
    div tail head w = div tail head y ∧
    (∀ a, x a - D ≤ w a ∧ w a ≤ x a + D) ∧
    (cost c y ≤ cost c w → cost c z ≤ cost c x) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · funext v
    have h := congrFun hd v
    simp only [div,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib] at h ⊢
    linarith [congrArg (fun r => e*r) h]
  · intro a
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hy a).1 (sub_nonneg.mpr he1),
        mul_le_mul_of_nonneg_left (hz a).2 he.le]
    · linarith [mul_le_mul_of_nonneg_left (hy a).2 (sub_nonneg.mpr he1),
        mul_le_mul_of_nonneg_left (hz a).1 he.le]
  · have hh : cost c (fun a => y a + e * (x a - z a)) =
        cost c y + e * (cost c x - cost c z) := by
      unfold cost
      rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    intro h
    rw [hh] at h
    apply le_of_mul_le_mul_left _ he
    linarith


/-- Twice the radius and no restriction on cost signs. -/
theorem transfer (H : Rounds d D) (hD : 0 ≤ D)
    (hg : C1.Acyclic tail head) (hi : Function.Injective b) (hne : ∀ i, b i ≠ s)
    (hx : C1.EquationOne tail head s b d x) (c : A → ℝ) :
    ∃ P : Routing tail head s b,
      (∀ a, x a - 2*D ≤ routingLoad tail head d P a ∧ routingLoad tail head d P a ≤ x a + 2*D) ∧
      cost c (routingLoad tail head d P) ≤ cost c x := by
  have hb := ((C1.equationOne_iff hi hne).mp hx).2
  obtain ⟨y,hn,hdiv,hy,hmin⟩ := optimum hx.1 hD c tail head
  have hy' : C1.EquationOne tail head s b d y :=
    (C1.equationOne_iff hi hne).mpr ⟨hn,by rw [hdiv]; exact hb⟩
  obtain ⟨P,hP⟩ := supported H hD hg hi hne hy'
  let z := routingLoad tail head d P
  have hz : div tail head z = div tail head x :=
    funext fun v => (div_routingLoad tail head d P v).trans (hb v).symm
  obtain ⟨e,he,he1,hew⟩ := small_step (z := z) hx.1 hn (fun a => (hP a).2)
  obtain ⟨hw,hbox,hcost⟩ := step y z c he he1 hy (fun a => (hP a).1) hz
  refine ⟨P,fun a => ?_,hcost (hmin _ hew (hw.trans hdiv) hbox)⟩
  constructor <;> linarith [(hy a).1,(hy a).2,(hP a).1.1,(hP a).1.2]

theorem hull (H : Rounds d D) (hD : 0 ≤ D)
    (hg : C1.Acyclic tail head) (hi : Function.Injective b) (hne : ∀ i, b i ≠ s)
    (hx : C1.EquationOne tail head s b d x) :
    let y := fun p : Routing tail head s b => routingLoad tail head d p
    x ∈ convexHull ℝ (y '' {p | ∀ a, x a - 2*D ≤ y p a ∧ y p a ≤ x a + 2*D}) :=
  (two_sided_hull_iff_cost tail head s b d x (2*D)).mpr (transfer H hD hg hi hne hx)

variable [NeZero k]

theorem of_count (h : C1.At k) (hd : ∀ i, 0 < d i) : Rounds d (C1.largest d) :=
  fun V A _ _ _ _ u v a t x hg hi ht hx => h V A u v a t d x hg hi ht hd hx

theorem e09 (h : C1.ConjectureOne) {n : ℕ} {d : Fin (n+1) → ℝ} {t : Fin (n+1) → V}
    (hg : C1.Acyclic tail head) (hi : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne tail head s t d x) (c : A → ℝ) :
    ∃ P : Routing tail head s t,
      (∀ a, x a - 2*C1.largest d ≤ routingLoad tail head d P a ∧
        routingLoad tail head d P a ≤ x a + 2*C1.largest d) ∧
      cost c (routingLoad tail head d P) ≤ cost c x :=
  transfer (of_count (h n) hd) ((hd 0).le.trans (Finset.le_sup' d (Finset.mem_univ 0)))
    hg hi hne hx c


end Msverify.CostTransfer
