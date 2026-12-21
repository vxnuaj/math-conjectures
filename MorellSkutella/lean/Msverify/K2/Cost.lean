/- Two demands with signed costs. See Cost.md. -/
import Msverify.EstablishedBounds.CostQuestion
import Msverify.ExternalInputs.Chain
import Msverify.Foundations.RealDecomposition

namespace Msverify.TwoCost
open EstablishedBounds

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {t : Fin 2 → V} {d : Fin 2 → ℝ} {x : A → ℝ}

omit [DecidableEq A] in
/-- A positive-weight term meeting all the stated restrictions can be
selected at or below any given linear cost of the mean. -/
theorem select {R : Type} [Fintype R] {load : R → A → ℝ} {ok : R → Prop}
    (p : FiniteProbability R) (hm : p.IsBarycenter load x)
    (good : ∀ r, 0 < p.weight r → ok r) (c : A → ℝ) :
    ∃ r, ok r ∧ cost c (load r) ≤ cost c x := by
  exact (route_hull_iff_cost load ok x).mp
    ((route_hull_iff_weights load ok x).mpr
      ⟨p.weight,p.nonneg,p.sum_weight,fun r h => good r (lt_of_le_of_ne (p.nonneg r) (Ne.symm h)),hm⟩) c

/-- Neither the path used to augment the input nor prices occur here. -/
def Admissible (d : Fin 2 → ℝ) (x : A → ℝ) (p : Routing tail head s t) : Prop :=
  ∀ a, ((p 0).flow a = 0 → (p 1).flow a = 0 → x a < d 0) ∧
       ((p 0).flow a = 1 → (p 1).flow a = 1 → d 1 < x a)

def extra (d : Fin 2 → ℝ) (q : DirectedPath tail head s (t 1)) (a : A) : ℝ :=
  (d 0 - d 1) * (q.flow a : ℝ)

def equal (d : Fin 2 → ℝ) : Fin 2 → ℝ := fun _ => d 0

omit [Fintype V] in
theorem augmented (hs : d 1 ≤ d 0) (hx : FractionalMultiflow tail head s t d x)
    (q : DirectedPath tail head s (t 1)) :
    FractionalMultiflow tail head s t (equal d) (x + extra d q) := by
  refine ⟨fun a => add_nonneg (hx.1 a) (mul_nonneg (sub_nonneg.mpr hs)
    (by exact_mod_cast q.flow_nonneg a)),fun v => ?_⟩
  have add : div tail head (x + extra d q) v =
      div tail head x v + div tail head (extra d q) v := by
    simp only [div, Pi.add_apply, Finset.sum_add_distrib]
    ring
  rw [add,hx.2]
  unfold extra
  rw [q.real_div_smul]
  simp only [multiflowBalance,Fin.sum_univ_two,equal,realEndpointBalance]
  split_ifs <;> ring

theorem compare_path (hg : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hs : d 1 ≤ d 0) (hx : FractionalMultiflow tail head s t d x)
    (c : A → ℝ) (q : DirectedPath tail head s (t 1)) :
    ∃ p : Routing tail head s t, Admissible d x p ∧
      cost c (routingLoad tail head (equal d) p) ≤ cost c (x + extra d q) := by
  have chain : ExternalInputs.PositiveDivisibilityChain (equal d) :=
    ⟨fun _ => hd 0,fun _ _ _ => ⟨1,by simp [equal]⟩⟩
  obtain ⟨p,hm,he⟩ := morellSkutella4_strict tail head hg ht chain (augmented hs hx q)
  refine select (ok := Admissible d x) p hm ?_ c
  intro r hr a
  have h := abs_lt.mp (he r hr a)
  rw [routingLoad, Fin.sum_univ_two] at h
  simp only [equal,Pi.add_apply,extra] at h
  constructor
  · intro h0 h1
    rcases q.flow_eq_zero_or_one a with hq | hq <;>
      simp only [h0,h1,hq,Int.cast_zero,Int.cast_one,mul_zero,mul_one] at h <;> linarith
  · intro h0 h1
    rcases q.flow_eq_zero_or_one a with hq | hq <;>
      simp only [h0,h1,hq,Int.cast_zero,Int.cast_one,mul_zero,mul_one] at h <;> linarith

theorem minimum (hg : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hs : d 1 ≤ d 0) (hx : FractionalMultiflow tail head s t d x)
    (c : A → ℝ) :
    ∃ p : Routing tail head s t, Admissible d x p ∧
      cost c (routingLoad tail head d p) ≤ cost c x := by
  classical
  let S := Finset.univ.filter (fun p : Routing tail head s t => Admissible d x p)
  let u := fun p : Routing tail head s t => routingLoad tail head (equal d) p
  have nonempty : S.Nonempty := by
    obtain ⟨q,_⟩ := RealDecomposition.supported_path tail head hx (fun i => (hd i).le)
      1 (hd 1) (ht 1)
    obtain ⟨r,hr,_⟩ := compare_path hg ht hd hs hx c q
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
  obtain ⟨p,hp,hl⟩ := Finset.exists_min_image S (fun p => cost c (u p)) nonempty
  refine ⟨p,(Finset.mem_filter.mp hp).2,?_⟩
  obtain ⟨r,hr,hrc⟩ := compare_path hg ht hd hs hx c (p 1)
  have h := (hl r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)).trans hrc
  have eq : u p = routingLoad tail head d p + extra d (p 1) := by
    funext a
    simp only [u,routingLoad,Fin.sum_univ_two,equal,Pi.add_apply,extra]
    ring
  rw [eq,(cost_linear c).map_add,(cost_linear c).map_add] at h
  exact le_of_add_le_add_right h

/-- Every positive term which is strictly between the two extremal loads
forces the mean strictly between them as well. -/
private theorem mean_interior {R : Type} [Fintype R] (w y : R → ℝ) (m T : ℝ)
    (hn : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (hm : ∑ r, w r * y r = m)
    (bounds : ∀ r, 0 ≤ y r ∧ y r ≤ T)
    (p : R) (hp : 0 < w p) (hy : 0 < y p ∧ y p < T) : 0 < m ∧ m < T := by
  have lo := Finset.sum_pos' (s := Finset.univ) (f := fun r => w r * y r)
    (fun r _ => mul_nonneg (hn r) (bounds r).1)
    ⟨p,Finset.mem_univ _,mul_pos hp hy.1⟩
  have hi : ∑ r, w r * y r < ∑ r, w r * T :=
    Finset.sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (bounds r).2 (hn r))
      ⟨p,Finset.mem_univ _,mul_lt_mul_of_pos_left hy.2 hp⟩
  rw [hm] at lo
  rw [hm,← Finset.sum_mul,hw,one_mul] at hi
  exact ⟨lo,hi⟩

omit [Fintype A] [Fintype V] [DecidableEq V] in
theorem range (p : Routing tail head s t) (a : A) :
    let y := routingLoad tail head d p a
    y = 0 ∨ y = d 0 ∨ y = d 1 ∨ y = d 0 + d 1 := by
  simp only [routingLoad,Fin.sum_univ_two]
  rcases (p 0).flow_eq_zero_or_one a with h | h <;>
    rcases (p 1).flow_eq_zero_or_one a with k | k <;> simp [h,k]

theorem sorted_mixture (hg : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hs : d 1 ≤ d 0) (hx : FractionalMultiflow tail head s t d x) :
    ∃ w : FiniteProbability (Routing tail head s t),
      w.IsBarycenter (routingLoad tail head d) x ∧
      ∀ p, 0 < w.weight p → ∀ a, |routingLoad tail head d p a - x a| < d 0 := by
  let Y := fun p : Routing tail head s t => routingLoad tail head d p
  obtain ⟨w,hn,hw,hok,hm⟩ := (route_hull_iff_weights Y (Admissible d x) x).mp
    ((route_hull_iff_cost Y (Admissible d x) x).mpr (minimum hg ht hd hs hx))
  refine ⟨⟨w,hn,hw⟩,hm,?_⟩
  intro p hp a
  change 0 < w p at hp
  have hd0 := hd 0
  have hd1 := hd 1
  have ha := hok p hp.ne' a
  have bounds (r) : 0 ≤ Y r a ∧ Y r a ≤ d 0 + d 1 := by
    change 0 ≤ routingLoad tail head d r a ∧ routingLoad tail head d r a ≤ d 0 + d 1
    rcases range (d := d) r a with h|h|h|h <;> rw [h] <;> constructor <;> linarith
  have upper : x a ≤ d 0 + d 1 := by
    calc
      x a = ∑ r, w r * Y r a := (hm a).symm
      _ ≤ ∑ r, w r * (d 0 + d 1) := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (bounds r).2 (hn r)
      _ = _ := by rw [← Finset.sum_mul,hw,one_mul]
  have interior := mean_interior w (fun r => Y r a) _ _ hn hw (hm a) bounds p hp
  change 0 < routingLoad tail head d p a ∧ routingLoad tail head d p a < d 0 + d 1 →
    0 < x a ∧ x a < d 0 + d 1 at interior
  rw [abs_lt]
  simp only [routingLoad,Fin.sum_univ_two] at interior ⊢
  rcases (p 0).flow_eq_zero_or_one a with h|h <;>
    rcases (p 1).flow_eq_zero_or_one a with k|k <;> simp [h,k] at interior ⊢
  · constructor <;> linarith [ha.1 h k,hx.1 a]
  · have hh := interior hd1 hd0
    constructor <;> linarith
  · have hh := interior hd0 hd1
    constructor <;> linarith
  · constructor <;> linarith [ha.2 h k]

end Msverify.TwoCost

namespace Msverify.CostQuestion
open EstablishedBounds TwoCost

/-- Signed costs and simultaneous strict error, for an arbitrary ordering. -/
def Strict (k : ℕ) [NeZero k] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x c : A → ℝ),
    C1.Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    C1.EquationOne u v s t d x → ∃ p : Routing u v s t,
      (∀ a, |routingLoad u v d p a - x a| < C1.largest d) ∧
      cost c (routingLoad u v d p) ≤ cost c x

theorem strict_one : Strict 1 := by
  intro V A fv fa ev ea u v s t d x c hg hi ht hd hx
  have chain : ExternalInputs.PositiveDivisibilityChain d := by
    refine ⟨hd,fun i j _ => ⟨1,?_⟩⟩
    rw [show i = j by omega,Int.cast_one,one_mul]
  obtain ⟨p,hm,he⟩ := morellSkutella4_strict u v ((C1.ranked_iff_acyclic u v).mpr hg)
    ht chain ((C1.equationOne_iff hi ht).mp hx)
  rw [C1.largest_eq_of_sorted (d := d) (fun {i j} _ => by rw [Subsingleton.elim i j])]
  exact select p hm he c

theorem strict_two : Strict 2 := by
  intro V A fv fa ev ea u v s t d x c hg hi ht hd hx
  obtain ⟨σ,hs⟩ := C1.exists_sort d
  have hf := (C1.equationOne_iff hi ht).mp hx
  have hperm : FractionalMultiflow u v s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1, fun a => ?_⟩
    rw [C1.permute_balance,hf.2]
  obtain ⟨w,hm,he⟩ := sorted_mixture ((C1.ranked_iff_acyclic u v).mpr hg)
    (fun i => ht (σ i)) (fun i => hd (σ i)) (hs (by decide : (0 : Fin 2) ≤ 1)) hperm
  obtain ⟨r,hr,hc⟩ := select w hm he c
  obtain ⟨p,hp⟩ := C1.unpermute (d := d) σ r
  refine ⟨p,fun a => ?_,?_⟩
  · rw [hp,C1.sorted_maximum hs]
    exact hr a
  · rw [funext hp]
    exact hc

theorem of_strict {k : ℕ} [NeZero k] (h : Strict k) (both : Bool) : At k both := by
  intro V A fv fa ev ea u v s t d x c hg hi ht hd hx _
  obtain ⟨p,hp,hc⟩ := h V A u v s t d x c hg hi ht hd hx
  refine ⟨p,fun a => ?_,fun _ a => ?_,hc⟩ <;> linarith [abs_lt.mp (hp a)]

theorem one (both : Bool) : At 1 both := of_strict strict_one both
theorem two (both : Bool) : At 2 both := of_strict strict_two both

/-- Explicit weights in the original indexing with the original demands.
    The per-term condition is simultaneous strict discrepancy. -/
def StrictMixture (k : ℕ) [NeZero k] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ),
    C1.Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    C1.EquationOne u v s t d x → ∃ w : FiniteProbability (Routing u v s t),
      w.IsBarycenter (routingLoad u v d) x ∧
      ∀ p, 0 < w.weight p → ∀ a, |routingLoad u v d p a - x a| < C1.largest d

theorem strict_mixture {k : ℕ} [NeZero k] (h : Strict k) : StrictMixture k := by
  intro V A fv fa ev ea u v s t d x hg hi ht hd hx
  let Y := fun p : Routing u v s t => routingLoad u v d p
  let ok := fun p => ∀ a, |Y p a - x a| < C1.largest d
  obtain ⟨w,hn,hw,hok,hm⟩ := (route_hull_iff_weights Y ok x).mp
    ((route_hull_iff_cost Y ok x).mpr (fun c => h V A u v s t d x c hg hi ht hd hx))
  exact ⟨⟨w,hn,hw⟩,hm,fun p hp => hok p hp.ne'⟩

theorem mixture_one : StrictMixture 1 := strict_mixture strict_one
theorem mixture_two : StrictMixture 2 := strict_mixture strict_two

end Msverify.CostQuestion
