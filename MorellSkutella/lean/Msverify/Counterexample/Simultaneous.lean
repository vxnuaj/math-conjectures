/- The simultaneous transshipment question in Debgupta–Morell–Skutella,
ICALP 2026, Conjecture 12. -/
import Msverify.Counterexample.Question
import Msverify.ExternalInputs.Confluent.Transshipment
import Msverify.Foundations.RealTransshipment

namespace Msverify.Confluent

/-- The existence requirement, with D the attained maximum sink demand. -/
def Simultaneous : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (b : V → ℝ) (x : A → ℝ) (D : ℝ),
    IsRankedDAG u v → (∑ w, b w) = 0 → (∀ a, 0 ≤ x a) →
    (∀ w, div u v x w = b w) → 0 < D →
    (∀ w, b w < 0 → -b w ≤ D) → (∃ w, b w < 0 ∧ -b w = D) →
    ∃ y, Unsplittable u v b y ∧ ∀ e, x e - D ≤ y e ∧ y e ≤ x e + D

variable {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {n : ℕ} [NeZero n] {t : Fin n → V} {d : Fin n → ℝ}
  {x y : A → ℝ}

omit [DecidableEq A] in
theorem signs (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d x) :
    (∀ w, 0 < div u v x w → w = s) ∧
    (∀ w, div u v x w < 0 → ∃ i, w = t i) := by
  have hs : 0 < div u v x s := by
    have h := Finset.sum_pos (s := Finset.univ) (fun i _ => hd i) Finset.univ_nonempty
    linarith [hx.2.2.1]
  constructor
  · intro w hw
    by_contra h
    by_cases e : ∃ i, w = t i
    · obtain ⟨i,rfl⟩ := e
      linarith [hx.2.1 i, hd i]
    linarith [hx.2.2.2 w h (not_exists.mp e)]
  intro w hw
  by_contra h
  have hn : w ≠ s := by rintro rfl; linarith
  linarith [hx.2.2.2 w hn (not_exists.mp h)]

theorem to_routing (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d x)
    (hy : Unsplittable u v (div u v x) y) :
    ∃ p : Routing u v s t, routingLoad u v d p = y := by
  classical
  obtain ⟨hs,hn⟩ := signs hd hx
  obtain ⟨_,hb,J,fj,S,T,p,q,hq,hpair,he⟩ := hy
  have es : S = fun _ => s := funext fun j => hs _ (hq j).1
  subst S
  have inj : Function.Injective T := by
    intro a b e
    exact hpair (Prod.ext rfl e)
  have law (i) : ∑ j, (if t i = T j then q j else 0) = d i := by
    have eq : routingLoad u v q p = y := funext fun a => (he a).symm
    have z := div_routingLoad u v q p (t i)
    rw [eq, hb] at z
    simp only [multiflowBalance,realEndpointBalance,if_neg (ht i),zero_sub,Finset.sum_neg_distrib] at z
    linarith [hx.2.1 i]
  have covers (i) : ∃ j, t i = T j := by
    by_contra h
    have z := law i
    simp only [if_neg (not_exists.mp h _),Finset.sum_const_zero] at z
    exact (hd i).ne z
  choose f hf using covers
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact hi (by rw [hf a,h,hf b])
    intro j
    obtain ⟨i,h⟩ := hn _ (hq j).2.1
    exact ⟨i,inj ((hf i).symm.trans h.symm)⟩
  have amount (i) : d i = q (f i) := by
    rw [← law i, Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _), if_pos (hf i)]
    exact fun j _ hj => if_neg fun h => hj (inj (h.symm.trans (hf i)))
  have get (i) : ∃ r : DirectedPath u v s (t i), r.flow = (p (f i)).flow := by
    rw [hf i]
    exact ⟨_,rfl⟩
  choose r hr using get
  refine ⟨r,funext fun a => ?_⟩
  rw [he,← Equiv.sum_comp (Equiv.ofBijective f bij) (fun j => q j * (p j).flow a)]
  exact Finset.sum_congr rfl fun i _ => by rw [hr,amount]; rfl

theorem implies_one (H : Simultaneous) : C1.ConjectureOne := by
  intro k V A fv fa ev ea u v s t d x hg hi ht hd hx
  obtain ⟨m,_,hm⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty d
  have eq : C1.largest d = d m := hm
  have hg' := (C1.ranked_iff_acyclic u v).mpr hg
  have hD : 0 < C1.largest d := eq.symm ▸ hd m
  have cap (w) (hw : div u v x w < 0) : -div u v x w ≤ C1.largest d := by
    obtain ⟨i,rfl⟩ := (signs hd hx).2 w hw
    rw [hx.2.1 i]
    exact Finset.le_sup' d (Finset.mem_univ i)
  have att : div u v x (t m) < 0 := by linarith [hd m,hx.2.1 m]
  obtain ⟨y,hy,hel⟩ := H V A u v (div u v x) x _ hg' (RealTransshipment.sum_div_zero u v x)
    hx.1 (fun _ => rfl) hD cap ⟨t m,att,(hx.2.1 m).trans eq.symm⟩
  obtain ⟨p,rfl⟩ := to_routing hi ht hd hx hy
  exact ⟨p,hel⟩

theorem not_simultaneous : ¬ Simultaneous :=
  fun h => BLRT.refutation (implies_one h)

end Msverify.Confluent
