/- Morell–Skutella Corollary 4, p. 489. The peeling step preserves a
local upper witness for each used arc. See Corollary.md. -/
import Msverify.ExternalInputs.Chain

namespace Msverify
open ExternalInputs

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

namespace LocalChain
open Chain

def LocalBound {n : ℕ} {s : V} {t : Fin (n+1) → V}
    (m : Fin (n+1) → ℤ) (f : A → ℤ) (r : Routing tail head s t) (a : A) : Prop :=
  |intRoutingLoad tail head m r a - f a| ≤ m 0 - 1 ∧
  ((∃ i, (r i).flow a = 1) → ∃ i, (r i).flow a = 1 ∧
    intRoutingLoad tail head m r a - f a ≤ m i - 1)

def Mixture {n : ℕ} {s : V} (t : Fin (n+1) → V)
    (m : Fin (n+1) → ℤ) (f : A → ℤ) : Prop :=
  ∃ p : FiniteProbability (Routing tail head s t),
    p.IsBarycenter (fun r a => (intRoutingLoad tail head m r a : ℝ)) (fun a => (f a : ℝ)) ∧
    ∀ r, 0 < p.weight r → ∀ a, LocalBound tail head m f r a

omit [Fintype V] [DecidableEq V] in
theorem append
    {n : ℕ} {s : V} {terminal : Fin (n + 2) → V}
    {demand : Fin (n + 2) → ℤ} {flow : A → ℤ}
    (hlast : demand (Fin.last (n + 1)) = 1)
    (p : DirectedPath tail head s (terminal (Fin.last (n + 1))))
    (hf : ∀ a, 0 ≤ subtractPath tail head flow p a)
    (hres : Mixture tail head (s := s)
      (fun i : Fin (n + 1) => terminal i.castSucc)
      (fun i : Fin (n + 1) => demand i.castSucc)
      (subtractPath tail head flow p)) :
    Mixture tail head (s := s) terminal demand flow := by
  classical
  obtain ⟨P, hbary, herr⟩ := hres
  let ext := extendLastRouting tail head (terminal := terminal) p
  refine ⟨P.map ext, ?_, ?_⟩
  · intro a
    rw [FiniteProbability.expectation_map]
    simp only [ext, intRoutingLoad_extendLast, hlast, one_mul, Int.cast_add]
    rw [FiniteProbability.expectation_add_const, hbary a]
    simp [subtractPath]
  · intro r hr a
    obtain ⟨u, rfl, hu⟩ := P.exists_positive_of_map_weight_pos ext hr
    obtain ⟨h, hlocal⟩ := herr u hu a
    have he : intRoutingLoad tail head demand (ext u) a - flow a =
        intRoutingLoad tail head (fun i => demand (Fin.castSucc i)) u a -
          subtractPath tail head flow p a := by
      dsimp only [ext]
      rw [intRoutingLoad_extendLast, hlast, one_mul, subtractPath]
      ring
    unfold LocalBound
    rw [he]
    refine ⟨h, fun hused => ?_⟩
    by_cases hs : ∃ i, (u i).flow a = 1
    · obtain ⟨i, hi, hu'⟩ := hlocal hs
      exact ⟨i.castSucc, by simpa [ext, extendLastRouting] using hi, hu'⟩
    · have hzero : intRoutingLoad tail head (fun i => demand (Fin.castSucc i)) u a = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [((u i).flow_eq_zero_or_one a).resolve_right (fun e => hs ⟨i,e⟩), mul_zero]
      obtain ⟨j,hj⟩ := hused
      refine ⟨j,hj,?_⟩
      have hjlast : j = Fin.last (n+1) := by
        revert hj
        refine Fin.lastCases (fun _ => rfl) (fun i h => ?_) j
        exact (hs ⟨i, by simpa [ext, extendLastRouting] using h⟩).elim
      rw [hjlast, hlast, hzero]
      linarith [hf a]

theorem regrid
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℤ} {residual : A → ℤ} {q : ℤ}
    (hq : 0 < q) (hdiv : ∀ i, q ∣ demand i)
    (hres : IntegralMultiflow tail head s terminal demand residual)
    (ih : ∀ g, IntegralMultiflow tail head s terminal (quotientDemand demand q) g →
      Mixture tail head (s := s) terminal
        (quotientDemand demand q) g) :
    Mixture tail head (s := s) terminal demand residual := by
  classical
  let f := fun a => (residual a : ℝ) / (q : ℝ)
  let bal := intMultiflowBalance s terminal (quotientDemand demand q)
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : ∀ a, 0 ≤ f a := fun a =>
    div_nonneg (by exact_mod_cast hres.1 a) hqReal.le
  have hbal : ∀ v, div tail head f v = (bal v : ℝ) := by
    intro v
    dsimp only [f, bal]
    rw [div_cast_div tail head residual hq.ne', hres.2,
      ← q_mul_intMultiflowBalance s terminal hdiv v, Int.cast_mul]
    field_simp
  obtain ⟨P, hP⟩ := floorCeilFlow_convex_decomposition tail head hf hbal
    (intMultiflowBalance_sum _ _ _)
  have hinner : ∀ g : IntegralBoxFlow tail head (fun a => ⌊f a⌋) (fun a => ⌈f a⌉) bal,
      Mixture tail head (s := s) terminal (quotientDemand demand q)
        g.value :=
    fun g => ih g.value (box_multiflow tail head hf g)
  unfold Mixture at hinner
  choose K hK hErr using hinner
  refine ⟨P.bind K, ?_, ?_⟩
  · intro a
    rw [FiniteProbability.expectation_bind]
    simp only [← q_mul_intRoutingLoad tail head hdiv, Int.cast_mul,
      FiniteProbability.expectation_const_mul]
    have hb : ∀ g, (K g).expectation
        (fun r => (intRoutingLoad tail head (quotientDemand demand q) r a : ℝ)) =
        (g.value a : ℝ) := fun g => hK g a
    simp_rw [hb]
    rw [hP a]
    dsimp only [f]
    field_simp
  · intro r hr a
    obtain ⟨g, _, hrg⟩ := P.exists_positive_of_bind_weight_pos K hr
    have hround := scaled_floorCeil_error tail head (residual := residual) hq g a
    have hscaled := mul_le_mul_of_nonneg_left (hErr g r hrg a).1 hq.le
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, mul_sub, q_mul_intRoutingLoad tail head hdiv,
      mul_sub, q_mul_quotientDemand hdiv 0, mul_one] at hscaled
    have tri := abs_sub_le (intRoutingLoad tail head demand r a) (q * g.value a) (residual a)
    refine ⟨by omega, fun hu => ?_⟩
    obtain ⟨i, hi, he⟩ := (hErr g r hrg a).2 hu
    have hm := mul_le_mul_of_nonneg_left he hq.le
    rw [mul_sub, q_mul_intRoutingLoad tail head hdiv, mul_sub,
      q_mul_quotientDemand hdiv i, mul_one] at hm
    have hupper := (abs_le.mp hround).2
    exact ⟨i, hi, by omega⟩

theorem normalized
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℤ} {flow : A → ℤ}
    (hdag : IsRankedDAG tail head)
    (hterminal : ∀ i, terminal i ≠ s)
    (hchain : PositiveIntDivisibilityChain demand)
    (hlast : demand (Fin.last n) = 1)
    (hf : IntegralMultiflow tail head s terminal demand flow) :
    Mixture tail head (s := s) terminal demand flow := by
  induction n generalizing flow with
  | zero =>
    obtain ⟨P, hm, h⟩ := Chain.singleton tail head hdag hterminal hchain hlast hf
    refine ⟨P, hm, fun r hr a => ⟨h r hr a, fun hu => ?_⟩⟩
    obtain ⟨i, hi⟩ := hu
    have he : i = 0 := by omega
    exact ⟨i, hi, by rw [he]; exact (abs_le.mp (h r hr a)).2⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := exists_positive_directedPath tail head hdag
      hchain.1 hterminal hf (Fin.last (n+1))
    have hres := peel_last_unit tail head hf hlast p hp
    have hq := hchain.positive (Fin.last n).castSucc
    have hdiv := secondLast_divides_init hchain
    apply append tail head hlast p hres.1
    apply regrid tail head hq hdiv hres
    intro g hg
    exact ih (fun i => hterminal i.castSucc)
      (quotient_chain (init_chain hchain) hq hdiv) (quotient_self_eq_one hq) hg

end LocalChain

theorem morellSkutellaCorollary4
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℝ} {x : A → ℝ}
    (hdag : IsRankedDAG tail head)
    (hterminal : ∀ i, terminal i ≠ s)
    (hchain : PositiveDivisibilityChain demand)
    (hx : FractionalMultiflow tail head s terminal demand x) :
    ∃ p : FiniteProbability (Routing tail head s terminal),
      p.IsBarycenter (fun r a => routingLoad tail head demand r a) x ∧
      ∀ r, 0 < p.weight r →
        ∀ a, |routingLoad tail head demand r a - x a| < demand 0 ∧
          ((∃ i, (r i).flow a = 1) → ∃ i, (r i).flow a = 1 ∧
            routingLoad tail head demand r a - x a < demand i) := by
  classical
  let c := demand (Fin.last n)
  have hc : 0 < c := hchain.1 _
  obtain ⟨m, hm, hone, hd⟩ := Chain.grid hchain
  let f := fun a => x a / c
  have hf : ∀ a, 0 ≤ f a := fun a => div_nonneg (hx.1 a) hc.le
  have hdiv := Chain.scaled_div tail head hc hd hx
  obtain ⟨P, hP⟩ := floorCeilFlow_convex_decomposition tail head hf hdiv
    (intMultiflowBalance_sum _ _ _)
  have hinner : ∀ g : IntegralBoxFlow tail head (fun a => ⌊f a⌋) (fun a => ⌈f a⌉)
        (intMultiflowBalance s terminal m),
      LocalChain.Mixture tail head (s := s) terminal m g.value :=
    fun g => LocalChain.normalized tail head hdag hterminal hm hone (Chain.box_multiflow tail head hf g)
  unfold LocalChain.Mixture at hinner
  choose K hK hErr using hinner
  refine ⟨P.bind K, ?_, ?_⟩
  · intro a
    rw [FiniteProbability.expectation_bind]
    simp only [Chain.scale_load tail head hd, FiniteProbability.expectation_const_mul]
    have hb : ∀ g, (K g).expectation (fun r => (intRoutingLoad tail head m r a : ℝ)) =
        (g.value a : ℝ) := fun g => hK g a
    simp_rw [hb]
    rw [hP a]
    change c * (x a / c) = x a
    field_simp
  · intro r hr a
    obtain ⟨g, _, hrg⟩ := P.exists_positive_of_bind_weight_pos K hr
    have hround := IntegralBoxFlow.floorCeil_error_lt_one tail head g a
    have hi : |(intRoutingLoad tail head m r a : ℝ) - (g.value a : ℝ)| ≤ (m 0 : ℝ) - 1 := by
      exact_mod_cast (hErr g r hrg a).1
    have hs : |(intRoutingLoad tail head m r a : ℝ) - f a| < (m 0 : ℝ) := by
      have tri := abs_sub_le (intRoutingLoad tail head m r a : ℝ) (g.value a : ℝ) (f a)
      linarith
    have heq : c * f a = x a := by
      dsimp only [f]
      field_simp
    refine ⟨?_, fun hu => ?_⟩
    · rw [Chain.scale_load tail head hd, hd 0, ← heq, ← mul_sub, abs_mul, abs_of_pos hc]
      exact mul_lt_mul_of_pos_left hs hc
    · obtain ⟨i, hi, he⟩ := (hErr g r hrg a).2 hu
      refine ⟨i, hi, ?_⟩
      have hi' : (intRoutingLoad tail head m r a : ℝ) - (g.value a : ℝ) ≤ (m i : ℝ) - 1 := by
        exact_mod_cast he
      rw [Chain.scale_load tail head hd, hd i, ← heq, ← mul_sub]
      apply mul_lt_mul_of_pos_left _ hc
      linarith [(abs_lt.mp hround).2]

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- Any nonnegative upper bound on the users works, including zero for no users. -/
theorem LocalChain.arc_bound
    {n : ℕ} {s : V} {t : Fin (n+1) → V} {d : Fin (n+1) → ℝ}
    (r : Routing tail head s t) (a : A) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (huser : ∀ i, (r i).flow a = 1 → d i ≤ b)
    (h : (∃ i, (r i).flow a = 1) → ∃ i, (r i).flow a = 1 ∧
      routingLoad tail head d r a - x < d i) :
    routingLoad tail head d r a - x ≤ b := by
  by_cases hu : ∃ i, (r i).flow a = 1
  · obtain ⟨i,hi,he⟩ := h hu
    exact he.le.trans (huser i hi)
  · have hz : routingLoad tail head d r a = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [((r i).flow_eq_zero_or_one a).resolve_right (fun e => hu ⟨i,e⟩)]
    rw [hz]
    linarith

end Msverify
