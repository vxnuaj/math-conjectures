/- Weak finite constraints pass to the limit as the third prescribed mass
increases. The path tuple may depend on the prescribed mass. -/
import Msverify.K3.Independent.Amplify

namespace Msverify.K3.Amplify
open Filter Topology

variable {D b c : ℝ} {support : Bool}

/-- For weak tests the upper endpoint of the successful masses is included
when positive and finite. The cofinality hypothesis uses a left limit. -/
theorem limit (hD : 0 < D) (hc : 0 < c)
    (solve : ∀ δ : ℝ, 0 < δ →
      ∃ y, 0 < y ∧ c-δ < y ∧ y < c ∧ Claim false support D b y) :
    Claim false support D b c := by
  intro V A fv fa ev ea u v s t x dag inj sep hx
  have pos (i : Fin 3) : 0 ≤ weights D c i := by fin_cases i <;> simp [weights] <;> positivity
  obtain ⟨g,hg,he⟩ := hx.exists_pathDecomposition u v dag sep pos
  let z (y : ℝ) : Fin 3 → A → ℝ := ![g 0,g 1,fun a => y/c * g 2 a]
  let w (y : ℝ) (a : A) := ∑ i, z y i a
  have cont (a : A) : Continuous (fun y => w y a) := by
    simp [w,z,Fin.sum_univ_three]
    fun_prop
  have old (a : A) : w c a = x a := by
    rw [← he a]
    simp [w,z,Fin.sum_univ_three,div_self hc.ne']
  obtain ⟨δ,hδ,hfit⟩ := Metric.eventually_nhds_iff.mp (finite_change w cont D b c)
  obtain ⟨y,hy,hl,hr,h⟩ := solve δ hδ
  have dy : dist y c < δ := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  have base i := (hg i).realSTFlow u v
  have good : FractionalMultiflow u v s t (weights D y) (w y) := by
    apply realSTFlow_sum u v
    intro i
    fin_cases i
    · exact base 0
    · exact base 1
    · have h' := (base 2).scale u v (z := y/c) (by positivity)
      change RealSTFlow u v s (t 2) (y/c*c) _ at h'
      rw [div_mul_cancel₀ _ hc.ne'] at h'
      exact h'
  obtain ⟨R,hR⟩ := h _ _ u v s t (w y) dag inj sep good
  refine ⟨R,fun a => ?_⟩
  have hzero : x a = 0 → w y a = 0 := by
    intro heq
    have h' := he a
    rw [heq,Fin.sum_univ_three] at h'
    have h0 := (base 0).1 a
    have h1 := (base 1).1 a
    have h2 := (base 2).1 a
    have h2' : g 2 a = 0 := by linarith
    simp [w,z,Fin.sum_univ_three,h2']
    linarith
  refine ⟨?_,by simp,fun hs hz => (hR a).2.2 hs (hzero hz)⟩
  obtain ⟨f,hf⟩ := realized (D := D) (b := b) R a
  rw [← old a,hf]
  exact hfit dy a f (by rw [← hf]; exact (hR a).1)

/-- A weak claim at c is equivalent to all strictly smaller positive
reference masses, with both routed weights held fixed. -/
theorem iff_smaller (hD : 0 < D) (hc : 0 < c) :
    Claim false support D b c ↔ ∀ y, 0 < y → y < c → Claim false support D b y := by
  constructor
  · exact fun h _ hy hyc => downward hD hy hyc.le h
  intro h
  apply limit hD hc
  intro δ hδ
  obtain ⟨y,hy,hc'⟩ := exists_between (show max 0 (c-δ) < c by exact max_lt hc (by linarith))
  exact ⟨y,(max_lt_iff.mp hy).1,(max_lt_iff.mp hy).2,hc',h _ (max_lt_iff.mp hy).1 hc'⟩

theorem necessary (solve : C1.ThreeDemands) (hb : 0 < b) (h : b ≤ D) :
    Claim false false D b b := by
  intro V A fv fa ev ea u v s t x dag inj sep hx
  have order : Antitone (weights D b) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i <;> simp [weights,h]
  have pos (i : Fin 3) : 0 < weights D b i := by fin_cases i <;> simp [weights] <;> linarith
  obtain ⟨R,hR⟩ := solve _ _ u v s t (weights D b) x
    ((C1.ranked_iff_acyclic _ _).mp dag) inj sep pos ((C1.equationOne_iff inj sep).mpr hx)
  refine ⟨R,fun a => ⟨?_,by simp,by simp⟩⟩
  have h' := hR a
  rw [C1.largest_eq_of_sorted order] at h'
  change x a - D ≤ _ ∧ _ ≤ x a + D at h'
  rw [abs_le]
  constructor <;> linarith

/-- The original unrestricted cost-free question, with a strictly smaller
reference mass at the third destination on the right-hand side. -/
theorem equivalent :
    C1.ThreeDemands ↔
      ∀ D b c : ℝ, 0 < c → c < b → b ≤ D → Claim false false D b c := by
  constructor
  · intro solve D b c hc hcb hb
    exact downward (hc.trans_le (hcb.le.trans hb)) hc hcb.le
      (necessary solve (hc.trans hcb) hb)
  intro solve
  apply EqualTop.iff_tied.mpr
  intro V A fv fa ev ea u v I X ht _ he
  have h := (iff_smaller (b := I.d3) I.d2_pos I.d3_pos).mpr
    (fun c hc hcb => solve _ _ c hc hcb I.d3_le_d2)
  have hw : weights I.d2 I.d3 = I.demand := by
    funext i
    fin_cases i
    · exact he.symm
    · rfl
    · rfl
  obtain ⟨R,hR⟩ := h _ _ u v I.source I.terminal X.aggregate I.dag ht I.terminal_ne_source
    (by rw [hw]; exact X.isFractional u v)
  refine ⟨R,fun a => ?_⟩
  have hv := (hR a).1
  rw [hw] at hv
  rw [he]
  exact hv

/-- A reachable third destination may carry zero prescribed mass for a
necessary weak test. The conclusion does not prescribe positive support. -/
theorem zero {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ}
    (hD : 0 < D) (hc : 0 < c) (solve : Claim false false D b c)
    (dag : IsRankedDAG u v) (inj : Function.Injective t) (sep : ∀ i, t i ≠ s)
    (hx : FractionalMultiflow u v s t (weights D 0) x)
    (P : DirectedPath u v s (t 2)) :
    ∃ R : Routing u v s t, ∀ a, |routingLoad u v (weights D b) R a - x a| ≤ D := by
  let w (y : ℝ) (a : A) := x a + y * (P.flow a : ℝ)
  have cont (a : A) : Continuous (fun y => w y a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  obtain ⟨δ,hδ,hfit⟩ := Metric.eventually_nhds_iff.mp (finite_change w cont D b 0)
  obtain ⟨y,hy,yr⟩ := exists_between (lt_min hδ hc)
  have dy : dist y 0 < δ := by simpa [Real.dist_eq,abs_of_pos hy] using (lt_min_iff.mp yr).1
  have good : FractionalMultiflow u v s t (weights D y) (w y) := by
    refine ⟨fun a => add_nonneg (hx.1 a) (mul_nonneg hy.le (by exact_mod_cast P.flow_nonneg a)),?_⟩
    intro a
    have eq : div u v (w y) a =
        div u v x a + div u v (fun e => y * (P.flow e : ℝ)) a := by
      simp only [div,w,Finset.sum_add_distrib]
      ring
    rw [eq,hx.2,DirectedPath.real_div_smul]
    by_cases he : a = s <;> simp [multiflowBalance,Fin.sum_univ_three,weights,realEndpointBalance,he] <;> ring
  obtain ⟨R,hR⟩ := downward hD hy (lt_min_iff.mp yr).2.le solve _ _ u v s t (w y) dag inj sep good
  refine ⟨R,fun a => ?_⟩
  obtain ⟨f,hf⟩ := realized (D := D) (b := b) R a
  rw [hf]
  simpa [w] using hfit dy a f (by rw [← hf]; exact (hR a).1)

end Msverify.K3.Amplify
