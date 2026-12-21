/- Two unweighted paths with heavy lower rows. See BlueRows.md. -/
import Msverify.Shared.SSUF

namespace Msverify.K3.Q2.BlueRows

open Finset

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s t u : V} {D d c : ℝ} {y : A → ℝ} {L : A → ℤ}

def charge (s t u v : V) : ℤ :=
  endpointBalance s t 1 v + endpointBalance s u 1 v

omit [Fintype V] in
private theorem price (hd : d ≤ D) (T : Finset V) :
    d * ((∑ v ∈ T, charge s t u v : ℤ) : ℝ) ≤
    (∑ v ∈ T, (realEndpointBalance s t D v + realEndpointBalance s u d v)) + (D-d) := by
  simp only [charge, endpointBalance, realEndpointBalance, sum_add_distrib,
    sum_sub_distrib, sum_ite_eq', Int.cast_add, Int.cast_sub, Int.cast_ite,
    Int.cast_zero, Int.cast_one]
  split_ifs <;> linarith

omit [DecidableEq A] in
private theorem rank_bound {r : V → ℕ} (hr : ∀ a, r (tail a) < r (head a))
    (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ D)
    (hv : ∀ v, div tail head y v = realEndpointBalance s t D v + realEndpointBalance s u d v)
    (k : ℕ) :
    ∑ e ∈ outCut tail head (univ.filter (fun v => r v < k)), y e ≤ D + d := by
  let U := univ.filter (fun v => r v < k)
  have hi : inCut tail head U = ∅ := by
    ext a
    simp [inCut,U]
    have := hr a
    omega
  have h := crossing_identity tail head y U
  rw [hi, sum_empty, sub_zero] at h
  rw [← h]
  simp only [hv, realEndpointBalance, sum_add_distrib, sum_sub_distrib, sum_ite_eq']
  split_ifs <;> linarith

private theorem bypass {r : V → ℕ} (hr : ∀ a, r (tail a) < r (head a))
    (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ D)
    (hy : ∀ e, 0 ≤ y e)
    (hv : ∀ v, div tail head y v = realEndpointBalance s t D v + realEndpointBalance s u d v)
    {a : A} (ha : D+c < y a) {F : Finset A} (hna : a ∉ F)
    (hf : ∀ e ∈ F, r (tail e) < r (head a) ∧ r (head a) ≤ r (head e)) :
    ∑ e ∈ F, y e < d - c := by
  let U := univ.filter (fun v => r v < r (head a))
  have sub : insert a F ⊆ outCut tail head U := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · simp [outCut,U,hr e]
    · simpa [outCut,U] using hf e he
  have h := (sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => hy e)).trans
    (rank_bound hr hc hcd hd hv (r (head a)))
  rw [sum_insert hna] at h
  linarith

omit [Fintype A] in
private theorem lower_price (hcd : c ≤ d) (hd : d ≤ D)
    (hy : ∀ e, 0 ≤ y e)
    (hl : ∀ e, 0 ≤ L e ∧ L e ≤ 2) (ho : ∀ e, 1 ≤ L e → d ≤ y e)
    (ht : ∀ e, L e = 2 → D+c < y e)
    {F : Finset A} (small : ∀ a ∈ F, ∀ b ∈ F, L a = 2 → L b = 2 → a = b) :
    d * ((∑ e ∈ F, L e : ℤ) : ℝ) ≤ (∑ e ∈ F, y e) + (d-c) := by
  have aux (G : Finset A) (hn : ∀ e ∈ G, L e ≠ 2) :
      d * ((∑ e ∈ G, L e : ℤ) : ℝ) ≤ ∑ e ∈ G, y e := by
    rw [Int.cast_sum, mul_sum]
    refine sum_le_sum fun e he => ?_
    have := hl e
    have := hn e he
    rcases show L e = 0 ∨ L e = 1 by omega with h|h
    · simpa [h] using hy e
    · simpa [h] using ho e h.ge
  by_cases h : ∃ a ∈ F, L a = 2
  · obtain ⟨a,ha,he⟩ := h
    have hb := aux (F.erase a) (by
      intro b hb h
      exact (mem_erase.mp hb).1 (small b (mem_erase.mp hb).2 a ha h he))
    rw [← add_sum_erase F L ha, ← add_sum_erase F y ha, he, Int.cast_add]
    norm_num at hb ⊢
    linarith [ht a he]
  · push Not at h
    linarith [aux F h]

def incoming (tail head : A → V) (S T : Finset V) :=
  (inCut tail head S).filter (fun e => head e ∈ T)

def leaving (tail head : A → V) (S T : Finset V) :=
  (outCut tail head S).filter (fun e => tail e ∈ T)

def internal (tail head : A → V) (S T : Finset V) :=
  (outCut tail head T).filter (fun e => head e ∈ S)

omit [Fintype V] [DecidableEq A] in
private theorem mass {S T : Finset V} (sub : T ⊆ S) (hy : ∀ e, 0 ≤ y e)
    (light : ∀ e ∈ outCut tail head S, y e < d)
    (hleak : ∑ e ∈ internal tail head S T, y e ≤ d-c) :
    (∑ v ∈ T, div tail head y v) + (∑ e ∈ incoming tail head S T, y e) ≤
      d * ((leaving tail head S T).card : ℝ) + (d-c) := by
  have h1 : incoming tail head S T ⊆ inCut tail head T := by
    intro e he
    simp only [incoming, inCut, mem_filter, mem_univ, true_and] at *
    exact ⟨fun h => he.1.1 (sub h),he.2⟩
  have h2 : leaving tail head S T = (outCut tail head T).filter (fun e => head e ∉ S) := by
    ext e
    simp only [leaving, outCut, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.2,fun g => h.1.2 (sub g)⟩,h.1.2⟩,
      fun h => ⟨⟨sub h.1.1,h.2⟩,h.1.1⟩⟩
  have hc : (∑ e ∈ internal tail head S T, y e) + (∑ e ∈ leaving tail head S T, y e) =
      ∑ e ∈ outCut tail head T, y e := by
    rw [h2]
    exact sum_filter_add_sum_filter_not _ _ _
  have hu : (∑ e ∈ leaving tail head S T, y e) ≤ d * ((leaving tail head S T).card : ℝ) := by
    simpa [mul_comm] using sum_le_sum (s := leaving tail head S T)
      (fun e he => (light e (mem_filter.mp he).1).le)
  rw [crossing_identity]
  linarith [sum_le_sum_of_subset_of_nonneg h1 (fun e _ _ => hy e)]

omit [Fintype V] in
private theorem small_cut (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ D) (hD : D < 2*c)
    (hy : ∀ e, 0 ≤ y e)
    (hv : ∀ v, div tail head y v = realEndpointBalance s t D v + realEndpointBalance s u d v)
    (hl : ∀ e, 0 ≤ L e ∧ L e ≤ 2) (ho : ∀ e, 1 ≤ L e → d ≤ y e)
    (ht : ∀ e, L e = 2 → D+c < y e)
    {S T : Finset V} (sub : T ⊆ S) (light : ∀ e ∈ outCut tail head S, y e < d)
    (hleak : ∑ e ∈ internal tail head S T, y e ≤ d-c)
    (small : ∀ a ∈ incoming tail head S T, ∀ b ∈ incoming tail head S T,
      L a = 2 → L b = 2 → a = b) :
    (∑ v ∈ T, charge s t u v) + (∑ e ∈ incoming tail head S T, L e) ≤
      ((leaving tail head S T).card : ℤ) := by
  have hm := mass sub hy light hleak
  simp only [hv] at hm
  by_contra! bad
  have hi : ((leaving tail head S T).card : ℝ) + 1 ≤
      ((∑ v ∈ T, charge s t u v : ℤ) : ℝ) + ((∑ e ∈ incoming tail head S T, L e : ℤ) : ℝ) := by
    exact_mod_cast Int.add_one_le_of_lt bad
  linarith only [mul_le_mul_of_nonneg_left hi (hc.le.trans hcd), hm, hD,
    price (s := s) (t := t) (u := u) hd T, lower_price hcd hd hy hl ho ht small]


def initial (tail head : A → V) (r : V → ℕ) (S T : Finset V) :=
  ∀ e ∈ internal tail head S T, ∀ v ∈ T, r v < r (head e)

private theorem pieces {r : V → ℕ} (hr : ∀ e, r (tail e) < r (head e))
    (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ D)
    (hy : ∀ e, 0 ≤ y e)
    (hv : ∀ v, div tail head y v = realEndpointBalance s t D v + realEndpointBalance s u d v)
    {S T : Finset V} (sub : T ⊆ S) (hleak : ∑ e ∈ internal tail head S T, y e ≤ d-c)
    (init : initial tail head r S T)
    {a b : A} (ha : a ∈ incoming tail head S T) (hb : b ∈ incoming tail head S T)
    (hya : D+c < y a) (hyb : D+c < y b) (hne : a ≠ b) :
    ∃ p : V → Prop, ∃ _inst : DecidablePred p,
      (T.filter p ⊂ T) ∧ (T.filter (fun v => ¬ p v) ⊂ T) ∧
      initial tail head r S (T.filter p) ∧
      initial tail head r S (T.filter (fun v => ¬ p v)) ∧
      (∑ e ∈ internal tail head S (T.filter p), y e ≤ d-c) ∧
      (∑ e ∈ internal tail head S (T.filter (fun v => ¬ p v)), y e ≤ d-c) := by
  have diff : r (head a) ≠ r (head b) := by
    intro eq
    have h := bypass hr hc hcd hd hy hv hya (F := {b}) (by simp [hne]) (by
      intro e he
      obtain rfl := mem_singleton.mp he
      rw [eq]
      exact ⟨hr e,le_rfl⟩)
    rw [sum_singleton] at h
    linarith
  wlog hlt : r (head a) < r (head b) generalizing a b
  · exact this hb ha hyb hya hne.symm diff.symm (by omega)
  let p := fun v => r v < r (head b)
  letI : DecidablePred p := fun v => inferInstanceAs (Decidable (r v < r (head b)))
  have first : ∀ e ∈ internal tail head S (T.filter p),
      r (tail e) < r (head b) ∧ r (head b) ≤ r (head e) := by
    intro e he
    obtain ⟨hg,hs⟩ := mem_filter.mp he
    obtain ⟨ht,hh⟩ := (mem_filter.mp hg).2
    obtain ⟨ht,hf⟩ := mem_filter.mp ht
    refine ⟨hf,le_of_not_gt (fun h => ?_)⟩
    by_cases heT : head e ∈ T
    · exact hh (mem_filter.mpr ⟨heT,h⟩)
    · exact (not_lt_of_ge h.le) (init e
        (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht,heT⟩,hs⟩) _ (mem_filter.mp hb).2)
  have last : internal tail head S (T.filter (fun v => ¬ p v)) ⊆ internal tail head S T := by
    intro e he
    obtain ⟨hg,hs⟩ := mem_filter.mp he
    obtain ⟨ht,hh⟩ := (mem_filter.mp hg).2
    obtain ⟨ht,hf⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht,fun h =>
      hh (mem_filter.mpr ⟨h,fun hp => hf (lt_trans (hr e) hp)⟩)⟩,hs⟩
  refine ⟨p, inferInstance, ⟨filter_subset _ _, ?_⟩, ⟨filter_subset _ _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mp hb).2)).2
  · intro h
    exact (mem_filter.mp (h (mem_filter.mp ha).2)).2 hlt
  · exact fun e he v hv => lt_of_lt_of_le (mem_filter.mp hv).2 (first e he).2
  · exact fun e he v hv => init e (last he) v (mem_filter.mp hv).1
  · apply le_of_lt
    apply bypass hr hc hcd hd hy hv hyb
    · intro h
      have h1 := (mem_filter.mp (mem_filter.mp h).1).2.1
      exact (mem_filter.mp (mem_filter.mp hb).1).2.1 (sub (mem_filter.mp h1).1)
    · exact first
  · exact (sum_le_sum_of_subset_of_nonneg last (fun e _ _ => hy e)).trans hleak

private theorem cut {r : V → ℕ} (hr : ∀ e, r (tail e) < r (head e))
    (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ D) (hD : D < 2*c)
    (hy : ∀ e, 0 ≤ y e)
    (hv : ∀ v, div tail head y v = realEndpointBalance s t D v + realEndpointBalance s u d v)
    (hl : ∀ e, 0 ≤ L e ∧ L e ≤ 2) (ho : ∀ e, 1 ≤ L e → d ≤ y e)
    (ht : ∀ e, L e = 2 → D+c < y e)
    {S : Finset V} (light : ∀ e ∈ outCut tail head S, y e < d) (T : Finset V)
    (sub : T ⊆ S) (init : initial tail head r S T)
    (hleak : ∑ e ∈ internal tail head S T, y e ≤ d-c) :
    (∑ v ∈ T, charge s t u v) + (∑ e ∈ incoming tail head S T, L e) ≤
      ((leaving tail head S T).card : ℤ) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hs : ∀ a ∈ incoming tail head S T, ∀ b ∈ incoming tail head S T,
        L a = 2 → L b = 2 → a = b
    · exact small_cut hc hcd hd hD hy hv hl ho ht sub light hleak hs
    push Not at hs
    obtain ⟨a,ha,b,hb,h1,h2,hne⟩ := hs
    obtain ⟨p,inst,hx,hy',hx1,hy1,hx2,hy2⟩ :=
      pieces hr hc hcd hd hy hv sub hleak init ha hb (ht a h1) (ht b h2) hne
    have h := add_le_add (ih _ hx (hx.1.trans sub) hx1 hx2)
      (ih _ hy' (hy'.1.trans sub) hy1 hy2)
    have eq (W : Finset A) (f : A → V) (g : A → ℤ) :
        (∑ e ∈ W.filter (fun e => f e ∈ T.filter p), g e) +
        (∑ e ∈ W.filter (fun e => f e ∈ T.filter (fun v => ¬ p v)), g e) =
          ∑ e ∈ W.filter (fun e => f e ∈ T), g e := by
      simpa only [filter_filter,mem_filter] using
        sum_filter_add_sum_filter_not (W.filter (fun e => f e ∈ T)) (fun e => p (f e)) g
    have o := eq (outCut tail head S) tail (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at o
    unfold incoming leaving at *
    linarith only [h, eq (inCut tail head S) head L, o, sum_filter_add_sum_filter_not T p (charge s t u)]

theorem round (hr : IsRankedDAG tail head) (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ D) (hD : D < 2*c)
    (hy : ∀ e, 0 ≤ y e)
    (hv : ∀ v, div tail head y v = realEndpointBalance s t D v + realEndpointBalance s u d v)
    (hl : ∀ e, 0 ≤ L e ∧ L e ≤ 2) (ho : ∀ e, 1 ≤ L e → d ≤ y e)
    (ht : ∀ e, L e = 2 → D+c < y e) :
    ∃ N : A → ℤ, (∀ e, L e ≤ N e) ∧ (∀ e, y e < d → N e ≤ 1) ∧
      ∀ v, div tail head N v = endpointBalance s t 1 v + endpointBalance s u 1 v := by
  obtain ⟨r,hr⟩ := hr
  let cap : A → ExtendedUpper := fun e => if y e < d then some 1 else none
  have valid : ExtendedBoundsValid L cap := by
    intro e
    refine ⟨(hl e).1, ?_⟩
    intro z hz
    unfold cap at hz
    split at hz
    · next he =>
        have := mt (ho e) (not_le.mpr he)
        simp at hz
        omega
    · contradiction
  have total : ∑ v, charge s t u v = 0 := by
    simp [charge,endpointBalance,sum_add_distrib,sum_sub_distrib]
  have hh : ExtendedHoffmanCutCondition tail head L cap (charge s t u) := by
    intro S
    by_cases h : ∃ a ∈ outCut tail head S, cap a = none
    · exact Or.inl h
    push Not at h
    right
    have light (e) (he : e ∈ outCut tail head S) : y e < d := by
      by_contra! hge
      exact h e he (if_neg (not_lt.mpr hge))
    have hh : internal tail head S S = ∅ := by ext e; simp [internal,outCut]
    have hi : incoming tail head S S = inCut tail head S :=
      filter_true_of_mem fun e he => (mem_filter.mp he).2.2
    have ho' : leaving tail head S S = outCut tail head S :=
      filter_true_of_mem fun e he => (mem_filter.mp he).2.1
    have hc' := cut hr hc hcd hd hD hy hv hl ho ht light S (Subset.refl _)
      (by simp [initial,hh]) (by rw [hh,sum_empty]; linarith)
    rw [hi, ho'] at hc'
    have heq : (∑ a ∈ outCut tail head S, (cap a).getD 0) = ((outCut tail head S).card : ℤ) := by
      calc
        _ = ∑ _a ∈ outCut tail head S, (1 : ℤ) :=
          sum_congr rfl (fun a ha => by simp [cap, light a ha])
        _ = _ := by simp
    rw [heq]
    omega
  obtain ⟨N,hN,hv'⟩ := extendedBoundedTransshipment_of_cut tail head valid total hh
  exact ⟨N,fun e => (hN e).1,fun e he => (hN e).2 1 (if_pos he),hv'⟩


end Msverify.K3.Q2.BlueRows
