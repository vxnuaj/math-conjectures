/- Unbundling two arcs of the same orientation in a supported routing. -/
import Msverify.K3.Live.Omit

namespace Msverify.Parallel

open Finset K3.Omit

variable {I V A : Type*} [Fintype I] [Fintype V] [Fintype A]
  [DecidableEq V] [DecidableEq A] {tail head : A → V} {s t : V} {a b : A}
  {D X Y : ℝ}

theorem partition [DecidableEq I] (p : I → ℝ) (hD : 0 ≤ D) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ D) (h : |(∑ i, p i) - (X+Y)| ≤ D) :
    ∃ T : Finset I, |(∑ i ∈ T, p i) - X| ≤ D ∧ |(∑ i ∈ Tᶜ, p i) - Y| ≤ D := by
  classical
  let Z := ∑ i, p i
  have he := abs_le.mp h
  change -D ≤ Z-(X+Y) ∧ Z-(X+Y) ≤ D at he
  let L := max (X-D) (Z-Y-D)
  let F := (univ : Finset I).powerset.filter fun T => L ≤ ∑ i ∈ T, p i
  have hm : univ ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),show L ≤ Z from
      max_le (by linarith) (by linarith)⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image F Finset.card ⟨_,hm⟩
  have hl := (mem_filter.mp ht).2
  change max (X-D) (Z-Y-D) ≤ ∑ i ∈ T, p i at hl
  rw [max_le_iff] at hl
  have hz : (∑ i ∈ T, p i) + (∑ i ∈ Tᶜ, p i) = Z := sum_add_sum_compl T p
  have hu : (∑ i ∈ T, p i) ≤ X+D ∧ (∑ i ∈ T, p i) ≤ Z-Y+D := by
    rcases T.eq_empty_or_nonempty with ht|⟨i,hi⟩
    · rw [ht,sum_empty]
      constructor <;> linarith
    have hn : (∑ j ∈ T.erase i, p j) < L := by
      by_contra! hh
      exact (card_erase_lt_of_mem hi).not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr (subset_univ _),hh⟩))
    have hi' := sum_erase_add _ p hi
    rcases lt_max_iff.mp hn with hn|hn <;> constructor <;> linarith [(hp i).2]
  exact ⟨T,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

omit [Fintype V] in
theorem balance {M : Type*} [AddCommGroup M] (x y : A → M)
    (hne : a ≠ b) (ht : tail a = tail b) (hh : head a = head b)
    (hs : x a + x b = y a + y b) (h : ∀ e, e ≠ a → e ≠ b → x e = y e) (v : V) :
    div tail head x v = div tail head y v := by
  have part (f : A → V) (hf : f a = f b) :
      (∑ e ∈ univ.filter (fun e => f e = v), x e) =
        ∑ e ∈ univ.filter (fun e => f e = v), y e := by
    rw [sum_filter,sum_filter,← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase _ (fun e => if f e = v then y e else 0) (mem_univ a)]
    have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
    rw [← add_sum_erase _ _ hb,
      ← add_sum_erase _ (fun e => if f e = v then y e else 0) hb,← add_assoc,← add_assoc,hf]
    congr 1
    · split <;> simp [hs]
    refine sum_congr rfl fun e he => ?_
    rw [h e (mem_erase.mp (mem_erase.mp he).2).1 (mem_erase.mp he).1]
  exact congrArg₂ (· - ·) (part tail ht) (part head hh)

theorem move (hg : IsRankedDAG tail head) (hn : t ≠ s)
    (hne : a ≠ b) (ht : tail a = tail b) (hh : head a = head b)
    (p : DirectedPath tail head s t) (hb : p.flow b = 0) (keep : Prop) [Decidable keep] :
    ∃ q : DirectedPath tail head s t,
      q.flow a = (if keep then p.flow a else 0) ∧
      q.flow b = (if keep then 0 else p.flow a) ∧
      ∀ e, e ≠ a → e ≠ b → q.flow e = p.flow e := by
  by_cases hk : keep
  · exact ⟨p,by simp [hk],by simp [hk,hb],fun _ _ _ => rfl⟩
  let y e := if e = a then (0:ℤ) else if e = b then p.flow a else p.flow e
  have he (e) (ha : e ≠ a) (hb : e ≠ b) : y e = p.flow e := by simp [y,ha,hb]
  have hd (v) : div tail head y v = endpointBalance s t 1 v := by
    rw [balance y p.flow hne ht hh (by simp [y,hne.symm,hb]) he,p.div_flow]
  have nn (e) : 0 ≤ y e := by unfold y; split_ifs <;> first | exact le_rfl | exact p.flow_nonneg _
  obtain ⟨q,hq⟩ := exists_directedPath_eq_integerUnitFlow tail head hn hg y nn hd
  exact ⟨q,by rw [← hq]; simp [y,hk],by rw [← hq]; simp [y,hk,hne.symm],
    fun e ha hb => (hq e).symm.trans (he e ha hb)⟩


variable {r : I → V} {d : I → ℝ} {x : A → ℝ}

def Solves (tail head : A → V) (s : V) (r : I → V) (d : I → ℝ) (D : ℝ) (x : A → ℝ) :=
  ∃ p : Routing tail head s r, (∀ i, Supported x (p i)) ∧
    ∀ e, |routingLoad tail head d p e - x e| ≤ D

noncomputable def bundle (x : A → ℝ) (a b e : A) :=
  if e = a then x a + x b else if e = b then 0 else x e

theorem lift_pair (hg : IsRankedDAG tail head) (hn : ∀ i, r i ≠ s)
    (hne : a ≠ b) (ht : tail a = tail b) (hh : head a = head b)
    (ha : 0 < x a) (hb : 0 < x b)
    (hD : 0 ≤ D) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (h : Solves tail head s r d D (bundle x a b)) : Solves tail head s r d D x := by
  classical
  obtain ⟨p,hp,he⟩ := h
  have h0 (i) : (p i).flow b = 0 := by
    apply ((p i).flow_eq_zero_or_one b).resolve_right
    intro hin
    simpa [bundle,hne.symm] using hp i b hin
  let w (i) := d i * ((p i).flow a : ℝ)
  have hw (i) : 0 ≤ w i ∧ w i ≤ D := by
    rcases (p i).flow_eq_zero_or_one a with hi|hi
    · simp [w,hi,hD]
    simpa [w,hi] using hd i
  have hsum : |(∑ i, w i) - (x a+x b)| ≤ D := by
    simpa only [bundle,if_true,w,routingLoad] using he a
  obtain ⟨T,h1,h2⟩ := partition w hD ha.le hb.le hw hsum
  choose q hqa hqb hqo using fun i => move hg (hn i) hne ht hh (p i) (h0 i) (i ∈ T)
  refine ⟨q,fun i e h1 => ?_,fun e => ?_⟩
  · by_cases h : e = a
    · rwa [h]
    by_cases h' : e = b
    · rwa [h']
    simpa [bundle,h,h'] using hp i e ((hqo i e h h').symm.trans h1)
  by_cases h : e = a
  · rw [h,routingLoad]
    simp_rw [hqa]
    simpa [mul_ite,w,sum_filter] using h1
  by_cases h' : e = b
  · rw [h',routingLoad]
    simp_rw [hqb]
    have ct : Tᶜ = univ.filter fun i => i ∉ T := by ext i; simp
    rw [ct,sum_filter] at h2
    simpa [mul_ite,w,ite_not] using h2
  simpa [bundle,h,h',routingLoad,fun i => hqo i e h h'] using he e


def Simple (tail head : A → V) (x : A → ℝ) :=
  ∀ a b, 0 < x a → 0 < x b → tail a = tail b → head a = head b → a = b

/-- It suffices to solve supported inputs with at most one positive arc in
each directed parallel class. The vertex set and all divergences are fixed. -/
theorem reduce (hg : IsRankedDAG tail head) (hn : ∀ i, r i ≠ s)
    (hD : 0 ≤ D) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ D) (hx : ∀ e, 0 ≤ x e)
    (solve : ∀ y : A → ℝ, (∀ e, 0 ≤ y e) → (∀ v, div tail head y v = div tail head x v) →
      (∀ e, 0 < y e → 0 < x e) → Simple tail head y → Solves tail head s r d D y) :
    Solves tail head s r d D x := by
  classical
  let supp (z : A → ℝ) := univ.filter fun e => 0 < z e
  suffices ∀ n : ℕ, ∀ z : A → ℝ, (supp z).card ≤ n → (∀ e, 0 ≤ z e) →
      (∀ v, div tail head z v = div tail head x v) → (∀ e, 0 < z e → 0 < x e) →
      Solves tail head s r d D z from
    this _ x le_rfl hx (fun _ => rfl) (fun _ he => he)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hc hz hv hs
    by_cases h : Simple tail head z
    · exact solve z hz hv hs h
    unfold Simple at h
    push Not at h
    obtain ⟨a,b,ha,hb,ht,hh,hne⟩ := h
    apply lift_pair hg hn hne ht hh ha hb hD hd
    have same (e) (h1 : e ≠ a) (h2 : e ≠ b) : bundle z a b e = z e := by simp [bundle,h1,h2]
    have sub (e) (he : 0 < bundle z a b e) : 0 < z e := by
      by_cases h1 : e = a
      · rwa [h1]
      by_cases h2 : e = b
      · rwa [h2]
      rwa [same e h1 h2] at he
    have hl : (supp (bundle z a b)).card < n := by
      refine lt_of_lt_of_le (card_lt_card ?_) hc
      constructor
      · exact fun e he => mem_filter.mpr ⟨mem_univ _,sub e (mem_filter.mp he).2⟩
      intro hsub
      have := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ b,hb⟩))).2
      simp [bundle,hne.symm] at this
    apply ih _ hl _ le_rfl _ _ (fun e he => hs e (sub e he))
    · intro e
      unfold bundle
      split_ifs <;> first | exact le_rfl | exact hz e | linarith
    intro v
    exact (balance (bundle z a b) z hne ht hh (by simp [bundle,hne.symm]) same v).trans (hv v)

end Msverify.Parallel
