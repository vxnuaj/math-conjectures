import Covering.Multi
import Covering.Profiles
import Covering.Density

/-! Two-sided estimates for the limiting multicover density. -/
open Finset Real Filter Topology
namespace Covers.Product
noncomputable section
open Classical Lower
variable {V W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

variable (A : ∀ i, E i → Finset W)

def tag (e : ∀ i, E i) : Finset (I × W) :=
  ⟨lab A id e,simple A univ e⟩

def family := univ.image (tag A)

def uniform (r : ℕ) : Prop := ∀ e, (tag A e).card = r

def delta (r t : ℕ) := density (family A) r t

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma family_size (inj : ∀ i, Function.Injective (A i)) :
    (family A).card = Fintype.card (∀ i, E i) := by
  unfold family
  rw [card_image_of_injective,card_univ]
  exact fun _ _ he => tag_inj A inj (congrArg Finset.val he)

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] in
lemma uniform_sum (u : I → ℕ) (h : ∀ i j, (A i j).card = u i) :
    uniform A (∑ i, u i) := by
  intro e
  change (lab A id e).card = _
  rw [lab,Multiset.card_sum]
  exact sum_congr rfl fun i _ => by rw [Multiset.card_map]; exact h i _

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma uniform_family {r : ℕ} (hr : uniform A r) : ∀ a ∈ family A, a.card = r := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := mem_image.mp ha
  exact hr e

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] in
lemma tag_map (f : I × W → V) (e : ∀ i, E i) :
    (tag A e).val.map f = lab A f e := by
  change Multiset.mapAddMonoidHom f (lab A id e) = _
  rw [lab, map_sum]
  exact sum_congr rfl fun i _ => Multiset.map_map _ _ _

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma select_count (inj : ∀ i, Function.Injective (A i)) (P : Finset (I × W) → Prop)
    [DecidablePred P] :
    ((family A).filter P).card = (univ.filter fun e => P (tag A e)).card := by
  rw [family,filter_image,card_image_of_injective]
  exact fun _ _ he => tag_inj A inj (congrArg Finset.val he)

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma transfer {r t n : ℕ} (inj : ∀ i, Function.Injective (A i)) (hr : uniform A r)
    (S : Finset (Multiset (Fin n))) (hit : multi A t (complete (Fin n) r) S) :
    covers (family A) t S := by
  intro g
  rw [select_count A inj]
  have h (i) : lab A g i ∈ complete (Fin n) r := by
    rw [← tag_map]
    exact in_complete.mpr ⟨Multiset.Nodup.map g.injective (tag A i).nodup,
      by rw [Multiset.card_map]; exact hr i⟩
  simpa only [tag_map] using hit g h

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma numerator_formula (inj : ∀ i, Function.Injective (A i))
    (t : ℕ) (ht : 0 < t) (f : I × W → I × W) :
    (numerator (family A) f t : ℝ) = t * Cap.score (1/t) (lab A f) := by
  have h : labels (family A) f = univ.image (lab A f) := by
    unfold labels family
    rw [image_image]
    exact image_congr fun i _ => tag_map A f i
  have h1 (x : Multiset (I × W)) : (fiber (family A) f x).card =
      (Cap.fiber (lab A f) x).card := by
    rw [fiber,select_count A inj]
    simp only [tag_map, Cap.fiber]
  rw [numerator,Nat.cast_sum,h,Cap.score,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [cap,Nat.cast_min,h1,Cap.term,mul_min_of_nonneg _ _ (Nat.cast_nonneg t),
    ← mul_assoc, mul_one_div_cancel (by positivity : (t:ℝ) ≠ 0), one_mul,mul_one,min_comm]

omit [Fintype W] [∀ i, Nonempty (E i)] in
theorem convergence {r t : ℕ} (inj : ∀ i, Function.Injective (A i))
    (hr : uniform A r) (ht : t ≤ Fintype.card (∀ i, E i)) :
    Tendsto (ratio (family A) r t) atTop (𝓝 (delta A r t)) :=
  density_limit _ r t (uniform_family A hr) (by rw [family_size A inj]; exact ht)

omit [∀ i, Nonempty (E i)] in
theorem lower {r t : ℕ} (inj : ∀ i, Function.Injective (A i))
    (hr : uniform A r) (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i)) :
    1 ≤ L A (1/t) * delta A r t := by
  obtain ⟨f,hf,he⟩ := L_realized A (1/t)
  have hd : ∀ a ∈ family A, (a.val.map f).Nodup := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    rw [tag_map]
    exact hf e
  have h := density_capped _ _ _ (uniform_family A hr)
    (ht'.trans_eq (family_size A inj).symm) f hd
  rw [numerator_formula A inj _ ht,he,mul_assoc] at h
  exact le_of_mul_le_mul_left (by simpa only [mul_one,delta] using h) (by positivity : (0:ℝ) < t)

lemma size_of_large_scale {t : ℕ} (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))
    {k : ℝ} (hk : 1 ≤ k) : 1 ≤ L A (k/t) := by
  apply L_ge
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (t:ℝ)),one_mul]
  exact le_trans (by exact_mod_cast ht') (le_mul_of_one_le_left (Nat.cast_nonneg _) hk)

/-- The free scale k can be chosen to make every row succeed at once.
The minimizing profile is evaluated at k/t, even when k exceeds t. -/
theorem interpolate_full {b t m r n : ℕ} (hb : 1 ≤ b)
    (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A r)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))
    {e k : ℝ} (reg : 2*b^2*t ≤ Fintype.card (∀ i, E i) ∨ 2 ≤ b ∧ spread A b (k/t))
    (he : 0 < e) (he' : e ≤ 1/2) (hk : 1 ≤ k)
    (hm : 0 < m) (space : (base b : ℝ) * r^2 ≤ e*m)
    (entropy : (Fintype.card I:ℝ) * Fintype.card W * log m - log e ≤ e^2*k/8) :
    ratio (family A) r t n ≤ (1 + 7*e)*k / L A (k/t) := by
  let Z := L A (k/t)
  let p := (1+e)*k/Z
  let K := base b * r^2
  let c := (1+7*e)*k/Z
  have hZ : 0 < Z := zero_lt_one.trans_le (size_of_large_scale A ht ht' hk)
  have hk' : 0 < k := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hk0 : (K:ℝ) ≤ e*m := by simpa [K] using space
  have hm0 : (0:ℝ) < m := by positivity
  have hK : K ≤ m := by
    have h : (K:ℝ) ≤ m := hk0.trans (mul_le_of_le_one_left hm0.le (by linarith))
    exact_mod_cast h
  have hkt : k/(t:ℝ)*t = k := div_mul_cancel₀ _ (by positivity)
  have hbudget : (1+e)*(k/t*t) ≤ p*Z := by
    unfold p
    rw [hkt,div_mul_cancel₀ _ hZ.ne']
  have fail : (m:ℝ)^(Fintype.card I * Fintype.card W)*exp (-(e^2*(k/t*t)/8)) ≤ e := by
    rw [hkt, ← exp_log (pow_pos hm0 (Fintype.card I * Fintype.card W)),
      ← exp_add,log_pow,Nat.cast_mul]
    apply (le_log_iff_exp_le he).mp
    linarith
  have cost : p*((m:ℝ)+K) ≤ (m:ℝ)*((1-e)*c) := by
    apply (mul_le_mul_of_nonneg_left (add_le_add_right hk0 (m:ℝ)) hp).trans
    have num : (1+e)*(1+e) ≤ (1-e)*(1+7*e) := by nlinarith
    have aux := mul_le_mul_of_nonneg_right num (show 0 ≤ m*k/Z by positivity)
    unfold p c
    convert aux using 1 <;> ring
  let T := complete (Fin n) r
  have labels (a) (ha : a ∈ T) : a.Nodup ∧ base b * a.card^2 ≤ K := by
    obtain ⟨h1,h2⟩ := in_complete.mp ha
    exact ⟨h1,by rw [h2]⟩
  have feasible' : feasible A b t (k/t) p Z := by
    by_cases h : 2*b^2*t ≤ Fintype.card (∀ i, E i)
    · exact Or.inl h
    obtain ⟨hb',hs⟩ := reg.resolve_left h
    have hL : Z ≤ k/t * Fintype.card (∀ i, E i) := L_le A _
    refine Or.inr ⟨ht',hL,?_,hs⟩
    have large : Fintype.card (∀ i, E i) ≤ base b * t := by
      refine (lt_of_not_ge h).le.trans (Nat.mul_le_mul_right _ ?_)
      have h2 : 2*b^2 ≤ b^3 := by
        rw [pow_succ b 2, mul_comm (b^2)]; exact Nat.mul_le_mul_right _ hb'
      exact h2.trans (Nat.pow_le_pow_right hb (by have hsq : 0 < b^2 := (by positivity); omega))
    have large' : (Fintype.card (∀ i, E i):ℝ) ≤ base b * (t:ℝ) := by exact_mod_cast large
    have he' : Z ≤ k * (base b:ℝ) := by
      apply (hL.trans (mul_le_mul_of_nonneg_left large' (by positivity))).trans
      have htp : (0:ℝ) < t := by positivity
      exact le_of_eq (by field_simp)
    unfold p
    rw [div_mul_eq_mul_div, le_div_iff₀ hZ, one_mul, mul_assoc]
    exact he'.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨S,ss,hS,sS⟩ := finite_ext A hb bound feasible'  (show 0 ≤ k/(t:ℝ) by positivity)
    hp (floor_L A _) he.le (by linarith) (by linarith : e < 1) hc hbudget hm hK
    fail cost T labels
  have hh := min_opt _ r _ S ss (transfer A inj hr S hS)
  have pay : ((opt (family A) r t n).card:ℝ) ≤ c*(n.choose r) := by
    apply le_trans (by exact_mod_cast hh : ((opt (family A) r t n).card : ℝ) ≤ S.card)
    simpa [T,complete_card] using sS
  by_cases h : n.choose r = 0
  · rw [ratio,h,Nat.cast_zero,div_zero]
    exact hc
  exact (div_le_iff₀ (by positivity : 0 < (n.choose r:ℝ))).mpr pay

theorem interpolate_finite {b t m r n : ℕ} (hb : 1 ≤ b)
    (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A r)
    (ht : 0 < t) (sparse : (2*b^2)*t ≤ Fintype.card (∀ i, E i))
    {e k : ℝ} (he : 0 < e) (he' : e ≤ 1/2) (hk : 1 ≤ k)
    (hm : 0 < m) (space : (base b : ℝ) * r^2 ≤ e*m)
    (entropy : (Fintype.card I:ℝ) * Fintype.card W * log m - log e ≤ e^2*k/8) :
    ratio (family A) r t n ≤ (1 + 7*e)*k / L A (k/t) := by
  have ht' := (Nat.le_mul_of_pos_left t (show 0 < 2*b^2 by positivity)).trans sparse
  exact interpolate_full A hb bound inj hr ht ht' (Or.inl sparse) he he' hk hm space entropy

theorem interpolate {b t m r : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A r)
    (ht : 0 < t) (sparse : (2*b^2)*t ≤ Fintype.card (∀ i, E i))
    {e k : ℝ} (he : 0 < e) (he' : e ≤ 1/2) (hk : 1 ≤ k)
    (hm : 0 < m) (space : (base b : ℝ) * r^2 ≤ e*m)
    (entropy : (Fintype.card I:ℝ) * Fintype.card W * log m - log e ≤ e^2*k/8) :
    delta A r t ≤ (1 + 7*e)*k / L A (k/t) :=
  ciSup_le (fun _ => interpolate_finite A hb bound inj hr ht sparse he he' hk hm space entropy)

theorem interpolate_spread {b t m r : ℕ} (hb : 2 ≤ b)
    (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A r)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))
    {e k : ℝ} (he : 0 < e) (he' : e ≤ 1/2) (hk : 1 ≤ k)
    (hm : 0 < m) (space : (base b : ℝ) * r^2 ≤ e*m)
    (entropy : (Fintype.card I:ℝ) * Fintype.card W * log m - log e ≤ e^2*k/8)
    (U : Finset I) (hu : ∀ i ∈ U, 2 ≤ homNumber (A i))
    (decay : 2*(b:ℝ)^2*k*exp (-(Blocks.gap b * U.card)) ≤ 1) :
    delta A r t ≤ (1 + 7*e)*k / L A (k/t) := by
  have reg : 2*b^2*t ≤ Fintype.card (∀ i, E i) ∨ 2 ≤ b ∧ spread A b (k/t) := by
    by_cases h : 2*b^2*t ≤ Fintype.card (∀ i, E i)
    · exact Or.inl h
    refine Or.inr ⟨hb,U,hu,?_⟩
    have hh : (Fintype.card (∀ i, E i):ℝ) ≤ 2*(b:ℝ)^2*t :=
      by exact_mod_cast (lt_of_not_ge h).le
    have hp : 0 < k := by linarith
    have ht0 : (0:ℝ) < t := by positivity
    apply le_trans _ decay
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ k/(t:ℝ))).trans
    exact le_of_eq (by field_simp)
  exact ciSup_le fun _ => interpolate_full A (by omega) bound inj hr ht ht' reg
    he he' hk hm space entropy
