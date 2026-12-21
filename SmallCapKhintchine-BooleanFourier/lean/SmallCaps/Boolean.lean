import SmallCaps.Approximation
import SmallCaps.Geometry
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology
variable {m n : ℕ} {t θ : ℝ}

def Good (f : Cube n → ℝ) := boolean f ∧ E f = 0 ∧ Monotone f ∧
  ∃ a : Vec n, ∃ c : ℝ, ∀ x, f x = sg (lin a x + c)

def GoodSet (θ : ℝ) := {v : ℝ | ∃ n, ∃ f : Cube n → ℝ,
    Good f ∧ cap (coeff f) θ ∧ W f = v}

theorem good_threshold {a : Vec n} (ha : ∀ i, 0 ≤ a i) (ht : ∀ x, lin a x ≠ 0) :
    Good (fun x => sg (lin a x)) := by
  refine ⟨?_,?_,?_,a,0,by simp⟩
  · intro x
    dsimp only [sg]; split <;> simp
  · let p := reflect (fun _ : Fin n => -1)
    have h : ∀ x, sg (lin a (p x)) = - sg (lin a x) := by
      intro x
      have he : lin a (p x) = - lin a x := by
        unfold p lin
        simp [X_reflect,sg, ← sum_neg_distrib]
      rw [he]
      specialize ht x
      unfold sg
      rcases ht.lt_or_gt with h|h <;> split <;> split <;> linarith
    have e := Equiv.sum_comp p (fun x => sg (lin a x))
    simp only [h,sum_neg_distrib] at e
    unfold E
    rw [show (∑ x, sg (lin a x)) = 0 by linarith,zero_div]
  · intro x y h
    have he : lin a x ≤ lin a y := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (ha i)
      have hi := h i
      unfold X
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi ⊢
      exact ((by decide : ¬ true ≤ false) hi).elim
    dsimp only [sg]
    split <;> split <;> linarith

theorem good_flat (ho : Odd m) (hθ : u m ≤ θ) : V m ∈ GoodSet θ := by
  let a := fun _ : Fin m => 1/√(m:ℝ)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have h : ∀ i, |a i| = if i ∈ (univ : Finset (Fin m)) then 1 / √(m:ℝ) else 0 :=
    fun _ => by simp [a]
  obtain ⟨_,hw,hc⟩ := flat_stats (f := fun x => sg (lin a x)) ho (by simp) h (fun _ => rfl)
  refine ⟨m,_,good_threshold (fun i => by unfold a; positivity) ?_,fun i => (hc i).trans hθ,hw⟩
  intro x
  have he : lin a x = 1/√(m:ℝ) * walk x := by simp [lin,a,walk,mul_sum]
  rw [he]
  exact mul_ne_zero (by positivity) (abs_pos.mp (walk_pos ho x))

def bad (m : ℕ) : Set ℝ :=
  ⋃ n : ℕ, ⋃ x : Cube m, Set.range (fun y : Cube n => -(Y n y) / walk x)

theorem bad_dense (m : ℕ) : Dense (bad m)ᶜ :=
  Set.Countable.dense_compl ℝ (Set.countable_iUnion
    fun _ => Set.countable_iUnion fun _ => Set.countable_range _)

theorem good_hybrid (ho : Odd m) (ht : 0 < t) (h : t ∉ bad m) (n : ℕ) :
    Good (threshold m n t) := by
  apply good_threshold
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [hybrid] using ht.le
    | right i => simp [hybrid]
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv m n).surjective z
    change lin (hybrid m n t 1) (Fin.append x y) ≠ 0
    rw [hybrid_lin,one_mul]
    intro he
    apply h
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨x,y,
      (div_eq_iff (abs_pos.mp (walk_pos ho x))).mpr (by linarith)⟩⟩

theorem good_lower (ho : Odd m) (ht : slope m θ t) {v : ℝ} (hv : v < J m θ t) :
    ∃ w ∈ GoodSet θ, v < w := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have he : score m t = J m θ t := by
    unfold score J
    rw [ht.2,mul_comm (m:ℝ) θ,mul_div_cancel_right₀ _ hp.ne']
  have hs : Tendsto (score m) (𝓝[<] t) (𝓝 (J m θ t)) :=
    he ▸ (score_continuous m).continuousWithinAt
  have h1 : ∀ᶠ x : ℝ in 𝓝[<] t, x < t := self_mem_nhdsWithin
  have h2 : ∀ᶠ x : ℝ in 𝓝[<] t, 0 < x := (lt_mem_nhds ht.1 : ∀ᶠ x in 𝓝 t, 0 < x).filter_mono nhdsWithin_le_nhds
  obtain ⟨l,hl,he'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (h1.and (h2.and (hs.eventually_const_lt hv)))
  obtain ⟨x,hb,hx'⟩ := (bad_dense m).exists_between hl
  obtain ⟨hx,hp',h⟩ := he' hx'
  obtain ⟨n,hn,hv'⟩ := ((threshold_cap ho hp' ((corr_increasing ho hx).trans_eq ht.2)).and
    ((threshold_limit ho.pos hp').eventually_const_lt h)).exists
  exact ⟨_,⟨_,_,good_hybrid ho hp' hb n,hn,rfl⟩,hv'⟩


def RelaxSet (θ : ℝ) := {v : ℝ | ∃ n, ∃ f : Cube n → ℝ,
    bounded f ∧ cap (coeff f) θ ∧ W f = v}

def influence (f : Cube n → ℝ) (i : Fin n) :=
  E (fun x => if f x = f (flip i x) then 0 else 1)

def influenceSet (θ : ℝ) := {v : ℝ | ∃ n, ∃ f : Cube n → ℝ, boolean f ∧
    (∀ i, influence f i ≤ θ) ∧ W f = v}

def monotoneSet (θ : ℝ) := {v : ℝ | ∃ n, ∃ f : Cube n → ℝ, boolean f ∧ Monotone f ∧
    (∀ i, influence f i ≤ θ) ∧ normSq (influence f) = v}

theorem coeff_influence {f : Cube n → ℝ} (hf : boolean f) (i : Fin n) :
    |coeff f i| ≤ influence f i ∧ (Monotone f → coeff f i = influence f i) := by
  let D := fun x => if f x = f (flip i x) then (0:ℝ) else 1
  let A := fun x => (f x - f (flip i x)) * X x i
  have he : ∀ x, |A x| = 2 * D x := by
    intro x
    have hx : |X x i| = 1 := by unfold X; split <;> simp
    unfold A D
    rw [abs_mul,hx,mul_one]
    have h1 := abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (hf x)
    have h2 := abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (hf (flip i x))
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] <;> norm_num
  have he' : 2*coeff f i = E A := by
    rw [coeff,E_pair i]
    congr 1
    funext x
    simp [A,X_flip,add_mul,sub_eq_add_neg]
  have he'' : E (fun x => |A x|) = 2 * influence f i := by
    simp_rw [he,E_mul]; rfl
  constructor
  · apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
    rw [← abs_of_pos (by norm_num : (0:ℝ)<2), ← abs_mul,he',abs_of_pos (by norm_num : (0:ℝ)<2),← he'']
    rw [E,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n),E]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  · intro hm
    have hz : ∀ x, 0 ≤ A x := by
      intro x
      unfold A X
      cases hx : x i
      · have hb : x ≤ flip i x := by
          intro j
          by_cases h : j = i
          · subst j; simp [hx]
          · simp [flip,h]
        simp; exact hm hb
      · have hb : flip i x ≤ x := by
          intro j
          by_cases h : j = i
          · subst j; simp [hx]
          · simp [flip,h]
        simp; exact hm hb
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [he',← he'']
    simp only [abs_of_nonneg (hz _)]

theorem good_inclusions (θ : ℝ) :
    GoodSet θ ⊆ Fset θ ∧ Fset θ ⊆ RelaxSet θ ∧
    GoodSet θ ⊆ monotoneSet θ ∧ monotoneSet θ ⊆ influenceSet θ ∧ influenceSet θ ⊆ Fset θ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ ⟨n,f,hf,hc,h⟩
    exact ⟨n,f,hf.1,hc,h⟩
  · rintro _ ⟨n,f,hf,hc,h⟩
    exact ⟨n,f,fun x => (hf x).le,hc,h⟩
  · rintro _ ⟨n,f,hf,hc,rfl⟩
    have hm := hf.2.2.1
    have he : coeff f = influence f := funext fun i => (coeff_influence hf.1 i).2 hm
    refine ⟨n,f,hf.1,hm,?_,by rw [W,he]⟩
    rw [← he]
    exact fun i => (le_abs_self _).trans (hc i)
  · rintro _ ⟨n,f,hf,hm,hc,rfl⟩
    have he : coeff f = influence f := funext fun i => (coeff_influence hf i).2 hm
    exact ⟨n,f,hf,hc,by rw [W,he]⟩
  · rintro _ ⟨n,f,hf,hc,h⟩
    exact ⟨n,f,hf,fun i => (coeff_influence hf i).1.trans (hc i),h⟩
end SmallCaps
