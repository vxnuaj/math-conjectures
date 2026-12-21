import Covering.Tilt
import Covering.PowerBounds

/-!
The exponential rate for arbitrary products, and its reduction to a single
factor for powers. The bounds hold for every real logarithmic demand.
-/
open Finset Real
noncomputable section
namespace Covers.Product
open Tilt Classical

private theorem has_best {F : Type} (s : Finset F) (hs : s.Nonempty)
    (g : F → ℝ → ℝ) (hg : ∀ f, Continuous (g f)) :
    ∃ y : ℝ, (∃ f ∈ s, ∃ z ∈ Set.Icc 0 1, g f z = y) ∧
      ∀ f ∈ s, ∀ z ∈ Set.Icc 0 1, y ≤ g f z := by
  have hm (f : F) := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) (hg f).continuousOn
  choose z hz hh using hm
  obtain ⟨f, hf, he⟩ := exists_min_image s (fun i => g i (z i)) hs
  exact ⟨_, ⟨f, hf, z f, hz f, rfl⟩, fun i hi _ hu => (he i hi).trans (hh i hu)⟩

variable {J W C : Type} [Fintype J] [DecidableEq C]

def surprisal (f : J → C) (e : J) := log (Cap.fiber f (f e)).card

lemma pos_fiber (f : J → C) (e : J) : 0 < (Cap.fiber f (f e)).card :=
  card_pos.mpr ⟨e, Cap.mem_fiber.mpr rfl⟩

theorem Z_profile (f : J → C) (z : ℝ) :
    Z (surprisal f) z =
      ∑ c ∈ univ.image f, exp (z * log (Cap.fiber f c).card) := by
  have h : ∀ j ∈ (univ : Finset J), f j ∈ univ.image f := fun _ => mem_image_of_mem _
  unfold Z
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro c hc
  obtain ⟨j, _, rfl⟩ := mem_image.mp hc
  change (∑ e ∈ Cap.fiber f (f j), _) = _
  have hp : (0:ℝ) < (Cap.fiber f (f j)).card := by exact_mod_cast pos_fiber f j
  calc
    _ = ∑ _ ∈ Cap.fiber f (f j), exp ((z-1) * log (Cap.fiber f (f j)).card) :=
      sum_congr rfl fun _ he => by rw [surprisal, Cap.mem_fiber.mp he]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ← exp_log hp, ← exp_add]
      simp only [exp_log hp]
      congr 1
      ring

def width (b : ℕ) := log b + 1

lemma width_pos {b : ℕ} (hb : 1 ≤ b) : 0 < width b :=
  add_pos_of_nonneg_of_pos (log_nonneg (by exact_mod_cast hb)) zero_lt_one

lemma width_bound (f : J → C) {b : ℕ} (hb : Fintype.card J ≤ b) (e : J) :
    surprisal f e ∈ Set.Icc 0 (width b) := by
  have ha : (1 : ℝ) ≤ (Cap.fiber f (f e)).card := by
    exact_mod_cast (show 1 ≤ _ from pos_fiber f e)
  have hh : ((Cap.fiber f (f e)).card : ℝ) ≤ b := by
    exact_mod_cast ((Cap.fiber f (f e)).card_le_univ.trans hb)
  exact ⟨log_nonneg ha, (log_le_log (by linarith) hh).trans (by unfold width; linarith)⟩

variable [DecidableEq W] [Fintype W] {I : Type} [Fintype I] [DecidableEq I]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  (A : ∀ i, E i → Finset W)

def logs (f : I → W → W) (i : I) := surprisal (colors A f i)

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma tensor_mass (f : I → W → W) (a : ℝ) :
    tensor A (exp (-a)) f = Tilt.mass (logs A f) a := by
  unfold tensor Tilt.mass
  rw [Cap.score_eq]
  refine sum_congr rfl fun w _ => ?_
  unfold Cap.share
  rw [exp_neg (Law.totalSum ..), Law.totalSum, exp_sum, fiber_prod, Nat.cast_prod]
  have he (i : I) : exp (logs A f i (w i)) =
      (Cap.fiber (colors A f i) (tuple A f w i)).card :=
    exp_log (by exact_mod_cast pos_fiber (colors A f i) (w i))
  simp_rw [he]

private theorem has_exponent (a : ℝ) :
    ∃ y : ℝ, (∃ f ∈ allValid A, ∃ z ∈ Set.Icc 0 1, potential (logs A f) a z = y) ∧
      ∀ f ∈ allValid A, ∀ z ∈ Set.Icc 0 1, y ≤ potential (logs A f) a z :=
  has_best _ (valid_ne A) (fun f => potential (logs A f) a) (fun _ => potential_cont _ _)

def exponent (a : ℝ) : ℝ := Classical.choose (has_exponent A a)

theorem exponent_spec (a : ℝ) :
    (∃ f, valid A f ∧ ∃ z ∈ Set.Icc 0 1, potential (logs A f) a z = exponent A a) ∧
    ∀ f, valid A f → ∀ z ∈ Set.Icc 0 1, exponent A a ≤ potential (logs A f) a z := by
  simpa [allValid, exponent] using Classical.choose_spec (has_exponent A a)

lemma exp_upper (a : ℝ) : L A (exp (-a)) ≤ exp (exponent A a) := by
  obtain ⟨f, hf, z, hz, he⟩ := (exponent_spec A a).1
  apply ((optimizer A _).2 f hf).trans
  rw [tensor_mass, ← he]
  exact mass_upper _ _ hz

/-- Uniform over the sequence of factors and over the real log demand a. -/
theorem exp_bounds {b : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b) (a : ℝ) :
    loss (width b) (Fintype.card I) * exp (exponent A a) ≤ L A (exp (-a)) ∧
      L A (exp (-a)) ≤ exp (exponent A a) := by
  refine ⟨?_, exp_upper A a⟩
  unfold L
  rw [tensor_mass]
  let f := minimizer A (exp (-a))
  obtain ⟨z, hz, h⟩ := mass_lower (logs A f) a (width_pos hb)
    (fun i => width_bound (colors A f i) (bound i))
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (loss_pos ..).le) h
  exact (exponent_spec A a).2 f (optimizer A _).1 _ hz

variable (G : J → Finset W)

def proper (g : W → W) := ∀ j, ((G j).val.map g).Nodup
def admissible := (univ : Finset (W → W)).filter (proper G)

omit [Fintype J] in
lemma admissible_ne : (admissible G).Nonempty := by
  refine ⟨id, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
  simpa using (G j).nodup

def logMultiplicity (g : W → W) := surprisal fun j => (G j).val.map g
def objective (τ : ℝ) (g : W → W) (z : ℝ) := log (Z (logMultiplicity G g) z) - z * τ
variable [Nonempty J]

private theorem has_rate (τ : ℝ) :
    ∃ y : ℝ, (∃ g ∈ admissible G, ∃ z ∈ Set.Icc 0 1, objective G τ g z = y) ∧
      ∀ g ∈ admissible G, ∀ z ∈ Set.Icc 0 1, y ≤ objective G τ g z :=
  has_best _ (admissible_ne G) (objective G τ) fun g =>
    ((Z_cont _).log fun _ => (Z_pos ..).ne').sub (by fun_prop)

def rate (τ : ℝ) := Classical.choose (has_rate G τ)

theorem rate_spec (τ : ℝ) :
    (∃ g, proper G g ∧ ∃ z ∈ Set.Icc 0 1, objective G τ g z = rate G τ) ∧
      ∀ g, proper G g → ∀ z ∈ Set.Icc 0 1, rate G τ ≤ objective G τ g z := by
  simpa [rate, admissible] using Classical.choose_spec (has_rate G τ)

omit [Fintype W] [Nonempty J] in
lemma additive (d : ℕ) (g : Fin d → W → W) (τ z : ℝ) :
    potential (logs (factors G d) g) (d * τ) z = ∑ i, objective G τ (g i) z := by
  unfold potential objective
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_left_comm (d : ℝ)]
  rfl

theorem exponent_power (d : ℕ) (τ : ℝ) :
    exponent (factors G d) (d * τ) = d * rate G τ := by
  obtain ⟨h₁, h₂⟩ := rate_spec G τ
  obtain ⟨h₃, h₄⟩ := exponent_spec (factors G d) (d * τ)
  apply le_antisymm
  · obtain ⟨g, hg, z, hz, he⟩ := h₁
    have h := h₄ (fun _ => g) (fun _ => hg) z hz
    rwa [additive, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, he] at h
  obtain ⟨f, hf, z, hz, he⟩ := h₃
  rw [← he, additive]
  simpa using sum_le_sum (s := univ) (f := fun _ => rate G τ)
    (g := fun i => objective G τ (f i) z) fun i _ => h₂ (f i) (hf i) z hz

theorem rate_bounds (d : ℕ) (τ : ℝ) :
    loss (width (Fintype.card J)) d * exp (d * rate G τ) ≤
      L (factors G d) (exp (-(d * τ))) ∧
    L (factors G d) (exp (-(d * τ))) ≤ exp (d * rate G τ) := by
  simpa only [Fintype.card_fin, exponent_power] using exp_bounds (factors G d)
    (show 1 ≤ Fintype.card J from Fintype.card_pos) (fun _ => le_rfl) (d * τ)
end Covers.Product
