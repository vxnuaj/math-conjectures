import SmallCaps.ChowSlack

noncomputable section
namespace SmallCaps.Chow
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {i : Fin n} {p q c L ρ : ℝ} {w : Fin n → ℤ} {g : Cube n → ℝ}

def l1 (f g : Cube n → ℝ) := E (fun x => |f x-g x|)
def distanceSq (f g : Cube n → ℝ) := ∑ i, (coeff f i-coeff g i)^2
def half (f g : Cube n → ℝ) (x : Cube n) := (1/2:ℝ)*(f x+g x)

theorem l1_nonneg (f g : Cube n → ℝ) : 0 ≤ l1 f g :=
  (E_const n 0).symm.le.trans (E_le fun _ => abs_nonneg _)

theorem half_slack (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(1/2:ℝ)*(a+b)| ≤ 1 ∧ |a-b| ≤ 2*(1-|(1/2:ℝ)*(a+b)|) := by
  rw [abs_le] at ha hb
  rw [abs_le,abs_le,abs_eq_max_neg]
  rcases le_total ((1/2:ℝ)*(a+b)) (-((1/2:ℝ)*(a+b))) with h|h
  · rw [max_eq_right h];constructor <;> constructor <;> linarith
  rw [max_eq_left h];constructor <;> constructor <;> linarith

theorem half_coeff (f g : Cube n → ℝ) (i : Fin n) :
    coeff (half f g) i = (1/2:ℝ)*(coeff f i + coeff g i) := by
  simp only [half,coeff,mul_assoc,add_mul,E_add,E_mul]

theorem half_cap (hc : cap (coeff f) θ) (hd : cap (coeff g) θ) :
    cap (coeff (half f g)) θ := by
  intro i
  rw [half_coeff,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [(abs_add_le (coeff f i) (coeff g i)).trans (add_le_add (hc i) (hd i))]

theorem half_weight (f g : Cube n → ℝ) :
    4*W (half f g) = 2*W f+2*W g-distanceSq f g := by
  simp only [W,normSq,distanceSq,half_coeff,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem inverse_chow (ht : 0 < θ) (hz : IsLUB (RelaxSet θ) z)
    (hf : bounded f) (hc : cap (coeff f) θ) (hg : bounded g) (hd : cap (coeff g) θ) :
    z*(l1 f g)^2 ≤ 2*(z-W f)+2*(z-W g)+distanceSq f g := by
  have hh : bounded (half f g) := fun x => (half_slack (hf x) (hg x)).1
  have he : l1 f g ≤ 2*spare (half f g) := by
    rw [spare,← E_mul]
    exact E_le fun x => (half_slack (hf x) (hg x)).2
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l1_nonneg f g) he 2)
    (lub_pos ht hz).le
  linarith only [hs,at_cap ht hh (half_cap hc hd) hz,half_weight f g]

theorem inverse_equality (hf : boolean f) (z : ℝ) :
    bounded (-f) ∧ (∀ i, |coeff (-f) i| = |coeff f i|) ∧
    z*(l1 f (-f))^2 = 2*(z-W f)+2*(z-W (-f))+distanceSq f (-f) := by
  have h (i : Fin n) : coeff (-f) i = -coeff f i := by
    simpa only [Pi.neg_apply,neg_one_mul,Pi.neg_def] using scale_coeff (-1) f i
  unfold boolean at hf
  refine ⟨fun x => by simp [hf],fun i => by rw [h,abs_neg],?_⟩
  have h₁ : l1 f (-f)=2 := by
    simp only [l1,Pi.neg_apply,sub_neg_eq_add,← two_mul,abs_mul,hf,mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<2),E_const]
  have h₂ : distanceSq f (-f)=4*W f := by
    simp only [distanceSq,h,sub_neg_eq_add,← two_mul,mul_pow,← mul_sum,W,normSq]
    ring
  have h₃ : W (-f)=W f := by simp [W,normSq,h]
  rw [h₁,h₂,h₃]
  ring

end SmallCaps.Chow

