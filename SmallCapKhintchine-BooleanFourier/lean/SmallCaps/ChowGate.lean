import SmallCaps.ChowStability

noncomputable section
namespace SmallCaps.Chow
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {i : Fin n} {p q c L ρ : ℝ} {w : Fin n → ℤ} {g : Cube n → ℝ}

def avg (m : ℕ) (w : Fin n → ℤ) (x : Cube n) :=
  E fun y : Cube m => gate m w (Fin.append x y)

def head (w : Fin n → ℤ) : Vec n := fun i => 2*(w i:ℝ)

theorem avg_coeff (m : ℕ) (w : Fin n → ℤ) (i : Fin n) :
    coeff (avg m w) i = coeff (gate m w) (i.castAdd m) := by
  unfold coeff
  rw [split_cube (m:=n) (n:=m)]
  simp only [X_left,E_right,avg]

theorem avg_bound (m : ℕ) (w : Fin n → ℤ) : bounded (avg m w) := by
  intro x
  exact (Grid.abs_mean _).trans ((E_le (fun y => sg_bound
    (lin (weights m w) (Fin.append x y)))).trans (E_const m 1).le)

theorem sg_mono : Monotone sg := by
  intro x y h
  unfold sg
  split <;> split <;> linarith

theorem avg_sign (ho : Odd m) (w : Fin n → ℤ) (x : Cube n) :
    (0 < avg m w x → 0 < lin (head w) x) ∧
    (avg m w x < 0 → lin (head w) x < 0) := by
  have h : E (fun y : Cube m => sg (walk y))=0 := by
    have hg := good_threshold (a:=fun _ : Fin m => 1) (fun _ => zero_le_one)
      (fun y => by simpa [lin,walk] using abs_pos.mp (walk_pos ho y))
    simpa [lin,walk] using hg.2.1
  have he (y : Cube m) : gate m w (Fin.append x y) = sg (lin (head w) x+walk y) := by
    rw [gate,score_split]; rfl
  constructor
  · intro hp
    by_contra! hl
    apply hp.not_ge
    rw [← h]
    apply E_le
    intro y
    rw [he]
    exact sg_mono (add_le_of_nonpos_left hl)
  intro hp
  by_contra! hl
  apply hp.not_ge
  rw [← h]
  apply E_le
  intro y
  rw [he]
  exact sg_mono (le_add_of_nonneg_left hl)

theorem avg_lift (hf : bounded f) (hc : cap (coeff f) θ)
    (hd : 0 < δ) (hu : δ ≤ 1) (ho : Odd m) (hm : 1/√(m:ℝ) ≤ min δ (δ*θ)) :
    ∃ w : Fin n → ℤ, cap (coeff (avg m w)) θ ∧
    ∀ i, |coeff f i - coeff (avg m w) i| ≤ 2*δ := by
  have hb : bounded (fun x => (1-δ)*f x) := by
    intro x
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_one₀ (by linarith) (abs_nonneg _) (hf x)
  obtain ⟨w,_,hh,_⟩ := grid_lift ho hb
  have he (i) : |coeff (avg m w) i - (1-δ)*coeff f i| ≤ min δ (δ*θ) := by
    rw [avg_coeff,← scale_coeff]
    exact (hh i).trans ((head_error ho).trans hm)
  refine ⟨w,fun i => ?_,fun i => ?_⟩
  · have h := (abs_abs_sub_abs_le _ _).trans ((he i).trans (min_le_right _ _))
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)] at h
    nlinarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr hu)]
  have h := abs_le.mp ((he i).trans (min_le_left _ _))
  have hu := abs_le.mp (Large.cap_one hf i)
  rw [abs_le]
  constructor <;> nlinarith

end SmallCaps.Chow

