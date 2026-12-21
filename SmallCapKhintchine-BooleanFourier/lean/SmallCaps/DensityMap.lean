import SmallCaps.DensityShear

noncomputable section
namespace SmallCaps.Density
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Large Chow
variable {i j₀ : Fin n} {p q c L ρ σ : ℝ} {g : Cube n → ℝ}

def toSign (f : Cube n → ℝ) (x : Cube n) := 1-2*f x

def toMass (f : Cube n → ℝ) (x : Cube n) := (1-f x)/2

def level (p : ℝ) := {v | ∃ (n : ℕ) (f : Cube n → ℝ),
  (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ E f=p ∧ W f=v}

def surface (θ : ℝ) := {v | ∃ (n : ℕ) (f : Cube n → ℝ),
    bounded f ∧ E f=θ ∧ θ^2+W f=v}

theorem sign_bound (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : bounded (toSign f) := by
  intro x
  rw [toSign,abs_le]
  constructor <;> linarith only [(hf x).1,(hf x).2]

theorem sign_E (f : Cube n → ℝ) : E (toSign f)=1-2*E f := by
  unfold toSign
  rw [E_sub,E_const,E_mul]

theorem sign_W (f : Cube n → ℝ) : W (toSign f)=4*W f := by
  have he (i) : coeff (toSign f) i = -2 * coeff f i := by
    simp only [coeff,toSign,sub_mul,one_mul,mul_assoc,E_sub,X_mean,E_mul,zero_sub,neg_mul]
  simp only [W,normSq,he,mul_pow,← mul_sum]
  ring

theorem mass_bound (hf : bounded f) (x) : toMass f x ∈ Set.Icc (0:ℝ) 1 := by
  have h := abs_le.mp (hf x)
  unfold toMass
  constructor <;> linarith

theorem sign_mass (f : Cube n → ℝ) : toSign (toMass f)=f := by
  funext x
  rw [toSign,toMass]
  ring

theorem level_surface (θ : ℝ) :
    surface θ = (fun v => θ^2+4*v) '' level ((1-θ)/2) := by
  ext z
  constructor
  · rintro ⟨n,f,hf,hc,rfl⟩
    refine ⟨_,⟨_,_,mass_bound hf,?_,rfl⟩,?_⟩
    · have h := sign_E (toMass f)
      rw [sign_mass,hc] at h
      linarith
    dsimp only
    rw [← sign_W,sign_mass]
  rintro ⟨_,⟨n,f,hf,hc,rfl⟩,rfl⟩
  exact ⟨_,_,sign_bound hf,by rw [sign_E,hc];ring,by rw [sign_W]⟩

def output (f : Cube n → ℝ) := exchange (last n) (pinned f)

theorem output_bound (hf : bounded f) : bounded (output f) :=
  exchange_bound _ (fill_bound hf (by simp [bounded]))

theorem output_coeff (f : Cube n → ℝ) : coeff (output f) (last n)=E f := by
  rw [output,exchange_head,pinned_E]

theorem output_cap (hf : bounded f) (ht : 1/2 ≤ θ) (he : E f=θ) :
    cap (coeff (output f)) θ := by
  intro j
  have h : |coeff (output f) (last n)|=θ := by rw [output_coeff,he,abs_of_pos (by linarith)]
  by_cases hj : j=last n
  · rw [hj,h]
  have hu := other_coeff (output_bound hf) hj
  rw [h] at hu
  linarith only [ht,hu]

theorem output_W (f : Cube n → ℝ) : W (output f)=(E f)^2+W f := by
  have h := norm_exchange (last n) (pinned f)
  rw [pinned_E,pinned_head,pinned_mass] at h
  unfold output
  linarith

theorem output_pure (hf : boolean (output f)) : boolean f := by
  intro x
  let u := Fin.append x (fun _ : Fin 1 => true)
  obtain ⟨y,hy⟩ := (shear (last n)).surjective u
  have hh := hf y
  rw [output,abs_exchange,hy] at hh
  simpa only [u,pinned_split] using hh

theorem surface_lower (ht : 1/2 ≤ θ) : surface θ ⊆ RelaxSet θ := by
  rintro _ ⟨n,f,hf,hc,rfl⟩
  exact ⟨_,_,output_bound hf,output_cap hf ht hc,by rw [output_W,hc]⟩

theorem spike (hl : 3/4 ≤ θ) (hu : θ ≤ 1) : 3/4+4*(θ-3/4)^2 ∈ surface θ := by
  let u := fun _ : Fin 3 => true
  let f := fun x : Cube 3 => if x=u then 4*(1-θ) else (0:ℝ)
  have hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1 := by
    intro x
    unfold f
    split <;>constructor <;> linarith
  have he : E f=(1-θ)/2 := by simp [E,f];ring
  have hc (i : Fin 3) : coeff f i=(1-θ)/2 := by
    simp only [coeff,E,f,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    simp [X,u];ring
  rw [level_surface]
  refine ⟨_,⟨_,_,hf,he,rfl⟩,?_⟩
  simp only [W,normSq,hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end SmallCaps.Density

