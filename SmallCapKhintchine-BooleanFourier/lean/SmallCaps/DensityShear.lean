import SmallCaps.ChowStrict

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

def transform (i : Fin n) (x : Cube n) (j : Fin n) :=
  if j=i then x j else if x i then x j else !(x j)

theorem shear_twice (i : Fin n) (x : Cube n) :
    transform i (transform i x)=x := by
  funext j
  by_cases he : j=i
  · simp [he,transform]
  cases h : x i <;> simp [transform,he,h]

def shear (i : Fin n) : Equiv.Perm (Cube n) :=
  ⟨transform i,transform i,shear_twice i,shear_twice i⟩

theorem shear_i (i : Fin n) (x : Cube n) : X (shear i x) i=X x i := by
  simp [X,shear,transform]

theorem shear_j (h : j₀ ≠ i) (x : Cube n) : X (shear i x) j₀=X x i*X x j₀ := by
  cases hi : x i <;> cases hj : x j₀ <;> simp [X,shear,transform,hi,hj,h]

def exchange (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :=
  X x i*f (shear i x)

theorem shear_E (i : Fin n) (f : Cube n → ℝ) :
    E (fun x => f (shear i x))=E f := by rw [E,Equiv.sum_comp];rfl

theorem exchange_E (i : Fin n) (f : Cube n → ℝ) : E (exchange i f)=coeff f i := by
  rw [coeff,← shear_E i (fun x => f x*X x i)]
  exact congrArg E (funext fun x => by rw [exchange,shear_i,mul_comm])

theorem exchange_head (i : Fin n) (f : Cube n → ℝ) :
    coeff (exchange i f) i=E f := by
  rw [coeff,← shear_E i f]
  apply congrArg E
  funext x
  unfold exchange X
  split <;> ring

theorem exchange_tail (f : Cube n → ℝ) (h : j₀ ≠ i) :
    coeff (exchange i f) j₀=coeff f j₀ := by
  rw [coeff,coeff,← shear_E i (fun x => f x*X x j₀)]
  apply congrArg E
  funext x
  rw [exchange,shear_j h]
  ring

theorem norm_exchange (i : Fin n) (f : Cube n → ℝ) :
    W (exchange i f)+(coeff f i)^2 = W f+(E f)^2 := by
  rw [W,W,normSq,normSq,← ({i} : Finset (Fin n)).sum_add_sum_compl,
    ← ({i} : Finset (Fin n)).sum_add_sum_compl (fun j => (coeff f j)^2),
    sum_singleton,sum_singleton,exchange_head]
  have h : ∑ j ∈ ({i} : Finset (Fin n))ᶜ, (coeff (exchange i f) j)^2 =
      ∑ j ∈ ({i} : Finset (Fin n))ᶜ, (coeff f j)^2 := by
    apply sum_congr rfl
    intro j hj
    rw [exchange_tail _ (by simpa using hj : j≠i)]
  rw [h]
  ring

theorem abs_exchange (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    |exchange i f x| = |f (shear i x)| := by
  rw [exchange,abs_mul,show |X x i|=1 by unfold X;split <;> norm_num,one_mul]

theorem exchange_bound (i : Fin n) (hf : bounded f) : bounded (exchange i f) :=
  fun x => (abs_exchange i f x).le.trans (hf _)

def pinned (f : Cube n → ℝ) := fill f (fun _ : Cube 1 => 0)
def last (n : ℕ) := Fin.natAdd n (0 : Fin 1)

theorem pinned_split (f : Cube n → ℝ) (x : Cube n) (y : Cube 1) :
    pinned f (Fin.append x y)=f x := by simp [pinned,fill_split]

theorem pinned_E (f : Cube n → ℝ) : E (pinned f)=E f := by
  rw [split_cube]
  simp only [pinned_split,E_const]

theorem pinned_mass (f : Cube n → ℝ) : W (pinned f)=W f := by
  rw [pinned,fill_mass f (E_const 1 0)]
  simp [W,normSq,coeff,E_const]

theorem pinned_head (f : Cube n → ℝ) : coeff (pinned f) (last n)=0 := by
  rw [pinned,last,fill_right]
  simp [coeff,E_const]

end SmallCaps.Density

