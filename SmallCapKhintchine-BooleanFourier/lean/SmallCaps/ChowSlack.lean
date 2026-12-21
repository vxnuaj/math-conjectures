import SmallCaps.ChowAll

noncomputable section
namespace SmallCaps.Chow
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {i : Fin n} {p q c L ρ : ℝ} {w : Fin n → ℤ} {g : Cube n → ℝ}

variable {G : Cube m → ℝ}

def spare (f : Cube n → ℝ) := E (fun x => 1-|f x|)

def fill (f : Cube n → ℝ) (G : Cube m → ℝ) (x : Cube (n+m)) :=
  let u := fun i : Fin n => x (i.castAdd m)
  let v := fun i : Fin m => x (i.natAdd n)
  f u + (1-|f u|)*G v

theorem spare_lo (hf : bounded f) : 0 ≤ spare f := by
  exact (E_const n 0).symm.le.trans (E_le fun x => sub_nonneg.mpr (hf x))

theorem spare_hi (f : Cube n → ℝ) : spare f ≤ 1 :=
  le_trans (E_le fun x => sub_le_self 1 (abs_nonneg (f x))) (E_const n 1).le

theorem fill_split (f : Cube n → ℝ) (G : Cube m → ℝ) (x : Cube n) (y : Cube m) :
    fill f G (Fin.append x y) = f x + (1-|f x|)*G y := by simp [fill]

theorem fill_bound (hf : bounded f) (hg : bounded G) : bounded (fill f G) := by
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv n m).surjective z
  change |fill f G (Fin.append x y)| ≤ 1
  rw [fill_split]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hf x))]
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (hf x)) (hg y)]

theorem X_mean (i : Fin n) : E (fun x : Cube n => X x i)=0 := by
  have h := E_pair i (fun x => X x i)
  simp [E,X_flip] at h
  simpa [E] using h

theorem X_right (x : Cube n) (y : Cube m) (i : Fin m) :
    X (Fin.append x y) (i.natAdd n) = X y i := by simp [X]

theorem E_right (a : ℝ) (f : Cube n → ℝ) : E (fun x => f x*a)=E f*a := by
  simpa only [mul_comm a] using E_mul a f

theorem fill_left (f : Cube n → ℝ) (he : E G=0) (i : Fin n) :
    coeff (fill f G) (i.castAdd m) = coeff f i := by
  rw [coeff,split_cube]
  simp only [fill_split,X_left,E_right,E_add,E_const,E_mul,he,mul_zero,add_zero,coeff]

theorem fill_right (f : Cube n → ℝ) (G : Cube m → ℝ) (i : Fin m) :
    coeff (fill f G) (i.natAdd n) = spare f*coeff G i := by
  rw [coeff,split_cube]
  simp only [fill_split,X_right,add_mul,mul_assoc,E_add,E_mul,X_mean,mul_zero,zero_add]
  rw [E_right]
  rfl

theorem fill_mass (f : Cube n → ℝ) (he : E G=0) :
    W (fill f G) = W f+(spare f)^2*W G := by
  rw [W,normSq,Fin.sum_univ_add]
  simp only [fill_left f he,fill_right,mul_pow,← mul_sum,W,normSq]

theorem spare_gain (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : z ∈ upperBounds (RelaxSet θ)) (hp : 0 < p) (hs : spare f * p ≤ θ)
    (hy : IsLUB (RelaxSet p) y) : W f + (spare f)^2*y ≤ z := by
  rcases (spare_lo hf).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 2≠0),zero_mul,add_zero]
    exact hz ⟨_,f,hf,hc,rfl⟩
  rw [add_comm,← le_sub_iff_add_le,mul_comm,← le_div_iff₀ (sq_pos_of_pos he)]
  apply (lub_upper hp hy).2
  rintro _ ⟨m,G,hg,hk,rfl⟩
  rw [le_div_iff₀ (sq_pos_of_pos he),le_sub_iff_add_le,add_comm,mul_comm,← fill_mass f hg.2.1]
  refine hz ⟨_,_,fill_bound hf (fun x => (hg.1 x).le),?_,rfl⟩
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [fill_left f hg.2.1]
    exact hc i
  | right i =>
    rw [fill_right,abs_mul,abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left (hk i) he.le).trans hs

theorem at_cap (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : IsLUB (RelaxSet θ) z) : W f + (spare f)^2*z ≤ z :=
  spare_gain hf hc hz.1 ht (mul_le_of_le_one_left ht.le (spare_hi f)) hz

theorem pure (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : W f ∈ upperBounds (RelaxSet θ)) : boolean f := by
  have hh : IsLUB (RelaxSet θ) (W f) :=
    ⟨hz,fun _ h => h ⟨_,f,hf,hc,rfl⟩⟩
  have he : spare f=0 := by
    apply sq_eq_zero_iff.mp
    exact le_antisymm (le_of_mul_le_mul_right
      (by linarith only [at_cap ht hf hc hh]) (lub_pos ht hh)) (sq_nonneg _)
  exact fun x => (sub_eq_zero.mp (E_zero (fun x => sub_nonneg.mpr (hf x)) he x)).symm

end SmallCaps.Chow

