import SmallCaps.DensityExact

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

def distance (x y : Cube n) : ℝ :=
  ((univ.filter fun i => x i ≠ y i).card:ℝ)

def meanDistance (f : Cube n → ℝ) :=
  E (fun x => f x * E (fun y => f y * distance x y))/(E f)^2

theorem distance_identity (x y : Cube n) :
    2*distance x y = (n:ℝ) - lin (X x) y := by
  have h (i : Fin n) : 2*(if x i ≠ y i then (1:ℝ) else 0)=1-X x i*X y i := by
    cases hx : x i <;> cases hy : y i <;> norm_num [X,hx,hy]
  unfold distance
  rw [← sum_boole,mul_sum]
  simp only [h,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,lin]

theorem distance_mean (f : Cube n → ℝ) (hp : 0 < E f) :
    meanDistance f = ((n:ℝ) - W f / (E f)^2)/2 := by
  have h (x : Cube n) : 2*E (fun y => f y*distance x y)=
      (E f)*n-lin (coeff f) x := by
    rw [← E_mul]
    simp only [mul_left_comm (2:ℝ) (f _),distance_identity,mul_sub,E_sub,E_right,support_identity]
    simp [lin,mul_comm]
  have he : 2*E (fun x => f x * E (fun y => f y * distance x y))=E f*(E f*n)-W f := by
    rw [← E_mul]
    simp only [mul_left_comm (2:ℝ) (f _),h,mul_sub,E_sub,E_right,support_identity,W,normSq,sq]
  unfold meanDistance
  field_simp
  linarith only [he]

def Sixteenth : Prop := ∀ (n : ℕ) (s : Finset (Cube n)), E (event s)=1/16 →
    ((n:ℝ)-4)/2 ≤ meanDistance (event s)

theorem seven_distance {S : Set ℝ} (h₁ : GoodSet (7/8) ⊆ S) (h₂ : S ⊆ RelaxSet (7/8)) :
    IsGreatest S (53/64) ↔ Sixteenth := by
  have he := (seven_iff h₁ h₂).2
  constructor
  · intro hz n T hT
    have hh : W (event T) ≤ 1/64 := (he.mp hz).2 ⟨_,T,hT,rfl⟩
    rw [distance_mean _ (by linarith only [hT]),hT,
      show ((1:ℝ)/16)^2=1/256 by norm_num,one_div,div_inv_eq_mul]
    linarith only [hh]
  intro hh
  have hs := h₁ (good_five le_rfl)
  have hz : (1:ℝ)/64 ∈ upperBounds (indicatorLevel (1/16)) := by
    rintro _ ⟨n,T,hT,rfl⟩
    have h := hh _ T hT
    rw [distance_mean _ (by linarith only [hT]),hT,
      show ((1:ℝ)/16)^2=1/256 by norm_num,one_div,div_inv_eq_mul] at h
    linarith only [h]
  refine ⟨hs,?_⟩
  rw [all_upper (by norm_num) h₁ h₂,first_upper (by norm_num) (by norm_num),
    show (53:ℝ)/64 = (7/8)^2+4*(1/64) by norm_num,surface_upper,
    show (1-(7:ℝ)/8)/2=1/16 by norm_num]
  rintro _ ⟨n,f,hf,hm,rfl⟩
  obtain ⟨T,ht,hw⟩ := pad_round hf (by decide : 1 ≤ 2^4)
    (by norm_num;exact hm)
  exact hw.trans (hz ⟨_,T,ht.trans hm,rfl⟩)

end SmallCaps.Density

