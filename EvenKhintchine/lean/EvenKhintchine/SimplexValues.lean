import EvenKhintchine.SimplexCurve

noncomputable section
namespace EK.Simplex
open Real Set Finset Cube
variable {n : ℕ} {p : ℝ} {a : Fin n → ℝ} {i j : Fin n}

def pairValue (p : ℝ) := (2:ℝ)^(1-p/2)
def vertexValue (n : ℕ) (p : ℝ) :=
  (((n:ℝ)-1)/n)^(p/2) * (1+((n:ℝ)-1)^(1-p))

def pair (i j : Fin n) (k : Fin n) : ℝ :=
  (if k=i then -1 else if k=j then 1 else 0)/√2

def vertex (i : Fin n) (k : Fin n) : ℝ :=
  (if k=i then -((n:ℝ)-1) else 1)/√((n:ℝ)*(n-1))

def PairForm (a : Fin n → ℝ) :=
  ∃ i j : Fin n, i ≠ j ∧ (a = pair i j ∨ a = -pair i j)
def VertexForm (a : Fin n → ℝ) := ∃ i : Fin n, a = vertex i ∨ a = -vertex i

theorem curve_zero (i j : Fin n) : curve i j 0 = pair i j := by
  funext k;simp [curve,pair,raw,triple,den]

theorem curve_one (hn : 3 ≤ n) (i j : Fin n) : curve i j 1 = vertex i := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < ↑n := by positivity
  have ha := alpha_mem hn
  have hb := sub_pos.mpr ha.2
  have h1 : 1+alpha n = ((n:ℝ)-1)*(1-alpha n) := by linarith only [alpha_rel hn]
  have hh : √(den (alpha n) 1) = (1-alpha n)*√((n:ℝ)*(n-1)) := by
    rw [← sqrt_sq hb.le,← sqrt_mul (sq_nonneg _)]
    congr 1
    unfold den alpha
    field_simp
    ring
  have hc : 0 < (n:ℝ)*(n-1) := mul_pos h0 (by linarith)
  funext k
  simp only [curve,raw,triple,vertex,mul_one,hh,h1,ite_self]
  split <;> field_simp

theorem path_zero (a : ℝ) (hp : 2 < p) : path a p 0 = pairValue p := by
  rw [path,pairValue,rpow_sub (by norm_num : (0:ℝ)<2),rpow_one]
  simp [top,den,zero_rpow (by linarith : p ≠ 0)]
  ring_nf

theorem path_one (hn : 3 ≤ n) (p : ℝ) : path (alpha n) p 1 = vertexValue n p := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < ↑n := by positivity
  have ha := alpha_mem hn
  have h1 := sub_pos.mpr ha.2
  have h2 : 0 < 1+alpha n := by linarith [ha.1]
  have h3 : 0 < (n:ℝ)-1 := by linarith
  have ht : top (alpha n) p 1 =
      (1+alpha n)^p * (1+((n:ℝ)-1)^(1-p)) := by
    have hh : 1+alpha n = ((n:ℝ)-1)*(1-alpha n) := by linarith only [alpha_rel hn]
    rw [top,one_rpow,mul_one,mul_one,mul_add,mul_one,
      show (1+alpha n)^p * ((n:ℝ)-1)^(1-p) = ((n:ℝ)-1)*(1-alpha n)^p by
        rw [hh,mul_rpow h3.le h1.le,mul_right_comm,← rpow_add h3,
          show p+(1-p)=1 by ring,rpow_one]]
    rw [← alpha_rel hn,mul_assoc ((n:ℝ)-2),rpow_sub_one h1.ne',mul_div_cancel₀ _ h1.ne']
    ring
  have he : (1+alpha n)^2 / den (alpha n) 1 = ((n:ℝ)-1)/n := by
    rw [den,one_pow,mul_one]
    field_simp
    unfold alpha;field_simp;ring
  rw [path,ht,vertexValue,← he,div_rpow (sq_nonneg _) (den_pos ha.1.le 1).le,
    ← rpow_natCast_mul h2.le]
  push_cast
  rw [show 2*(p/2)=p by ring,div_mul_eq_mul_div]

theorem pair_power (hij : i ≠ j) (hn : 3 ≤ n) (hp : 2 < p) :
    powerSum p (pair i j) = pairValue p := by
  rw [← curve_zero,curve_power hn hij (by norm_num),path_zero _ hp]

theorem vertex_power (hn : 3 ≤ n) (i : Fin n) (p : ℝ) :
    powerSum p (vertex i) = vertexValue n p := by
  obtain ⟨j,hj,_⟩ := third_index hn i i
  rw [← curve_one hn i j,curve_power hn hj.symm (by norm_num),path_one hn]

theorem PairForm.value (hn : 3 ≤ n) (hp : 2 < p) (h : PairForm a) :
    powerSum p a = pairValue p := by
  obtain ⟨i,j,hij,h⟩ := h
  rcases h with rfl|rfl
  · exact pair_power hij hn hp
  · rw [powerSum_neg,pair_power hij hn hp]

theorem VertexForm.value (hn : 3 ≤ n) (p : ℝ) (h : VertexForm a) :
    powerSum p a = vertexValue n p := by
  obtain ⟨i,h⟩ := h
  rcases h with rfl|rfl
  · exact vertex_power hn _ _
  · rw [powerSum_neg,vertex_power hn]

end EK.Simplex
