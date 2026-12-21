import SmallCaps.FirstSigned
import SmallCaps.GridInteger

noncomputable section
namespace SmallCaps.Chow
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {i : Fin n} {p q c L ρ : ℝ} {w : Fin n → ℤ} {g : Cube n → ℝ}

def weights (m : ℕ) (w : Fin n → ℤ) : Vec (n+m) :=
  Fin.append (fun i => 2*(w i:ℝ)) (fun _ => 1)

def gate (m : ℕ) (w : Fin n → ℤ) (x : Cube (n+m)) := sg (lin (weights m w) x)

def cell (m : ℕ) (w : Fin n → ℤ) (d : Vec n) :=
  moment (weights m w) - ∑ i, (2*(w i:ℝ))*d i

theorem X_left (x : Cube n) (y : Cube m) (i : Fin n) :
    X (Fin.append x y) (i.castAdd m) = X x i := by simp [X]

theorem score_split (x : Cube n) (y : Cube m) (w : Fin n → ℤ) :
    lin (weights m w) (Fin.append x y)=lin (fun j => 2*(w j:ℝ)) x + walk y := by
  rw [lin,Fin.sum_univ_add]
  simp [weights,lin,walk,X]

theorem odd_score (ho : Odd m) (w : Fin n → ℤ) (x : Cube (n+m)) :
    ∃ j : ℤ, lin (weights m w) x=2*j+1 := by
  let q : Fin (n+m) → ℤ := Fin.append (fun i => 2*w i) (fun _ => 1)
  have hq : phaseParity true q := by
    change Odd (∑ i, q i)
    rw [Fin.sum_univ_add]
    simp only [q,Fin.append_left,Fin.append_right,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← mul_sum]
    obtain ⟨l,hl⟩ := ho
    refine ⟨(∑ i, w i)+l,?_⟩
    rw [hl]; push_cast;ring
  have he : Grid.row q=weights m w := by
    funext i
    induction i using Fin.addCases <;> simp [Grid.row,weights,q]
  obtain ⟨a,ha,hb⟩ := Grid.integral_value hq x
  change Odd a at hb
  obtain ⟨l,rfl⟩ := hb
  rw [he] at ha
  exact ⟨l,by push_cast at ha;exact ha⟩

theorem no_tie (ho : Odd m) (w : Fin n → ℤ) (x : Cube (n+m)) :
    lin (weights m w) x ≠ 0 := by
  obtain ⟨j,h⟩ := odd_score ho w x
  rw [h]
  exact_mod_cast (show 2*j+1 ≠ 0 by omega)

theorem projected (hf : bounded f) : W f ≤ 1 := by
  rcases le_or_gt (W f) 0 with h|h
  · linarith
  have h₁ := (project hf h).trans (Grid.moment_hi (normalize h).1.le)
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) h₁ 2
  rwa [sq_sqrt h.le,one_pow] at hh

theorem tail_coord (m : ℕ) (w : Fin n → ℤ) (i : Fin m) :
    |coeff (gate m w) (i.natAdd n)| ≤ 1/√(m:ℝ) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hh (j : Fin m) : coeff (gate m w) (j.natAdd n) = coeff (gate m w) (i.natAdd n) :=
    sym_coeff (a:=weights m w) (by simp [weights])
  have hw : W (gate m w) ≤ 1 := projected (fun _ => sg_bound _)
  rw [W,normSq,Fin.sum_univ_add] at hw
  simp_rw [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hw
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,sq_abs,sq_sqrt hm.le,one_pow,mul_comm]
  exact le_trans (le_add_of_nonneg_left (by positivity)) hw

theorem lift_lower (hf : bounded f) (m : ℕ) (w : Fin n → ℤ) :
    0 ≤ cell m w (coeff f) := by
  have hs (x : Cube n) : f x*lin (fun j => 2*(w j:ℝ)) x ≤
      E (fun y : Cube m => |lin (weights m w) (Fin.append x y)|) := by
    let z := lin (fun j => 2*(w j:ℝ)) x
    have hw : E (fun y : Cube m => walk y) = 0 := by
      let r := reflect (fun _ : Fin m => -1)
      have he (y : Cube m) : walk (r y) = -walk y := by
        simp [walk,r,X_reflect,sg,sum_neg_distrib]
      have ht := Equiv.sum_comp r walk
      simp only [he,sum_neg_distrib] at ht
      exact (show _ from by unfold E;rw [show (∑ y : Cube m, walk y)=0 by linarith,zero_div])
    have h : f x*z = E (fun y : Cube m => f x*(z+walk y)) := by
      rw [E_mul,E_add,E_const,hw,add_zero]
    change f x*z ≤ _
    rw [h]
    apply E_le
    intro y
    rw [score_split]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) (hf x)))
  rw [cell,moment,split_cube]
  exact sub_nonneg.mpr ((support_identity _ f).symm.le.trans (E_le hs))

end SmallCaps.Chow

