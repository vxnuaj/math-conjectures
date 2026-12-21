import EvenKhintchine.SimplexValues

noncomputable section
namespace EK.Simplex
open Real Set Finset Cube
variable {n : ℕ} {p : ℝ} {a : Fin n → ℝ}

def best (n : ℕ) (p : ℝ) := max (pairValue p) (vertexValue n p)

def Winner (p : ℝ) (a : Fin n → ℝ) :=
  (n=3 ∧ p=4) ∨ (vertexValue n p ≤ pairValue p ∧ PairForm a) ∨
    (pairValue p ≤ vertexValue n p ∧ VertexForm a)

theorem exceptional {a : Fin 3 → ℝ} (ha : Feasible a) : powerSum 4 a = best 3 4 := by
  have h (x : ℝ) : |x|^(4:ℝ) = x^4 := by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast,Even.pow_abs (by decide : Even 4)]
  have hh : best 3 4 = 1/2 := by
    norm_num [best,pairValue,vertexValue,rpow_two,rpow_neg_one,
      show (2:ℝ)^(-1:ℝ)=1/2 by norm_num [rpow_neg_one],
      show (2:ℝ)^(-3:ℝ)=1/8 by
        rw [rpow_neg (by norm_num),show (2:ℝ)^(3:ℝ) = 2^3 by norm_cast];norm_num]
  obtain ⟨h1,h2⟩ := ha
  rw [energy,Fin.sum_univ_three] at h2
  rw [Fin.sum_univ_three] at h1
  have h3 : a 2 = -a 0 - a 1 := by linarith
  simp only [powerSum,h,Fin.sum_univ_three,hh,h3] at *
  linarith only [congrArg (fun x => x^2) h2]

theorem attained (hn : 3 ≤ n) (hp : 2 < p) :
    ∃ a : Fin n → ℝ, Feasible a ∧ powerSum p a = best n p := by
  obtain ⟨i,j,h⟩ := two_indices (show 2 ≤ n by omega)
  unfold best
  rcases le_total (vertexValue n p) (pairValue p) with hl|hl
  · refine ⟨_,curve_unit hn h 0,?_⟩
    rw [max_eq_left hl,curve_zero,pair_power h hn hp]
  · refine ⟨_,curve_unit hn h 1,?_⟩
    rw [max_eq_right hl,curve_one hn,vertex_power hn]

theorem Opt.form (hn : 3 ≤ n) (hp : 2 < p) (ha : Opt p a) :
    (n=3 ∧ p=4) ∨ PairForm a ∨ VertexForm a := by
  rcases ha.curve_extreme hn hp with he|⟨i,j,hij,t,ht,ha⟩
  · exact .inl he
  rcases ht with rfl|rfl
  · rw [curve_zero] at ha;exact .inr (.inl ⟨i,j,hij,ha⟩)
  · rw [curve_one hn] at ha;exact .inr (.inr ⟨i,ha⟩)

theorem Opt.value (hn : 3 ≤ n) (hp : 2 < p) (ha : Opt p a) :
    powerSum p a = best n p := by
  obtain ⟨b,hb,he⟩ := attained hn hp
  refine le_antisymm ?_ (he.symm.le.trans (ha.2 _ hb))
  rcases ha.form hn hp with ⟨rfl,rfl⟩|h|h
  · exact (exceptional ha.1).le
  · exact (h.value hn hp).le.trans (le_max_left ..)
  · exact (h.value hn p).le.trans (le_max_right ..)

/-- Maximum and all equality cases of the absolute power sum on the
intersection of the zero-sum hyperplane with the unit sphere. -/
theorem classification (hn : 3 ≤ n) (hp : 2 < p) (a : Fin n → ℝ) (ha : Feasible a) :
    powerSum p a ≤ best n p ∧ (powerSum p a = best n p ↔ Winner p a) := by
  obtain ⟨b,hb⟩ := optimum (show 2 ≤ n by omega) hp
  refine ⟨(hb.2 a ha).trans_eq (hb.value hn hp),fun he => ?_,?_⟩
  · have ho : Opt p a := ⟨ha,fun x hx => (hb.2 _ hx).trans_eq ((hb.value hn hp).trans he.symm)⟩
    rw [best] at he
    rcases ho.form hn hp with h|h|h
    · exact .inl h
    · exact .inr (.inl ⟨max_eq_left_iff.mp (he.symm.trans (h.value hn hp)),h⟩)
    · exact .inr (.inr ⟨max_eq_right_iff.mp (he.symm.trans (h.value hn p)),h⟩)
  · rintro (⟨rfl,rfl⟩|⟨h1,h2⟩|⟨h1,h2⟩)
    · exact exceptional ha
    · exact (h2.value hn hp).trans (max_eq_left h1).symm
    · exact (h2.value hn p).trans (max_eq_right h1).symm

end EK.Simplex
