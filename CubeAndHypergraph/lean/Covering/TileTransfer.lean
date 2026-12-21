import Covering.Residual
import Covering.Sharp

/-! A finite comparison across alphabets at the same target density.
An arbitrary smaller-alphabet cover suffices. -/
open Finset Classical
noncomputable section
namespace Cube.Tiles
variable {n q R m r s : ℕ} [NeZero R] {p c : ℝ}

lemma provides (hr : 64 ≤ r) (hm : 0 < m) (hq : 2*r*R ≤ q)
    (hp : 0 ≤ p) (hs : (1+2*err r)*p*(R:ℝ)^(m/2) ≤ s)
    {S : Finset (Word n R)} (hu : vertexHits S (m/2) s) (z : Word n R) :
    vertexHits (family q z S) m ⌈p*(q:ℝ)^m⌉₊ := by
  intro D hd x
  have he := err_pos hr
  have he' := err_low hr
  have rp := NeZero.pos R
  rw [Nat.ceil_le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ)^(m/2))
  have hl : 1 ≤ (1+2*err r)*(1-err r) := by nlinarith
  have h := usable_fraction hr hm hd hq x
  have h0 : 0 ≤ (1-err r)*(q:ℝ)^m :=
    mul_nonneg (by linarith) (by positivity)
  apply le_trans _ (show (s:ℝ)*(usable R (m/2) D x).card ≤
      (R:ℝ)^(m/2)*(family q z S ∩ face D x).card by exact_mod_cast summed hu z D x)
  apply le_trans _ (mul_le_mul hs h h0 (by positivity))
  exact (le_mul_of_one_le_left (by positivity) hl).trans_eq (by ring)

theorem transfer [NeZero q] (hr : 64 ≤ r) (hm : 0 < m) (hq : 2*r*R ≤ q)
    (hp : 0 ≤ p) (hs : (1+2*err r)*p*(R:ℝ)^(m/2) ≤ s)
    (h : affordable (Fin n) R (m/2) 0 s c) :
    affordable (Fin n) q m 0 ⌈p*(q:ℝ)^m⌉₊ c := by
  obtain ⟨S,hS,hc⟩ := affordable_zero.mp h
  obtain ⟨z,hz⟩ := Alphabet.average (fun x : Word n q => residue R ∘ x) S (p:=c)
    (by simpa [Word,Fintype.card_fun] using hc)
  exact affordable_zero.mpr ⟨_,provides hr hm hq hp hs hS z,
    by simpa [family,Word,Fintype.card_fun] using hz⟩

theorem large_alphabet [NeZero q] (hr : 64 ≤ r) (hR : 2 ≤ R) (hm : 2 ≤ m) (hn : m ≤ n)
    (hq : 2*r*R ≤ q) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : cutDim r R ≤ m/2)
    (ht : ((scale r R^9*(m/2)^2:ℕ):ℝ) ≤ p*(R:ℝ)^(m/2)) :
    affordable (Fin n) q m 0 ⌈p*(q:ℝ)^m⌉₊ ((1+14*err r)*p) := by
  have he := err_pos hr
  have hu := err_low hr
  have hp' := hp.1
  by_cases hh : (1+2*err r)*p ≤ 1
  · have hv : ((scale r R^9*(m/2)^2:ℕ):ℝ) ≤ (1+2*err r)*p*(R:ℝ)^(m/2) :=
      ht.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hp.1 (by linarith)) (by positivity))
    obtain ⟨s,hs,h⟩ := vertex_target hr hR ⟨by positivity,hh⟩ (by omega)
      (show m/2 ≤ n by omega) hd hv
    apply (transfer hr (by omega) hq hp.1 hs h).mono le_rfl
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp.1
  have hceil : ⌈p*(q:ℝ)^m⌉₊ ≤ number q m 0 := by
    rw [num_zero,Nat.ceil_le,Nat.cast_pow]
    exact mul_le_of_le_one_left (by positivity) hp.2
  exact (full _ hceil).mono le_rfl ((le_of_not_ge hh).trans
    (mul_le_mul_of_nonneg_right (by linarith) hp.1))

end Cube.Tiles
