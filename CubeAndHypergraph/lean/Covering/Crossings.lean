import Covering.Corner

/-! Simple roots of the power-sum difference cannot be exposed
by any supporting line of the lower envelope. -/
open Real Filter Finset Topology
noncomputable section
namespace Covers.Product.Column
open Tilt

variable (M : TripleSystem Bool)

def spectrum (b : Bool) := Z (logMultiplicity M.G (M.f b))

lemma stationary {t u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (b : Bool)
    (he : objective M.G t (M.f b) u = rate M.G t) :
    HasDerivAt (spectrum M b) (t * spectrum M b u) u := by
  have h : IsMinOn (objective M.G t (M.f b)) (Set.Icc 0 1) u := by
    intro z hz
    change objective M.G t (M.f b) u ≤ _
    rw [he]
    exact (rate_spec M.G t).2 _ (M.valid b) z hz
  have hmin := h.isLocalMin (Icc_mem_nhds hu.1 hu.2)
  have hd : DifferentiableAt ℝ (spectrum M b) u := by
    unfold spectrum Z
    fun_prop
  have hp : spectrum M b u ≠ 0 := (Z_pos ..).ne'
  have heq := hmin.hasDerivAt_eq_zero
    ((hd.hasDerivAt.log hp).fun_sub ((hasDerivAt_id' u).mul_const t))
  rw [one_mul] at heq
  rw [← (div_eq_iff hp).mp (sub_eq_zero.mp heq)]
  exact hd.hasDerivAt

lemma not_exposed {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (h : spectrum M false u = spectrum M true u) {s : ℝ} (hs : s ≠ 0)
    (hd : HasDerivAt (fun z => spectrum M false z - spectrum M true z) s u) (t : ℝ) :
    ¬optimal M.G t u := by
  rintro ⟨hz,g,hg,he⟩
  obtain ⟨b,hb⟩ := M.covers g hg
  have hy : objective M.G t (M.f b) u = rate M.G t := by
    refine le_antisymm (le_trans ?_ he.le) ((rate_spec M.G t).2 _ (M.valid b) u hz)
    exact sub_le_sub (log_le_log (Z_pos ..) (coarse_Z M.G hb hz.2)) le_rfl
  have hh : objective M.G t (M.f false) u = objective M.G t (M.f true) u :=
    congrArg (fun x => log x - u*t) h
  have h1 : objective M.G t (M.f false) u = rate M.G t := by
    cases b
    · exact hy
    · exact hh.trans hy
  have h2 := hh.symm.trans h1
  have hs' := hd.unique ((stationary M hu false h1).fun_sub (stationary M hu true h2))
  apply hs
  rwa [h,sub_self] at hs'

def rootPoly (q : ℚ) := Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num
variable {n : ℕ} (q : Fin n → ℚ)
def cutPoly (b : Bool) : Polynomial ℤ := if b then ∏ i, rootPoly (q i) else 0
def factorAt (i : Fin n) (z : ℝ) := ((q i).den:ℝ) * (X z - q i)

lemma cut (a : ℝ) : value (cutPoly q false) (X a) = 0 ∧
    value (cutPoly q true) (X a) = ∏ i, factorAt q i a := by
  simp only [cutPoly, Bool.false_eq_true, if_false, if_true]
  refine ⟨by simp [value],?_⟩
  rw [value,Polynomial.eval₂_finsetProd]
  exact prod_congr rfl fun i _ => line _ _

lemma factor_ne (i : Fin n) {z : ℝ} (h : X z ≠ q i) :
    factorAt q i z ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (q i).den_nz) (sub_ne_zero.mpr h)

lemma cut_skip (hq : Function.Injective q)
    (hm : ∀ z, spectrum M false z - spectrum M true z =
      (2-X z) * (value (cutPoly q true) (X z) - value (cutPoly q false) (X z)))
    {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (i : Fin n) (hi : X u = q i) :
    ∀ t, ¬optimal M.G t u := by
  let B (z : ℝ) := (2-X z) * ∏ j ∈ univ.erase i, factorAt q j z
  have hx : DifferentiableAt ℝ B u := by
    unfold B factorAt X
    fun_prop
  have hz : factorAt q i u = 0 := by simp [factorAt,hi]
  have hh : B u ≠ 0 := by
    apply mul_ne_zero (sub_pos.mpr (X_lt hu.2)).ne'
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact factor_ne q j (by rw [hi]; exact_mod_cast hq.ne (mem_erase.mp hj).1.symm)
  have hder : HasDerivAt X (X u*log 2) u := by
    unfold X; simpa only [one_mul] using
      ((((hasDerivAt_id' u).mul_const (log 2))).exp)
  have hfactor := (hder.sub_const (q i : ℝ)).const_mul ((q i).den:ℝ)
  have he (z : ℝ) : spectrum M false z - spectrum M true z = B z * factorAt q i z := by
    rw [hm,(cut q z).1,(cut q z).2,sub_zero]
    unfold B
    rw [mul_assoc,prod_erase_mul _ _ (mem_univ i)]
  have hd := hx.hasDerivAt.fun_mul hfactor
  change HasDerivAt (fun z => B z * factorAt q i z)
    (deriv B u * factorAt q i u + _) u at hd
  rw [hz,mul_zero,zero_add] at hd
  have heq := sub_eq_zero.mp ((he u).trans (by rw [hz,mul_zero]))
  have hpos : 0 < (↑(q i).den : ℝ) * (X u * log 2) :=
    mul_pos (by exact_mod_cast (q i).den_pos) (mul_pos (exp_pos _) (log_pos (by norm_num)))
  apply not_exposed M hu heq (mul_ne_zero hh hpos.ne')
  simp_rw [he]
  exact hd

end Covers.Product.Column
