import SmallCaps.BoundarySteps

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-- The integer excess lies exactly on a lattice of span twelve.
Twos realize every positive multiple. -/
theorem charge_twelve (j : ℕ) : ∃ m : ℕ, charge j=12*m := by
  have ht : j^2 ≤ j^4 := by
    rcases j with _|k
    · decide
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hz : ∀ a : ZMod 12, a^4=a^2 := by decide
  have hd : 12 ∣ j^4-j^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub ht,Nat.cast_pow,Nat.cast_pow,hz,sub_self]
  obtain ⟨m,hm⟩ := hd
  refine ⟨m,?_⟩
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) hm
  rw [Nat.cast_sub ht] at he
  simpa [charge] using he

theorem excess_twelve (β : Fin n → ℕ) : ∃ m : ℕ, H β=12*m := by
  choose f hf using (fun i => charge_twelve (β i))
  refine ⟨∑ i, f i,?_⟩
  simp only [H,excess,hf,← mul_sum,Nat.cast_sum]

def nearestH (x : ℝ) : ℝ := 12*round (x/12)
def residueH (x : ℝ) : ℝ := |nearestH x-x|

theorem residue_le (x : ℝ) : residueH x ≤ 6 := by
  rw [residueH,nearestH,abs_sub_comm,
    show x-12*round (x/12)=12*(x/12-round (x/12)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12)]
  linarith only [abs_sub_round (x/12)]

theorem nearest_min (x : ℝ) (β : Fin n → ℕ) : residueH x ≤ |H β-x| := by
  obtain ⟨m,hm⟩ := excess_twelve β
  have hh := round_le (x/12) (m:ℤ)
  rw [Int.cast_natCast] at hh
  rw [residueH,nearestH,hm,abs_sub_comm,abs_sub_comm _ x,
    show x-12*round (x/12)=12*(x/12-round (x/12)) by ring,
    show x-12*m=12*(x/12-m) by ring,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem twin_fill (hh : 2*charge k ≤ x) :
    ∃ j : ℕ, nearestH x=2*charge k+12*j := by
  obtain ⟨m,hm⟩ := charge_twelve k
  let r := round (x/12)
  have hs : 2*(m:ℤ) ≤ r := by
    rw [show r=⌊x/12+1/2⌋ from round_eq _]
    apply Int.le_floor.mpr
    push_cast
    linarith only [hh,hm]
  refine ⟨(r-2*m).toNat,?_⟩
  have hz : (((r-2*m).toNat:ℕ):ℝ)=(r:ℝ)-2*m := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hs)]
    push_cast
    rfl
  change 12*(r:ℝ)=_
  linarith only [hz,hm]

theorem twin_bound (hk : 2 ≤ k) (hh : 2*charge k ≤ x) (h : ℝ) :
    boundary false h ≤ 4/3*nearestH x+|nearestH x^2-h|/(2*leverage k) := by
  obtain ⟨j,hj⟩ := twin_fill hh
  let d : Fin (lengthPair j 0+2) → ℕ := Fin.cons k (Fin.cons k (fun _ => 2))
  have hm := lever_bounds hk
  have hc : H d=nearestH x := by
    simp [H,d,excess,Fin.sum_univ_succ,hj]
    simp [lengthPair,pick,charge]
    ring
  have hl : linearTerm d (duo j 0)=2*leverage k/√2 := by
    simp [d,linearTerm,duo,leverage,orient,Fin.sum_univ_succ]
    ring
  have hb : √(2:ℝ) ≤ 2 := by norm_num [sqrt_le_iff]
  have hp : Pattern d (duo j 0) := by
    refine ⟨by rw [hc,hj]; linarith only [hm.1,Nat.cast_nonneg (α:=ℝ) j],duo_unit _ _,?_⟩
    rw [hl]
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hm.2,hb]
  apply (hp.upper false h).trans
  have he : 0 < leverage k := by linarith only [hm.2]
  simp only [tariff,Bool.false_eq_true,if_false,hc,hl,duo_moment,
    abs_of_pos (show 0 < 2*leverage k/√2 by positivity)]
  exact le_of_eq (by field_simp)

end SmallCaps.Grid

