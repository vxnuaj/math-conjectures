import SmallCaps.MassFloors

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def mix {α : Type*} (j m : ℕ) (u v : α) : Fin (j+m) → α :=
  fun i => if (i:ℕ) < j then u else v

theorem mix_sum {α M : Type*} [AddCommMonoid M]
    (j m : ℕ) (f : α → M) (u v : α) :
    ∑ i, f (mix j m u v i)=j • f u + m • f v := by
  rw [Fin.sum_univ_add]
  simp [mix]

def ripple (j m : ℕ) : Vec (j+m) := mix j m 1 0

theorem ripple_moment (m : ℕ) : moment (ripple 2 m)=1 := by
  let S := univ.filter fun i : Fin (2+m) => (i:ℕ)<2
  have hs : S.card=2 := by
    rw [show S=univ.filter (fun i : Fin (2+m) => (i:ℕ)<2) from rfl,card_filter]
    change (∑ i, mix 2 m (1:ℕ) 0 i) = 2
    simpa using mix_sum 2 m id (1:ℕ) 0
  have hl (x : Cube (2+m)) : lin (ripple 2 m) x=block S (fun _ => 1) x := by
    simp [lin,block,ripple,mix,S,sum_filter,sg]
  simp_rw [moment,hl]
  rw [block_law _ _ (fun x => |x|),hs]
  norm_num [bin,sum_range_succ,Nat.choose]

theorem mix_norm (j m : ℕ) (b : ℝ) : normSq (mix j m b 1) = j*b^2 + m := by
  rw [normSq,mix_sum j m (fun x : ℝ => x^2) b 1]; simp

theorem mix_four (j m : ℕ) (b : ℝ) : fourth (mix j m b 1) = j*b^4 + m := by
  rw [fourth,mix_sum j m (fun x : ℝ => x^4) b 1]; simp

theorem mix_size (j m l : ℕ) : size (mix j m l 1) = j*l^2+m := by
  rw [size,mix_sum j m (fun x : ℕ => x^2) l 1]; simp

theorem mix_excess (j m l : ℕ) : H (mix j m l 1)=j*charge l := by
  simpa [H,excess,show charge 1=0 by norm_num [charge]] using mix_sum j m charge l 1

theorem mix_parity (hk : QI.parity o k) (hm : m+j*l^2=k+j*(l^4-l^2)) :
    phaseParity o (lift (mix j m l 1)) := by
  have hq : Even (l^4-l^2) := by
    have hh : l^2 ≤ l^4 := by
      cases l
      · norm_num
      exact Nat.pow_le_pow_right (by omega) (by decide)
    rw [Nat.even_sub hh,Nat.even_pow,Nat.even_pow]
    simp
  have he : Even (j*l+m) ↔ Even k := by
    have hh : Even (m+j*l^2) ↔ Even k := by
      rw [hm,Nat.even_add]
      simp [Even.mul_left hq]
    rw [Nat.even_add,mul_comm j (l^2),Nat.even_mul,Nat.even_pow] at hh
    rw [add_comm,Nat.even_add,mul_comm j l,Nat.even_mul]
    simpa using hh
  have hi : (∑ i, lift (mix j m l 1) i)=((j*l+m:ℕ):ℤ) := by
    simpa [lift] using mix_sum j m (fun a : ℕ => (a:ℤ)) l 1
  rw [phaseParity,hi]
  cases o
  · exact (Int.even_coe_nat _).mpr (he.mpr hk)
  exact (Int.odd_coe_nat _).mpr (Nat.not_even_iff_odd.mp
    (fun hc => Nat.not_even_iff_odd.mpr hk (he.mp hc)))

def filler (k j l : ℕ) := k+j*(l^4-2*l^2)

theorem filler_eq (k j : ℕ) (hl : 2 ≤ l) :
    filler k j l + j*l^2=k+j*(l^4-l^2) := by
  have hp := Nat.pow_le_pow_left hl 2
  have hh : 2*l^2 ≤ l^4 := by
    rw [show l^4 = l^2*l^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [filler,add_assoc,← mul_add]
  congr 2
  omega

theorem filler_cast (k j : ℕ) (hl : 2 ≤ l) :
    (filler k j l:ℝ) + j*(l:ℝ)^2=k+j*charge l := by
  have hh : l^2 ≤ l^4 := by exact Nat.pow_le_pow_right (by omega) (by decide)
  have ht := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (filler_eq k j hl)
  push_cast [Nat.cast_sub hh] at ht
  exact ht

end SmallCaps.Grid

