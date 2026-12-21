module
public import PlanarCover.ReserveBase
/-! Leading constant for all outputs, including arbitrary choices
of starting graph, marks, insertion order, depths, and terminals. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Strip
open Finset Five Filter Topology
variable {V : Type} [Fintype V] [DecidableEq V] {d : Net V} {k : ℕ}
    {G : V → Finset V} {a b : V}

lemma price_cap (sc : SimpleConnected d.G) (ne : a ≠ b) (f : V → ℚ) :
    (price d [] f a b:ℝ) * capacity d.G a b ≤ 1 := by
  let u := f a - f b
  have p := capacity_pos sc ne
  have en : 2*capacity d.G a b*(u:ℝ)^2 ≤ (E d.G f:ℝ) := by
    by_cases z : u = 0
    · rw [z,Rat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,cast_energy]
      exact realE_nn _
    let j := fun v => f v-f b
    have c := cap_le (G := d.G) (a := a) (b := b) (f := fun v => j v/u)
      (div_self z) (by simp [j])
    have e : E d.G j = E d.G f := by simp [j,E]
    rw [scale,e] at c
    push_cast at c
    exact (le_div_iff₀ (sq_pos_of_ne_zero (by exact_mod_cast z))).mp c
  have h := mul_le_mul_of_nonneg_right en p.le
  have q := sq_nonneg ((u:ℝ)*capacity d.G a b-1)
  unfold u at h q
  rw [price,marked,toll]
  push_cast at *
  linarith only [h,q]

theorem InFamily.upper (hk : 2 ≤ k) (H : InFamily G k) (ne : a ≠ b) :
    (distance G a b:ℝ)*capacity G a b ≤ allowance k := by
  have sc := (H.sound hk).1
  obtain ⟨d,rfl,l,z⟩ := H
  have c : 8 ≤ allowance k := le_trans
    (by have : (2:ℝ) ≤ k := by exact_mod_cast hk
        linarith) (allowance_lower k)
  obtain ⟨f,m⟩ := z.control hk c (base_controls (by omega)) (fun x => distance d.G x b)
    (fun u v j => Slabs.next_dist sc ((d.sym _ _).mp j) b)
    a (l.symm ▸ mem_univ a) b (l.symm ▸ mem_univ b)
  have h : distance d.G b b = 0 := Nat.eq_zero_of_le_zero
    ((Slabs.within sc).mp (center d.G b 0))
  rw [h,Nat.cast_zero,sub_zero] at m
  linarith only [mul_le_mul_of_nonneg_right m (capacity_pos sc ne).le,
    mul_le_mul_of_nonneg_left (price_cap sc ne f) (show 0 ≤ allowance k by linarith only [c])]

def familyAt (k : ℕ) : Set ℝ := {v | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
  (H : W → Finset W), InFamily H k ∧ ∃ x y, x ≠ y ∧ v = (distance H x y:ℝ)*capacity H x y}

def familyOpt (k : ℕ) := sSup (familyAt k)

theorem family_bounds (hk : 1600 ≤ k) :
    endCoefficient*(k:ℝ)^(4/3:ℝ)-2*k ≤ familyOpt k ∧
    familyOpt k ≤ endCoefficient*(k:ℝ)^(4/3:ℝ)+8*k := by
  have up (v) (m : v ∈ familyAt k) : v ≤ allowance k := by
    obtain ⟨W,fw,dc,H,z,x,y,ne,rfl⟩ := m
    exact z.upper (by omega) ne
  constructor
  · refine end_envelope hk ?_
    intro u j l
    obtain ⟨W,fw,dc,H,z,_,v,x,y,i,q,m⟩ := Bands.boosted j l
    have mem : (distance H x y:ℝ)*capacity H x y ∈ familyAt k := ⟨W,fw,dc,H,v,x,y,i,rfl⟩
    refine le_trans ?_ (le_csSup ⟨_,up⟩ mem)
    have d : 2*(u:ℝ)+3 ≤ distance H x y := by exact_mod_cast q
    linarith only [mul_le_mul_of_nonneg_right d (capacity_pos z i).le,
      mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*(u:ℝ)+3)]
  obtain ⟨W,fw,dc,H,_,_,v,x,y,i,_⟩ := Bands.boosted (u := 4) le_rfl
    (show 2*(2*4)^3+2 ≤ k by omega)
  exact csSup_le ⟨_,W,fw,dc,H,v,x,y,i,rfl⟩ up

theorem family_limit :
    Tendsto (fun k : ℕ => familyOpt k/(k:ℝ)^(4/3:ℝ)) atTop (𝓝 endCoefficient) := by
  have a : Tendsto (fun _ : ℕ => endCoefficient) atTop (𝓝 endCoefficient) := tendsto_const_nhds
  have t := a.sub (small_remainder.const_mul 2)
  have u := a.add (small_remainder.const_mul 8)
  rw [mul_zero,sub_zero] at t
  rw [mul_zero,add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t u ?_ ?_
  · filter_upwards [eventually_ge_atTop 1600] with n hn
    have v : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have p : (0:ℝ) < (n:ℝ)^(4/3:ℝ) := by positivity
    rw [le_div_iff₀ p,sub_mul,mul_assoc 2,div_mul_cancel₀ _ p.ne']
    exact (family_bounds hn).1
  · filter_upwards [eventually_ge_atTop 1600] with n hn
    have v : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have p : (0:ℝ) < (n:ℝ)^(4/3:ℝ) := by positivity
    rw [div_le_iff₀ p,add_mul,mul_assoc 8,div_mul_cancel₀ _ p.ne']
    exact (family_bounds hn).2

end Cover.Voltage.Strip
end
