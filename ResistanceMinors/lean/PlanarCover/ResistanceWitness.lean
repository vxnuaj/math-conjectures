module
public import PlanarCover.ResistanceBoost
public import PlanarCover.MinorLimit
/-! Checks that the exact series calculation, the two-pole invariant,
the old distance and the bounded base order hold for the same graph. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Strip
variable {u k : ℕ}

theorem Bands.boosted_values (h : 4 ≤ u) (le : 2*(2*u)^3+2 ≤ k) :
    let q := 2*(u:ℚ)
    let a := c (4*(2*u))
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : W → Finset W),
      SimpleConnected H ∧ Excludes H (k+1) ∧ InFamily H k ∧
      ∃ x y, x ≠ y ∧ distance H x y = 2*u+3 ∧
        resistance H x y = ((4/(a*q^3) + 4/q^5 + (q-1)/q^4 : ℚ) : ℝ) ∧
        resistance H x y ≤ ((3/q^3:ℚ):ℝ) := by
  classical
  let j := 2*u+2
  let r := rank (j+1) (wide u)
  let V := Pts (j+1) (wide u)
  have hi (x : V) : r x ≤ j+1 := Nat.le_of_lt_succ x.1.isLt
  have lo (i : ℕ) (l : i ≤ j+1) : (part r i).Nonempty :=
    card_pos.mp ((wide_pos h i).trans_eq (width (j+1) (wide u) i l).symm)
  obtain ⟨a,ha⟩ := card_eq_one.mp
    ((width (j+1) (wide u) 0 (by omega)).trans (wide_out u).1)
  obtain ⟨b,hb⟩ := card_eq_one.mp
    ((width (j+1) (wide u) (j+1) le_rfl).trans (wide_out u).2)
  have sc := simple r lo hi a ha
  have p : 1 < j := by unfold j; omega
  have hk : 2 ≤ k := by omega
  have size : Fintype.card V ≤ k := (wide_order u).trans_le le
  obtain ⟨W,fw,dw,H,i,m,_,z⟩ := plant_exact sc hk size (4*(2*u)) _ _
    (end_edges p ha hb).1
  obtain ⟨t,s⟩ := m.sound hk
  obtain ⟨d,v⟩ := reduced_series hi p (width _ _) (fun i _ => wide_pos h i) ha hb t z
  have ne : i b ≠ i a := by
    intro e
    have h0 := (member r 0 a).mp (by rw [ha];simp)
    have h1 := (member r (j+1) b).mp (by rw [hb];simp)
    rw [z.inj e,h0] at h1
    omega
  refine ⟨W,fw,dw,H,t,s,m,i b,i a,ne,d,v.trans ?_,v.trans_le ?_⟩
  · exact congrArg (fun q : ℚ => (q:ℝ)) (wide_value h)
  exact Rat.cast_le.mpr (wide_sum h)

namespace Strip

theorem all_labels {V : Type} [Fintype V] [DecidableEq V]
    {d : Net V} {L : List (V × V)} (hk : 2 ≤ k) (h : Raised k d L) :
    Controls d L (allowance k) := by
  have u : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact h.control hk (by linarith only [allowance_lower k,u]) (base_controls (by omega))

lemma tips_lower (n : ℕ) : n ≤ tips n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [tips]; omega

theorem unbounded_order (hk : 2 ≤ k) (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : W → Finset W),
      InFamily H k ∧ n ≤ Fintype.card W ∧ ∃ x y : W, x ≠ y := by
  let G := (seed (show true ≠ false by decide)).G
  have sc : SimpleConnected G := by
    have h := seed_safe (show true ≠ false by decide)
    exact (full h (by decide)).1
  have edge : ∀ x ∈ ({true} : Finset Bool), (fun _ => false) x ∈ G x := by decide
  obtain ⟨W,fw,dw,H,i,m,size,red⟩ :=
    plant_exact sc hk (by simpa using hk) n _ _ edge
  have t := tips_lower n
  exact ⟨W,fw,dw,H,m,by rw [size,card_singleton,one_mul];omega,
    i true,i false,red.inj.ne (by decide)⟩

theorem family_supremum (hk : 2 ≤ k) :
    (familyAt k).Nonempty ∧ familyOpt k ≤ optimum k ∧
    familyOpt k = sSup {v : ℝ | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (H : W → Finset W), SimpleConnected H ∧ Excludes H (k+1) ∧ InFamily H k ∧
      ∃ x y, x ≠ y ∧ v = (distance H x y:ℝ)/resistance H x y} := by
  obtain ⟨W,fw,dw,H,m,_,x,y,ne⟩ := unbounded_order hk 2
  have a : (familyAt k).Nonempty := ⟨_,W,fw,dw,H,m,x,y,ne,rfl⟩
  refine ⟨a,csSup_le a ?_,congrArg sSup ?_⟩
  · rintro _ ⟨V,fv,dv,G,l,u,v,t,rfl⟩
    obtain ⟨s,z⟩ := l.sound hk
    have b := attained (by omega : 0 < k) G s z u v t
    rwa [resistance,← div_eq_mul_inv,le_div_iff₀ (capacity_pos s t)] at b
  ext z
  constructor
  · rintro ⟨V,fv,dv,G,l,u,v,t,rfl⟩
    obtain ⟨s,q⟩ := l.sound hk
    exact ⟨V,fv,dv,G,s,q,l,u,v,t,by simp [resistance]⟩
  rintro ⟨V,fv,dv,G,_,_,l,u,v,t,rfl⟩
  exact ⟨V,fv,dv,G,l,u,v,t,by simp [resistance]⟩

end Strip
end Cover.Voltage
end
