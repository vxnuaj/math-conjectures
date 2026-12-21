import SmallCaps.BoundaryQuotes

/-! A finite list of rational triples for all displacements in a bounded
interval. Its evaluation has the actual minimum, including at ties. -/
noncomputable section
namespace SmallCaps.Grid
open Finset Real
variable {n N B : ℕ} {h : ℝ} {o : Bool}

def listQ (o : Bool) (N : ℕ) : Finset QuoteQ :=
  (range (N+1)).biUnion fun n =>
    (univ.filter fun b : Fin n → Fin (N+1) =>
      0 < chargeQ (fun i => (b i).val) ∧ ∀ i, 2 ≤ (b i).val).image
      (fun b => quoteQ o (fun i => (b i).val))

theorem cast_chargeQ (β : Fin n → ℕ) : (chargeQ β : ℝ) = H β := by
  simp [chargeQ,H,excess,charge]

theorem mem_listQ {c : QuoteQ} (hc : c ∈ listQ o N) :
    ∃ (n : ℕ) (β : Fin n → ℕ), c = quoteQ o β ∧ 0 < H β ∧
      n ≤ N ∧ ∀ i, 2 ≤ β i ∧ β i ≤ N := by
  obtain ⟨n,hn,hc⟩ := mem_biUnion.mp hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  obtain ⟨hp,hg⟩ := (mem_filter.mp hb).2
  refine ⟨n,fun i => (b i).val,rfl,?_,Nat.le_of_lt_succ (mem_range.mp hn),
    fun i => ⟨hg i,Nat.le_of_lt_succ (b i).isLt⟩⟩
  rw [← cast_chargeQ]
  exact_mod_cast hp

theorem quote_mem (β : Fin n → ℕ) (hp : 0 < H β) (hg : ∀ i, 2 ≤ β i)
    (hn : H β ≤ N) (o : Bool) : quoteQ o β ∈ listQ o N := by
  obtain ⟨hl,hu⟩ := label_bound β hg
  have hm : n ≤ N := by
    exact_mod_cast (show (n:ℝ) ≤ N by linarith only [hl,hn,Nat.cast_nonneg (α:=ℝ) n])
  have hb (i : Fin n) : β i ≤ N := by exact_mod_cast (hu i).trans hn
  let b : Fin n → Fin (N+1) := fun i => ⟨β i,Nat.lt_succ_of_le (hb i)⟩
  rw [← cast_chargeQ] at hp
  exact mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le hm),
    mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,by exact_mod_cast hp,hg⟩,rfl⟩⟩

theorem listQ_attained {c : QuoteQ} (hc : c ∈ listQ o N) :
    ∃ (m : ℕ) (γ : Fin m → ℕ) (v : Vec m), Pattern γ v ∧ (∀ i, 2 ≤ γ i) ∧
      ∀ h, tariff o γ v h = quoteAt o c h := by
  obtain ⟨m,γ,rfl,hp,_,hg⟩ := mem_listQ hc
  obtain ⟨v,hv,he⟩ := quote_attained hp o
  exact ⟨m,γ,v,hv,fun i => (hg i).1,he⟩

def listBound (B : ℕ) := 2*(50+B^2+B)

theorem boundary_bounded (o : Bool) (hh : |h| ≤ B) :
    boundary o h < (listBound B:ℝ)/2 := by
  have hp := boundary_spike (le_refl 2) o h
  have ht := (abs_le.mp hh).1
  have hu := (abs_le.mp hh).2
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  have hb : |144-h| ≤ 144+B := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold listBound
  push_cast
  apply hp.trans_lt
  cases o <;> norm_num [charge,leverage] <;>
    linarith only [hs,hb,sq_nonneg h,Nat.cast_nonneg (α:=ℝ) B]

theorem listQ_below (hh : |h| ≤ B) {z : ℝ} (hz : boundary o h < z) :
    ∃ c ∈ listQ o (listBound B), quoteAt o c h < z := by
  obtain ⟨_,⟨m,β,w,hp,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (tariffs_nonempty o h)
    (lt_min hz (boundary_bounded o hh))
  obtain ⟨n,γ,hg,he,hq⟩ := hp.compress o h
  have ht : H β/2 ≤ tariff o β w h := by
    have hn := hp.pos
    have hm := moment_positive w
    unfold tariff
    split <;> exact le_add_of_le_of_nonneg (by linarith only [hn]) (by positivity)
  have hn : H γ ≤ listBound B := by
    rw [he]
    linarith only [ht,(lt_min_iff.mp hu).2]
  exact ⟨_,quote_mem γ (he.symm ▸ hp.pos) hg hn o,hq.trans_lt (lt_min_iff.mp hu).1⟩

theorem boundary_finite (o : Bool) (hh : |h| ≤ B) :
    IsLeast ((listQ o (listBound B)).image fun c => quoteAt o c h : Finset ℝ)
      (boundary o h) := by
  have hl {c : QuoteQ} (hc : c ∈ listQ o (listBound B)) : boundary o h ≤ quoteAt o c h := by
    obtain ⟨_,_,_,hp,_,he⟩ := listQ_attained hc
    exact (hp.upper o h).trans_eq (he h)
  obtain ⟨c,hc,_⟩ := listQ_below hh (lt_add_one (boundary o h))
  obtain ⟨d,hd,hm⟩ := exists_min_image _ (fun q => quoteAt o q h) ⟨c,hc⟩
  have he : quoteAt o d h = boundary o h := by
    apply le_antisymm _ (hl hd)
    by_contra! ht
    obtain ⟨q,hq,he⟩ := listQ_below hh ht
    exact he.not_ge (hm q hq)
  refine ⟨mem_image.mpr ⟨d,hd,he⟩,?_⟩
  intro _ hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  exact hl hq

theorem boundary_attained (o : Bool) (h : ℝ) :
    ∃ (m : ℕ) (γ : Fin m → ℕ) (v : Vec m), Pattern γ v ∧ (∀ i, 2 ≤ γ i) ∧
      tariff o γ v h = boundary o h := by
  obtain ⟨B,hB⟩ := exists_nat_gt |h|
  obtain ⟨c,hc,he⟩ := mem_image.mp (boundary_finite o hB.le).1
  obtain ⟨m,γ,v,hv,hg,ht⟩ := listQ_attained hc
  exact ⟨m,γ,v,hv,hg,(ht h).trans he⟩

end SmallCaps.Grid
