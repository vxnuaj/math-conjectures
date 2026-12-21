import Covering.SparseSample

/-! Simple uniform hypergraphs with no three edges on 2r vertices
and maximum r-partite fraction arbitrarily close to r!/r^r. -/
open Finset Classical
noncomputable section
namespace Covers.Partite

variable {E I W V : Type} [Fintype E] [Fintype I] [Fintype W] [Fintype V]
    {r n m k : ℕ} {G : E → Finset W} {ε : ℝ}

omit [Fintype W] [Fintype I] [Fintype V] in
lemma wide_injective [DecidableEq W] (hG : ∀ i, (G i).card = r) (hw : wide G r)
    (hm : 2 < Fintype.card E) : Function.Injective G := by
  intro i j h
  by_contra hij
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset E).card < univ.card by rw [card_univ]; exact card_le_two.trans_lt hm)
  simp only [mem_insert,mem_singleton,not_or] at hu
  have he := hw i j u hij (Ne.symm hu.1) (Ne.symm hu.2)
  rw [h,union_self] at he
  have hl := card_union_le (G j) (G u)
  rw [hG,hG] at hl
  omega

omit [Fintype V] in
lemma reindex_le (e : I → E) (he : Function.Injective e) (G : E → Finset W) (r : ℕ) :
    best (G ∘ e) r ≤ best G r := by
  apply best_le
  intro f
  apply le_trans _ (bound G f)
  apply card_le_card_of_injOn e _ he.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

lemma retained_simple (hr : 3 ≤ r) (hm : 6 ≤ m) {w : Draw n r m}
    (hp : 0 < ε) (hs : ε ≤ 1/8) (hw : waste w < ε*(m:ℝ)) (hf : fees ε w < 1) :
    ∃ b : ℕ, m < 2*b ∧ b ≤ m ∧ 2 < b ∧ ∃ G : Fin b → Finset (Fin n),
      Function.Injective G ∧ (∀ i, (G i).card = r) ∧ wide G r ∧
        (best G r:ℝ) < (chance r + 3*ε)*b := by
  let E := ↥(retained w)
  let e := (Fintype.equivFin E).symm
  have hE : Fintype.card E = (retained w).card := Fintype.card_coe _
  have hm' : m < 2*Fintype.card E := by
    rw [hE]
    have h : (m:ℝ) < 2*((retained w).card:ℝ) := by
      linarith [retained_count hw,mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ m),
        Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast h
  have ht : Fintype.card E ≤ m := by
    rw [hE]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hs' : 2 < Fintype.card E := by omega
  have hg : ∀ i, (restrict w i).card = r := fun i => subset_size (w i.val)
  have hwide : wide (restrict w) r := safe_wide w
  refine ⟨Fintype.card E,hm',ht,hs',restrict w ∘ e,
    (wide_injective hg hwide hs').comp e.injective,fun i => hg (e i),?_,?_⟩
  · exact fun i j l hij hil hjl => hwide _ _ _ (e.injective.ne hij) (e.injective.ne hil)
      (e.injective.ne hjl)
  exact (Nat.cast_le.mpr (reindex_le e e.injective _ _)).trans_lt
    (restrict_best (by omega) hp hs hw hf)

lemma parameters (r : ℕ) (hp : 0 < ε) :
    ∃ k N : ℕ, 0 < k ∧ (r:ℝ)+2 ≤ ε^2/4*k ∧ ∀ n : ℕ, N ≤ n →
      2*r ≤ n ∧ (r:ℝ)^2 ≤ ε*n ∧ 3*(k:ℝ)^2 * scale r^3 ≤ ε*n := by
  obtain ⟨k,hk⟩ := exists_nat_ge (((r:ℝ)+2)/(ε^2/4))
  rw [div_le_iff₀ (by positivity),mul_comm] at hk
  have hk' : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hk
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨N,hN⟩ := exists_nat_ge (max ((r:ℝ)^2) (3*(k:ℝ)^2*scale r^3) / ε)
  rw [div_le_iff₀ hp,mul_comm (N:ℝ) ε] at hN
  refine ⟨k,max N (2*r),hk',hk,?_⟩
  intro n hn
  exact ⟨(max_le_iff.mp hn).2,max_le_iff.mp (hN.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (max_le_iff.mp hn).1) hp.le))⟩

/-- The rank is fixed, but *all* sufficiently large ground sets work. -/
theorem sparse (hr : 3 ≤ r) (hp : 0 < ε) :
    ∃ k N : ℕ, 0 < k ∧ ∀ n : ℕ, N ≤ n →
      ∃ b : ℕ, k*n < 2*b ∧ b ≤ k*n ∧ 2 < b ∧ ∃ G : Fin b → Finset (Fin n),
        Function.Injective G ∧ (∀ i, (G i).card = r) ∧ wide G r ∧
          (best G r:ℝ) < (chance r + ε)*b := by
  let δ := min (ε/3) (1/8)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1/8 := min_le_right _ _
  obtain ⟨k,N,hk,hk',hN⟩ := parameters r hd
  refine ⟨k,N,hk,?_⟩
  intro n hn
  obtain ⟨h1,h2,h3⟩ := hN n hn
  have hm : 6 ≤ k*n := by
    exact le_trans (by omega : 6 ≤ n) (Nat.le_mul_of_pos_left _ hk)
  obtain ⟨w,hf,hw⟩ := draw hr h1 hk' h2 h3 hd (by linarith) (by omega)
  obtain ⟨b,hb,hb',hb'',G,hi,hg,hs',ht⟩ := retained_simple hr hm hd hs hw hf
  refine ⟨b,hb,hb',hb'',G,hi,hg,hs',ht.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [show δ ≤ ε/3 from min_le_left _ _])
    (Nat.cast_nonneg _)

end Covers.Partite
