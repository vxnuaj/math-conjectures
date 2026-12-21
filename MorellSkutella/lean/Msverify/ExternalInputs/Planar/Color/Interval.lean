/-
The two order properties of Traub, Vargas Koch and Zenklusen,
arXiv:2308.02651v1, Lemmas 2.3 and 2.14, from a noncrossing
path partition and parity on rotations. See Color.md.
-/
import Msverify.ExternalInputs.Planar.Color.Transport
import Msverify.ExternalInputs.Planar.Rounding.Basic

namespace Msverify.Planar.Color

open Finset

variable {V S J : Type*} [LinearOrder J]
    {loc : S → V} {ord : S → ℕ} {mate : S → S}
    {s : V} {dest : J → V} (P : Paths loc ord mate s dest)

namespace Paths

variable [Fintype S] [DecidableEq V] {u v w : V} {p q i j : J}

include P in
/-- Two different destinations cannot alternate around the source. -/
theorem nonInterleaving (h : Plane loc ord mate) : NonInterleaving dest := by
  intro a b c d hab hbc hcd hac hbd
  by_contra hn
  have hc : P.vis (dest a) c := hac.symm ▸ P.dst c
  obtain ⟨D⟩ := P.trace_exists h (P.dst a) hc (hab.trans hbc).ne (P.ne a)
  have same {j : J} (ha : a ≠ j) (hc' : c ≠ j) (hne : dest a ≠ dest j) :
      D.start j = D.finish j := by
    apply D.unchanged ha hc'
    intro hj
    have stops {z : S} (hz : loc z = dest a) (hg : P.gap (dest a) a c z) :
        ∃ k, dest k = dest a ∧ P.out (dest a) k = z :=
      P.stops _ ⟨a, rfl, rfl⟩ ⟨c, hac.symm, rfl⟩ hz hg
    constructor
    · intro hg
      obtain ⟨k, hk, he⟩ := stops (P.inLoc hj D.hs) hg
      exact P.out_ne_in (hk ▸ P.dst k) hj D.hs he
    · intro hg
      obtain ⟨k, hk, he⟩ := stops (P.outLoc hj) hg
      exact hne (hk.symm.trans (congrArg dest (P.out_inj (hk ▸ P.dst k) hj he)))
  have had := (hab.trans hbc).trans hcd
  have eq := (same hab.ne hbc.ne' hn).trans ((D.same_stop hbd).trans
    (same had.ne hcd.ne (fun e => hn (e.trans hbd.symm))).symm)
  rw [D.start_eq, D.start_eq, bit_true hab, bit_false hbc.not_gt, bit_true had, bit_true hcd,
    two, add_zero, add_zero] at eq
  exact one_ne_zero (add_left_cancel (eq.trans (add_zero _).symm))

private theorem plus_one : ∀ x y : ZMod 2, x ≠ y → x + 1 = y := by decide

private theorem inside (hp : p ≠ j) (hq : q ≠ j) :
    bit (p < j) + bit (q < j) = bit (min p q < j ∧ j < max p q) := by
  rcases lt_or_gt_of_ne hp with h | h <;> rcases lt_or_gt_of_ne hq with k | k
  · rw [bit_true h, bit_true k, two, bit_false (fun e => (max_lt h k).not_gt e.2)]
  · rw [bit_true h, bit_false k.not_gt, add_zero,
      bit_true ⟨lt_of_le_of_lt (min_le_left _ _) h, k.trans_le (le_max_right _ _)⟩]
  · rw [bit_false h.not_gt, bit_true k, zero_add,
      bit_true ⟨lt_of_le_of_lt (min_le_right _ _) k, h.trans_le (le_max_left _ _)⟩]
  · rw [bit_false h.not_gt, bit_false k.not_gt, zero_add,
      bit_false (fun e => (lt_min h k).not_gt e.1)]

variable [Fintype J]

private theorem side {P : Paths loc ord mate s dest} (D : P.Trace v p q) (r : ZMod 2) :
    ∃ T : Finset J, Circular T ∧ ∀ j, j ∈ T ↔ p = j ∨ q = j ∨ D.start j ≠ r := by
  classical
  let T := univ.filter (fun j => p = j ∨ q = j ∨ D.start j ≠ r)
  have mt (j : J) : j ∈ T ↔ p = j ∨ q = j ∨ D.start j ≠ r := by simp [T]
  refine ⟨T, ?_, mt⟩
  have endpoint (j : J) (hp : p ≠ j) (hq : q ≠ j) :
      j ∈ T ↔ D.b s + bit (min p q < j ∧ j < max p q) ≠ r := by
    rw [mt, D.start_eq, inside hp hq, or_iff_right hp, or_iff_right hq]
  by_cases h : D.b s = r
  · left
    have he : (T : Set J) = Set.Icc (min p q) (max p q) := by
      ext j
      rw [mem_coe, Set.mem_Icc]
      by_cases hp : p = j
      · subst j; simp [mt]
      by_cases hq : q = j
      · subst j; simp [mt]
      rw [endpoint j hp hq, h]
      have hmin : min p q ≠ j := fun e => (min_choice p q).elim
        (fun a => hp (a.symm.trans e)) (fun a => hq (a.symm.trans e))
      have hmax : j ≠ max p q := fun e => (max_choice p q).elim
        (fun a => hp (e.trans a).symm) (fun a => hq (e.trans a).symm)
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left hmin, or_iff_left hmax]
      by_cases ht : min p q < j ∧ j < max p q
      · rw [bit_true ht]
        exact iff_of_true (fun e => one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))) ht
      · rw [bit_false ht, add_zero]; exact iff_of_false (fun e => e rfl) ht
    rw [he]
    exact Set.ordConnected_Icc
  · right
    have he : ((T : Set J)ᶜ) = Set.Ioo (min p q) (max p q) := by
      ext j
      rw [Set.mem_compl_iff, mem_coe, Set.mem_Ioo]
      by_cases hp : p = j
      · subst j; simp [mt]; exact fun h => h.le
      by_cases hq : q = j
      · subst j; simp [mt]; exact fun h => h.le
      rw [endpoint j hp hq, not_ne_iff]
      by_cases ht : min p q < j ∧ j < max p q
      · rw [bit_true ht]; exact iff_of_true (plus_one _ _ h) ht
      · rw [bit_false ht, add_zero]; exact iff_of_false h ht
    rw [he]
    exact Set.ordConnected_Ioo

omit [Fintype S] [Fintype J] [DecidableEq V] in
private theorem self_interval {U : Finset J} (hc : Set.OrdConnected (U : Set J)) :
    ∃ T : Finset J, Circular T ∧ UpToBlocks dest U T :=
  ⟨U, Or.inl hc, fun _ => Or.inl fun _ _ => Iff.rfl⟩

omit [Fintype S] [Fintype J] [DecidableEq V] in
private theorem source_block {U : Finset J} (hu : ArcBlock P s w U) :
    Set.OrdConnected (U : Set J) := by
  rw [Set.ordConnected_iff]
  intro x hx y hy _ j hj
  rcases hj.1.eq_or_lt with e | h₁
  · exact e ▸ hx
  rcases hj.2.eq_or_lt with e | h₂
  · exact e.symm ▸ hy
  have hb : Between (ord (P.out s x)) (ord (P.out s y)) (ord (P.out s j)) :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (P.mono h₁), (P.mono h₂).trans_le (le_max_right _ _)⟩
  obtain ⟨k, hk, he⟩ := hu.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (P.outLoc (P.src j)) hb
  exact (P.out_inj (P.src k) (P.src j) he) ▸ hk

/-- The departure block's users become a circular interval by adding
whole destination classes. No change of weights or paths is involved. -/
theorem circular (h : Plane loc ord mate) {U : Finset J} (hu : ArcBlock P v w U) :
    ∃ T : Finset J, Circular T ∧ UpToBlocks dest U T := by
  classical
  by_cases hs : v = s
  · subst v; exact self_interval (P.source_block hu)
  by_cases small : ∀ x ∈ U, ∀ y ∈ U, x = y
  · apply self_interval
    rw [Set.ordConnected_iff]
    intro x hx y hy _ j hj
    have e := small x hx y hy
    subst y
    exact (le_antisymm hj.1 hj.2) ▸ hx
  have hU : U.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at small
    exact small (by simp)
  obtain ⟨p, hp, hmin⟩ := exists_min_image U (fun j => ord (P.out v j)) hU
  obtain ⟨q, hq, hmax⟩ := exists_max_image U (fun j => ord (P.out v j)) hU
  have hv (j : J) (hj : j ∈ U) := (hu.1 j hj).1
  have hn : p ≠ q := by
    rintro rfl
    have eq (j : J) (hj : j ∈ U) : p = j :=
      P.ord_out_inj (hv _ hp) (hv _ hj) (le_antisymm (hmin _ hj) (hmax _ hj))
    exact small (fun x hx y hy => (eq x hx).symm.trans (eq y hy))
  obtain ⟨D⟩ := P.trace_exists h (hv _ hp) (hv _ hq) hn hs
  have hb {z : S} (hz : loc z = v) (hg : P.gap v p q z) :
      ∃ k ∈ U, P.out v k = z := hu.2 ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ hz hg
  have hin {j : J} (hj : P.vis v j) : ¬P.gap v p q (P.inn v j) := by
    intro hg
    obtain ⟨k, hk, he⟩ := hb (P.inLoc hj hs) hg
    exact P.out_ne_in (hv k hk) hj hs he
  obtain ⟨T, hc, ht⟩ := side D (D.b w)
  have member {j : J} (hj : j ∈ U) : j ∈ T := by
    rw [ht]
    by_cases h₁ : p = j
    · exact Or.inl h₁
    by_cases h₂ : q = j
    · exact Or.inr (Or.inl h₂)
    have hleft := (hmin j hj).lt_of_ne (fun e => h₁ (P.ord_out_inj D.hp (hv _ hj) e))
    have hright := (hmax j hj).lt_of_ne (fun e => h₂ (P.ord_out_inj D.hq (hv _ hj) e.symm))
    have hg : P.gap v p q (P.out v j) :=
      ⟨lt_of_le_of_lt (min_le_left _ _) hleft, hright.trans_le (le_max_right _ _)⟩
    have he := D.changed h₁ h₂ (show P.Step j v w from hu.1 _ hj) (hin (hv _ hj)) hg
    exact Or.inr (Or.inr (by
      rw [he]
      exact fun e => one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))))
  have outside {j : J} (hj : j ∉ U) : j ∈ T ↔ D.finish j ≠ D.b w := by
    have h₁ : p ≠ j := fun e => hj (e ▸ hp)
    have h₂ : q ≠ j := fun e => hj (e ▸ hq)
    have he : D.start j = D.finish j := by
      apply D.unchanged h₁ h₂
      intro h'
      refine ⟨hin h', ?_⟩
      intro hg
      obtain ⟨k, hk, e⟩ := hb (P.outLoc h') hg
      exact hj (P.out_inj (hv _ hk) h' e ▸ hk)
    rw [ht, or_iff_right h₁, or_iff_right h₂, he]
  refine ⟨T, hc, ?_⟩
  intro i
  by_cases allR : ∀ j, dest j = i → D.finish j = D.b w
  · left
    intro j he
    refine ⟨member, fun ht' => ?_⟩
    by_contra hj
    exact (outside hj).mp ht' (allR j he)
  · push Not at allR
    obtain ⟨j, he, hne⟩ := allR
    right; right
    intro k hk
    have hn' : D.finish k ≠ D.b w := fun e =>
      hne ((D.same_stop (he.trans hk.symm)).trans e)
    have hnk : k ∉ U := fun h' => hn' (D.downstream (show P.Step k v w from hu.1 _ h'))
    exact ⟨hnk, (outside hnk).mpr hn'⟩

end Paths
end Msverify.Planar.Color
