import Covering.IdleRows
import Covering.Short

/-! A list of d initial symbols and d cosets suffices even with all
per-letter sums in the label. The ambient dimension disappears. -/
open Finset Classical
noncomputable section
namespace Cube.Idle

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V]
    [DecidableEq V] [Binary V] [Fintype V] {q d l r R : ℕ} [NeZero q]
    {A : Cell I q} {g full : Bool} {v : I → V}

def packet (v : I → V) (g full : Bool) (d l : ℕ) (A : Cell I q) :=
  (univ : Finset (Finset (Mark V q))).filter fun U =>
    ∃ (D : Finset I) (x : I → Fin q), D.card=d ∧ A ∈ row D x l ∧ anchor D A ∧
      Indep v (support D x) ∧ U = testsOn v g full D x l

lemma count_lists (v : I → V) (A : Cell I q) (g full : Bool) (d l : ℕ) :
    (packet v g full d l A).card ≤
      (pool (lower v (plain A))).card^d*(q+1)^d := by
  let U := packet v g full d l A
  have h (Y : ↥U) := (mem_filter.mp Y.property).2
  choose D x hd ha ha' _ he using h
  choose e hE using fun Y => enumerate (hd Y)
  let K := pool (lower v (plain A))
  let F := fun Y : ↥U => ((fun j => (⟨actual (lower v (plain A)) v (e Y) j,
      mem_image_of_mem _ (mem_univ _)⟩ : ↥K)), cut (e Y) A)
  have inj : Function.Injective F := by
    intro Y Z eq
    have hu : cut (e Y) A = cut (e Z) A := congrArg Prod.snd eq
    have hw : actual (lower v (plain A)) v (e Y) = actual (lower v (plain A)) v (e Z) := by
      funext j
      exact congrArg Subtype.val (congrFun (congrArg Prod.fst eq) j)
    apply Subtype.ext
    rw [he Y,he Z]
    exact Subset.antisymm
      (test_subset g full (ha' Y) (ha' Z) (ha Y) (ha Z) (hd Z) (hE Y) (hE Z) hw hu)
      (test_subset g full (ha' Z) (ha' Y) (ha Z) (ha Y) (hd Y) (hE Z) (hE Y) hw.symm hu.symm)
  have hc := Fintype.card_le_of_injective F inj
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Cell,U,K] using hc

lemma list_bound (hV : Fintype.card V = 2^r)
    (hb : r + (Nat.log 2 q+1) ≤ R + (bottom (plain A)).card) (l d : ℕ) :
    (packet v g full d l A).card ≤ 2^((R + (Nat.log 2 q+1))*d) := by
  rcases eq_empty_or_nonempty (packet v g full d l A) with h|⟨Y,hY⟩
  · rw [h,card_empty]; exact Nat.zero_le _
  obtain ⟨D,x,_,ha,hA,hI,_⟩ := (mem_filter.mp hY).2
  have hi : Indep v (bottom (plain A)) := by
    rw [anchor_base hA ha]
    exact hI.mono subset_union_left
  have hq : q+1 ≤ 2^(Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  apply (count_lists v A g full d l).trans
  rw [pow_mul,pow_add,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Focus.pool_pow hi hV hb) d)
    (Nat.pow_le_pow_left hq d)

end Cube.Idle
