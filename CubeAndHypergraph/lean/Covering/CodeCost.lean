import Covering.LiftCost
import Covering.Interpolate

/-! Trade a fraction of unused alphabet letters for a small charge for
noninjective free colors. -/
noncomputable section
open Finset
namespace Cube.Code
open Compress

variable {n q d l u v t s r k : ℕ}

lemma backup_bound (hd : 0 < d) (hs : 24336*d^10*digits q ≤ s) {A : ℝ}
    (hb : A ≤ 24336*((d-2:ℕ):ℝ)^6*digits q*t) :
    (d.choose 2:ℝ)/s * A ≤ t/(d:ℝ)^2 := by
  have zp : 0 < digits q := Nat.succ_pos _
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have de : (d.choose 2:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow ..
  have he : 24336*(d:ℝ)^10*digits q ≤ s := by exact_mod_cast hs
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
  calc
    _ ≤ ((d:ℝ)^2/s)*(24336*(d:ℝ)^6*digits q*t) := by gcongr; omega
    _ = 24336*(d:ℝ)^10*digits q*t/(s*d^2) := by field_simp
    _ ≤ (s:ℝ)*t/(s*d^2) := by gcongr
    _ = _ := by field_simp

variable [NeZero q] [NeZero r] [NeZero k]

theorem transfer (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n) (ht : 0 < t)
    (hu : t ≤ number q (d-2) (l-2)) (hr : r*k ≤ q)
    (hv : v ≤ k^(d-l)) (he : u ≤ number r d l) (hg : t ≤ u*v)
    (hs : 24336*d^10*digits q ≤ s) (hc : ∀ f : Fin n → Fin s, available f (d-l) k) :
    fee q n d l t ≤ ((q:ℝ)^(d-l)/((r:ℝ)*k)^(d-l)) * fee r n d l u*v + t/(d:ℝ)^2 := by
  have dp : 0 < d := by omega
  have zp : 0 < digits q := Nat.succ_pos _
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs
  haveI : NeZero s := ⟨sp.ne'⟩
  obtain ⟨f,hf⟩ := coloring (Fin n) (Fin s)
  rw [Fintype.card_fin,Fintype.card_fin] at hf
  have hnu := hu.trans (pair_le q hl hd.le)
  obtain ⟨S,hS,hi,hc'⟩ := good (hd.le.trans hn) hr
    ((density_bound hn hd.le he).mp le_rfl) (hc f) hv
  rw [layer_card,Fintype.card_fin] at hc'
  obtain ⟨T,hT,hb,hj⟩ := backup f hf hl (hd.le.trans hn) hu
  have hj' := backup_cost sp hl (hd.le.trans hn) hj
  have hf' := backup_bound dp hs (Alphabet.interpolate (n:=n-2) hq (by omega) (by omega) ht hu)
  have hp : 0 < (number q d l:ℝ) := Nat.cast_pos.mpr (number_pos hd.le)
  rw [fee,mul_comm,← le_div_iff₀ hp,density_bound hn hd.le hnu]
  refine ⟨S ∪ T,union_subset hS hT,?_,?_⟩
  · intro D hD x
    by_cases b : Set.InjOn f ↑D
    · exact (hg.trans (hi D hD b x)).trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))
    exact (hb D hD b x).trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
  rw [layer_card,Fintype.card_fin,div_mul_eq_mul_div,le_div_iff₀ hp,add_mul,mul_comm]
  apply le_trans (b := (number q d l:ℝ)*S.card + (number q d l:ℝ)*T.card) _
    (add_le_add _ (hj'.trans (mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg _))))
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le S T) hp.le
  apply (mul_le_mul_of_nonneg_left hc' hp.le).trans
  have rp : 0 < r := NeZero.pos _
  have kp : 0 < k := NeZero.pos _
  simp only [fee,number,Nat.cast_mul,Nat.cast_pow,mul_pow]
  apply le_of_eq
  field_simp

end Cube.Code
