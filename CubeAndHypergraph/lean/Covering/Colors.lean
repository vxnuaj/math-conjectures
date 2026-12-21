import Covering.Rigidity

/-! The private-color construction with an explicit finite deficit.
Colors on the one-star layer alone enter the count. -/
open Finset Classical Real
noncomputable section
namespace Cube.Graph
variable {n d : ℕ}

def paint (S : Finset (Cell (Fin n) 2)) (P : Cell (Fin n) 2) :=
  if P ∈ S then none else some P

lemma obstruction {S : Finset (Cell (Fin n) 2)} (h : meet S d 1 2)
    (f : Word d 2 ↪ Word n 2) (hf : Copy f) : ¬ Set.InjOn (paint S) (edges f) := by
  obtain ⟨D,hd,_,hs⟩ := rigid hf
  obtain ⟨P,hp,Q,hq,hne⟩ := one_lt_card.mp (h D hd (f 0))
  intro hi
  exact hne (hi (hs (mem_inter.mp hp).2) (hs (mem_inter.mp hq).2)
    (by simp [paint,(mem_inter.mp hp).1,(mem_inter.mp hq).1]))

lemma paint_count {S : Finset (Cell (Fin n) 2)}
    (hs : S ⊆ layer (Fin n) 2 1) :
    (layer (Fin n) 2 1).card ≤ ((layer (Fin n) 2 1).image (paint S)).card + S.card := by
  rw [← card_sdiff_add_card_eq_card hs]
  refine Nat.add_le_add_right (card_le_card_of_injOn (paint S) ?_ ?_) _
  · exact fun _ hp => mem_image_of_mem _ (mem_sdiff.mp hp).1
  intro P hp Q hq he
  simpa [paint,(mem_sdiff.mp hp).2,(mem_sdiff.mp hq).2] using he

lemma edge_ratio (hd : 2 ≤ d) :
    52*(d:ℝ)^2 * (1 + log 2 / log 2) / number 2 d 1 = 208*d/2^d := by
  have hz : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [number,Nat.choose_one_right,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne',
    show (2:ℝ)^d = 2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp
  ring

theorem anti_ramsey (hd : 2 ≤ d) (hn : d ≤ n) :
    ∃ c : Cell (Fin n) 2 → Option (Cell (Fin n) 2),
      (∀ f : Word d 2 ↪ Word n 2, Copy f → ¬Set.InjOn c (edges f)) ∧
        (1-208*(d:ℝ)/2^d) * (layer (Fin n) 2 1).card ≤
          (((layer (Fin n) 2 1).image c).card:ℝ) := by
  have ht : 2 ≤ number 2 d 1 := by
    rw [number,Nat.choose_one_right]; exact hd.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h := small (by decide : 2 ≤ 2) hn (by omega : 1 < d) (by decide : 1 ≤ 2)
    le_rfl (by rwa [Nat.choose_one_right])
  rw [Nat.cast_ofNat,edge_ratio hd] at h
  obtain ⟨S,hs,hc,hp⟩ := (density_bound hn (by omega) ht).mp h
  refine ⟨paint S,obstruction hc,?_⟩
  have e : ((layer (Fin n) 2 1).card:ℝ) ≤
      ((layer (Fin n) 2 1).image (paint S)).card + (S.card:ℝ) := by
    exact_mod_cast paint_count hs
  linarith

end Cube.Graph
