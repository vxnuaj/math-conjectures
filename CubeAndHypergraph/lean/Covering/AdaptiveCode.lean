import Covering.IdleSparse
import Covering.LiftCost
import Covering.VandermondeCode

/-! The first component itself supplies the colors. At every fixed
first component the remaining erasure test has a fixed syndrome. -/
noncomputable section
open Finset Classical
namespace Cube.Code
variable {n q r k d l m u v : ℕ} [NeZero r] [NeZero q]

def adapt (F : Fin q → Fin r × Fin k) (z : Word n r)
    (C : Cell (Fin n) r → Word n k → Fin (k^m)) (P : Cell (Fin n) q) :=
  C (first F z P) (second F P)

theorem adapt_hits {F : Fin q → Fin r × Fin k} (hF : Function.Surjective F) (z : Word n r)
    {S : Finset (Cell (Fin n) r)}
    (hs : ∀ D : Finset (Fin n), D.card = d → ∀ x : Word n r, u ≤ (S ∩ Idle.hits true D x l).card)
    {C : Cell (Fin n) r → Word n k → Fin (k^(d-l))}
    (hc : ∀ R, separates (read R) (d-l) k (C R)) (T : Finset (Fin (k^(d-l)))) :
    meet ((restrict F z S l).filter fun P => adapt F z C P ∈ T) d l (u*T.card) := by
  intro D hd x
  apply (Nat.mul_le_mul_right _ (hs D hd (base F z x))).trans
  rw [← card_product]
  apply card_le_card_of_surjOn (fun P => (first F z P, adapt F z C P))
  rintro ⟨R,w⟩ hw
  obtain ⟨hR,hw'⟩ := mem_product.mp hw
  obtain ⟨hS,hr⟩ := mem_inter.mp hR
  obtain ⟨hr,hg⟩ := mem_filter.mp hr
  have hD : (D \ stars R).card = d-l := by
    rw [card_sdiff_of_subset (stars_sub hr),hd,(mem_row.mp hr).1]
  obtain ⟨y,hy,he⟩ := onto (hc R) hD (hg rfl)
    (fun i => if i ∈ stars R then (F 0).2 else (F (x i)).2) w
  obtain ⟨P,hP,h1,h2⟩ := lift hF z x hr y hy
  refine ⟨P,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨row_layer _ _ _ hP,?_⟩,?_⟩,hP⟩,?_⟩
  · rwa [h1]
  · rwa [adapt,h1,h2,he]
  simp [adapt,h1,h2,he]

theorem adaptive [NeZero k] {p : ℝ} (hl : l ≤ n) (h : r*k ≤ q)
    (ha : Idle.affords (Fin n) r d l u true p)
    (hc : ∀ f : Word n r, available f (d-l) k) (hv : v ≤ k^(d-l)) :
    affordable (Fin n) q d l (u*v) (p*v/(k:ℝ)^(d-l)) := by
  obtain ⟨F,hF⟩ := Alphabet.surjection h
  choose C hC using fun R : Cell (Fin n) r => hc (read R)
  obtain ⟨R,hR,hr,he⟩ := ha
  obtain ⟨z,hz⟩ := cheap F hl hR he
  obtain ⟨T,hT,ht⟩ := light_preimage (adapt F z C) (restrict F z R l)
    (by simpa using hv)
  refine ⟨(restrict F z R l).filter (fun P => adapt F z C P ∈ T),(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · rw [← hT]
    exact adapt_hits hF z hr hC T
  have kp : 0 < k := NeZero.pos _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  rw [Fintype.card_fin,Nat.cast_pow] at ht
  apply ht.trans
  exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans_eq (by ring)

end Cube.Code
