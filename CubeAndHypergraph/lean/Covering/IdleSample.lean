import Covering.IdleTests
import Covering.Packet
import Covering.Few

/-! Applying local repairs to a single dimension block. -/
open Finset Real Classical
noncomputable section
namespace Cube.Idle

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V]
    [DecidableEq V] [Binary V] [Fintype V] {q d l t r e w k L z : ℕ} [NeZero q]
    {g full : Bool} {D : Finset I} {x : I → Fin q} {u p : ℝ}

def demand (I : Type) [Fintype I] [DecidableEq I] (q d l t w e : ℕ) [NeZero q]
    (g full : Bool) (u p : ℝ) :=
  0 ≤ p ∧ 0 < u ∧
  ∀ (D : Finset I) (x : I → Fin q), D.card = d →
    t ≤ (anchors g D x l).card ∧
    t ≤ (requests g full D x l).card ∧
    allowance w e t u ≤ p*(requests g full D x l).card

def group (I : Type) [Fintype I] [DecidableEq I] (q d l L k : ℕ) [NeZero q] :=
  (layer I q l).filter fun P => plain P ∈ band I q d l L k

lemma inside (hd : D.card = d) (hk : (base D (collapse ∘ x)).card ≤ k)
    (hv : k < (base D (collapse ∘ x)).card+L) :
    row D x l ⊆ group I q d l L k := by
  intro P hp
  refine mem_filter.mpr ⟨row_layer _ _ _ hp,?_⟩
  rw [← hd]
  exact band_sub hk hv (row_plain hp)

def width (q d L z : ℕ) := (L+d+z+digits q+digits q)*d

lemma tests_budget (v : I → V) (h : demand I q d l t w e g full u p)
    (A : Cell I q) (R) (hr : R ∈ packet v g full d l A) :
    t ≤ R.card ∧ allowance w e t u ≤ p*R.card := by
  obtain ⟨D,x,hd,_,_,hi,rfl⟩ := (mem_filter.mp hr).2
  rw [testsOn,card_image_of_injOn ((recover hi).mono
    (show ↑(requests g full D x l) ⊆ (↑(row D x l) : Set (Cell I q)) from
      fun _ hc => hits_row _ _ _ _ (req_hits _ _ _ _ _ hc)))]
  exact (h.2.2 D x hd).2

theorem sample (v : I → V) (E : Cell I q → Prop)
    (hV : Fintype.card V = 2^(k+d+z))
    (h : demand I q d l t (width q d L z) e g full u p) :
    ∃ T ⊆ group I q d l L k,
      (T.card:ℝ) ≤ p*((group I q d l L k).filter E).card +
        (1/(2:ℝ)^e)*(group I q d l L k).card ∧
      ∀ (D : Finset I) (x : I → Fin q), D.card = d →
        (base D (collapse ∘ x)).card ≤ k → k < (base D (collapse ∘ x)).card+L →
        Indep v (support D x) → (∀ P ∈ requests g full D x l, E P) →
        t ≤ (T ∩ hits g D x l).card := by
  let S := group I q d l L k
  have hw (A : Cell I q) (ha : A ∈ S) :
      (packet v g full d l A).card ≤ 2^width q d L z := by
    apply list_bound (R:=L+d+z+digits q) hV
    have he := (mem_filter.mp (mem_filter.mp ha).2).2.1
    unfold digits
    omega
  obtain ⟨T,hT,hc,a,hm,ht⟩ := sprinkle S (mark v) E (packet v g full d l)
    h.1 h.2.1 hw (fun A _ => tests_budget v h A)
  refine ⟨T,hT,hc,?_⟩
  intro D x hd hk hv hi he
  have hr := inside (l:=l) hd hk hv
  by_cases hall : anchors g D x l ⊆ T
  · exact (h.2.2 D x hd).1.trans (card_le_card (subset_inter hall (filter_subset ..)))
  obtain ⟨A,hA,ha⟩ := not_subset.mp hall
  obtain ⟨hp,han⟩ := mem_filter.mp hA
  have hp' := hits_row _ _ _ _ hp
  have hR : testsOn v g full D x l ∈ packet v g full d l A :=
    mem_filter.mpr ⟨mem_univ _,D,x,hd,hp',han,hi,rfl⟩
  apply (ht A (hr hp') ha _ hR).trans
  apply card_le_card_of_surjOn (mark v)
  intro y hy
  obtain ⟨hY,hmk⟩ := mem_filter.mp hy
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hY
  have hs := req_hits _ _ _ _ _ hP
  exact ⟨P,mem_inter.mpr ⟨hm P (hr (hits_row _ _ _ _ hs)) (he P hP) hmk,hs⟩,rfl⟩

end Cube.Idle
