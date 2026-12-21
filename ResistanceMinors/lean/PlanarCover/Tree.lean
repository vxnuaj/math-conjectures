module
public import PlanarCover.Bundle
@[expose] public section
namespace Cover.Heap
open Finset Sum
variable {b k : ℕ}
abbrev Hub (b : ℕ) := Fin (b+1)
abbrev Link (b k : ℕ) := Fin b × Fin k
abbrev V (b k : ℕ) := Hub b ⊕ Link b k

def child (e : Link b k) : Hub b := e.1.succ
def par (e : Link b k) : Hub b := ⟨(e.1.val+1)/2, by omega⟩
def N (b k : ℕ) := Links.nb (@child b k) par

lemma distinct (e : Link b k) : child e ≠ par e := by
  intro h
  have := congrArg Fin.val h
  simp [child,par] at this
  omega

lemma size : Fintype.card (V b k) = b+1+b*k := by
  simp [V, Hub, Link, Fintype.card_prod]

lemma volume_eq : volume (N b k) = 4 * (b:ℚ) * k := by
  unfold N
  rw [Links.vol _ _ distinct]
  simp [Link, Fintype.card_prod, mul_assoc]

lemma pos (hb : 0 < b) (hk : 0 < k) (x : V b k) : (N b k x).Nonempty := by
  cases x with
  | inr e => exact ⟨_, mem_insert_self ..⟩
  | inl x =>
    have h : ∃ e : Link b k, child e = x ∨ par e = x := by
      by_cases h : x.val = 0
      · exact ⟨(⟨0,hb⟩,⟨0,hk⟩), Or.inr (Fin.ext (by simp [par,h]))⟩
      · exact ⟨(⟨x.val-1,by omega⟩,⟨0,hk⟩), Or.inl (Fin.ext (by simp [child]; omega))⟩
    obtain ⟨e, he⟩ := h
    exact ⟨inr e, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩

lemma maxDegree (hk : 0 < k) (x : V b k) : (N b k x).card ≤ 3*k := by
  cases x with
  | inr e =>
    have h : (N b k (inr e)).card = 2 := by simp [N, Links.nb, distinct e]
    omega
  | inl x =>
    unfold N
    rw [Links.degree]
    let code : Link b k → Fin 3 × Fin k := fun e =>
      (if child e = x then 2 else ⟨e.1.val % 2,by omega⟩, e.2)
    have h : ∀ e ∈ univ.filter (fun e : Link b k => child e = x ∨ par e = x),
        ∀ f ∈ univ.filter (fun e : Link b k => child e = x ∨ par e = x),
        code e = code f → e = f := by
      intro e he f hf hh
      have h1 := congrArg (fun p => p.1.val) hh
      have h2 := congrArg Prod.snd hh
      refine Prod.ext (Fin.ext ?_) h2
      simp only [mem_filter, child, par, Fin.ext_iff, Fin.val_succ] at he hf
      simp only [code, child, Fin.ext_iff, Fin.val_succ] at h1
      split at h1 <;> split at h1 <;> norm_num at h1 <;> omega
    rw [← card_image_iff.mpr (show Set.InjOn code _ from fun e he f hf => h e he f hf)]
    exact (card_le_univ _).trans (by simp [Fintype.card_prod])
