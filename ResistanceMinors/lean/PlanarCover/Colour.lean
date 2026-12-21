module
public import PlanarCover.Activate
/-! A counting lemma for two families of predecessor requirements. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [Fintype V] [DecidableEq V] {k p : ℕ} {I : Finset V}

def misses (T : Finset V) (a : Fin 3) : Finset (V → Fin 3) :=
  Fintype.piFinset (fun x => if x ∈ T then univ.erase a else univ)

lemma mem_misses {a : Fin 3} {f : V → Fin 3} :
    f ∈ misses I a ↔ ∀ x ∈ I, f x ≠ a := by
  simp only [misses,Fintype.mem_piFinset]
  constructor
  · intro h x hx
    simpa [hx] using h x
  · intro h x
    split <;> simp_all

lemma miss_card (a : Fin 3) (h : p ≤ I.card) :
    (misses I a).card * 3^p ≤ 2^p * 3^Fintype.card V := by
  obtain ⟨T,s,t⟩ := exists_subset_card_eq h
  have le : misses I a ⊆ misses T a :=
    fun _ l => mem_misses.mpr fun x hx => mem_misses.mp l _ (s hx)
  apply le_trans (Nat.mul_le_mul_right _ (card_le_card le))
  have c : (misses T a).card = 2^p * 3^(Fintype.card V-p) := by
    rw [misses,Fintype.card_piFinset]
    have f (x : V) : (if x ∈ T then (univ : Finset (Fin 3)).erase a else univ).card =
        if x ∈ T then 2 else 3 := by
      split
      · rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      · simp
    simp_rw [f]
    rw [prod_ite]
    have d : univ.filter (fun x => x ∉ T) = Tᶜ := by ext; simp
    simp [d,t,card_compl]
  have b := card_le_univ T
  rw [t] at b
  rw [c,mul_assoc,← pow_add,Nat.sub_add_cancel b]

def polychrome (I : Finset V) (f : V → Fin 3) := ∀ a, ∃ x ∈ I, f x = a

lemma palette {F : Finset (Finset V)} (size : F.card ≤ 8*k) (big : 24*k*2^p < 3^p) :
    ∃ f : V → Fin 3, ∀ s ∈ F, p ≤ s.card → polychrome s f := by
  let T := F.filter fun s => p ≤ s.card
  let m := Fintype.card V
  let Z (s : Finset V) := univ.biUnion (misses s)
  let W := T.biUnion Z
  have h (s) (l : s ∈ T) : (Z s).card * 3^p ≤ 3*(2^p*3^m) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (fun a _ => miss_card a (mem_filter.mp l).2)).trans ?_
    simp [m]
  have u : W.card * 3^p ≤ 8*k*(3*(2^p*3^m)) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum h).trans ?_
    rw [sum_const]
    change T.card * _ ≤ _
    exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans size)
  have bw : W.card < (univ : Finset (V → Fin 3)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    apply Nat.lt_of_mul_lt_mul_right
    apply lt_of_le_of_lt u
    change 8*k*(3*(2^p*3^m)) < 3^m*3^p
    linarith only [Nat.mul_lt_mul_of_pos_right big (show 0 < 3^m by positivity)]
  obtain ⟨f,_,w⟩ := exists_mem_notMem_of_card_lt_card bw
  refine ⟨f,fun S e t a => ?_⟩
  by_contra! n
  exact w (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨e,t⟩,mem_biUnion.mpr
    ⟨a,mem_univ _,mem_misses.mpr n⟩⟩)

omit [Fintype V] [DecidableEq V] in
lemma large_white (sz : I.card = 4*k) (pos : 0 < k) (f : V → Fin 3) :
    ∃ a b w : Fin 3, a ≠ b ∧ w ≠ a ∧ w ≠ b ∧ k < (I.filter fun x => f x = w).card := by
  have n : ∑ w : Fin 3, (I.filter fun x => f x = w).card = I.card := by
    have eq (w : Fin 3) : (I.filter fun x => f x = w).card = ∑ x ∈ I, if f x = w then 1 else 0 := by simp
    simp_rw [eq]
    rw [sum_comm]
    simp
  have g : ∃ w, k < (I.filter fun x => f x = w).card := by
    by_contra! b
    have h := sum_le_sum (s := univ) (fun i _ => b i)
    rw [n,sum_const,card_univ,Fintype.card_fin] at h
    change I.card ≤ 3*k at h
    omega
  obtain ⟨w,r⟩ := g
  by_cases t : w = 0
  · exact ⟨1,2,w,by decide,by omega,by omega,r⟩
  by_cases e : w = 1
  · exact ⟨0,2,w,by decide,t,by omega,r⟩
  exact ⟨0,1,w,by decide,t,e,r⟩

end Cover.Voltage.Slabs
end

