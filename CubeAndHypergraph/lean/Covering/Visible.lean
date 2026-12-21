import Covering.EvenTensor
import Covering.Degenerate

/-! Fix all but a chosen block of coordinates. The visible coordinates are
averaged independently over larger palettes of the same size. -/
open Finset
noncomputable section
namespace Covers.Product.Chart
open Classical Lower

variable {I C W J : Type} [DecidableEq I] [Fintype I] [Fintype C] [DecidableEq C]
  [Fintype J] [Nonempty J]

def balanced (f : J → Multiset C) (m : ℕ) :=
  ∀ j, count (fun a => f a = f j) = m

omit [Fintype C] [Nonempty J] in
lemma size {f : J → Multiset C} {m : ℕ} (h : balanced f m) :
    Fintype.card J = (univ.image f).card * m := by
  have e := sum_fiberwise_of_maps_to (t := univ.image f)
    (fun j hj => mem_image_of_mem f hj) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at e
  rw [← e]
  apply sum_const_nat
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  rw [← count_eq]
  exact h j

def act (S : Finset I) (i : I) (σ : Equiv.Perm C) : Equiv.Perm C :=
  if i ∈ S then σ else 1

def row (f : J → Multiset C) (S : Finset I) (i : I) (σ : Equiv.Perm C) (j : J) :=
  (f j).map (act S i σ)

def target (f : J → Multiset C) (S : Finset I) (r : ℕ) (i : I) :=
  if i ∈ S then complete C r else univ.image f

variable {f : J → Multiset C} {r m : ℕ} (h : balanced f m)
  (hr : ∀ j, f j ∈ complete C r) (S : Finset I)

include h in
omit [Fintype I] [Fintype C] [Nonempty J] in
lemma row_balanced (i : I) (σ : Equiv.Perm C) : balanced (row f S i σ) m := by
  intro j
  simpa only [row,count_eq, (Multiset.map_injective (act S i σ).injective).eq_iff] using h j

include hr in
omit [Fintype I] [Nonempty J] in
lemma row_sub (i : I) (σ : Equiv.Perm C) (j : J) :
    row f S i σ j ∈ target f S r i := by
  by_cases hi : i ∈ S
  · rw [target,if_pos hi]
    obtain ⟨h1,h2⟩ := in_complete.mp (hr j)
    exact in_complete.mpr ⟨Multiset.Nodup.map (act S i σ).injective h1, by
      rw [row,Multiset.card_map,h2]⟩
  simp [target,row,act,hi]

include h in
omit [Fintype I] [Nonempty J] in
lemma row_same (i : I) (x) (hx : x ∈ target f S r i) (z) (hz : z ∈ target f S r i) :
    load (row f S i) x = load (row f S i) z := by
  by_cases hi : i ∈ S
  · simp only [target,if_pos hi,complete] at hx hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨τ,hτ⟩ := permute a b ((mem_powersetCard.mp ha).2.trans (mem_powersetCard.mp hb).2.symm)
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro σ
    have e (j : J) :
        row f S i ((Equiv.mulLeft τ) σ) j = (row f S i σ j).map τ := by
      simp only [row,act,if_pos hi,Multiset.map_map]
      rfl
    simp only [count_eq,e,← hτ,(Multiset.map_injective τ.injective).eq_iff]
  · simp only [target,if_neg hi] at hx hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    apply sum_congr rfl
    intro σ _
    simpa only [row,act,if_neg hi,Equiv.Perm.coe_one,Multiset.map_id] using
      (h a).trans (h b).symm

omit [Nonempty J] in
lemma table_size (f : J → Multiset C) (r : ℕ) :
    (Fintype.piFinset (target f S r)).card =
      ((Fintype.card C).choose r)^S.card * (univ.image f).card^(Fintype.card I - S.card) := by
  rw [Fintype.card_piFinset]
  simp only [target,apply_ite Finset.card,complete_card]
  rw [prod_ite]
  rw [show univ.filter (fun i => i ∉ S) = Sᶜ by ext; simp]
  simp [card_compl]

include h hr in
lemma integer_test (P : (I → Multiset C) → Prop) {u t v : ℕ}
    (hu : (u-1)*m^Fintype.card I < t)
    (hv : (v-1)*(univ.image f).card^S.card < ((Fintype.card C).choose r)^S.card * u)
    (hit : ∀ y, t ≤ count (fun j => P (run (row f S) y j))) :
    v ≤ ((Fintype.piFinset (target f S r)).filter P).card := by
  have high (y) : u*m^Fintype.card I ≤ count (fun j => P (run (row f S) y j)) :=
    positive_round hu (hit y) (run_multiple (row f S) m (row_balanced h S) P y)
  have b := even_run (row f S) (target f S r) (row_sub hr S) (row_same h S) P high
  rw [table_size,Fintype.card_fun,size h,mul_pow] at b
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by rw [← size h]; exact Fintype.card_pos)
  have hp : 0 < (univ.image f).card := card_pos.mpr (univ_nonempty.image _)
  let a := (univ.image f).card
  let c := a^(Fintype.card I-S.card)*m^Fintype.card I
  have hc : 0 < c := Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hm)
  have e : a^Fintype.card I = a^S.card*a^(Fintype.card I-S.card) := by
    rw [← pow_add,Nat.add_sub_of_le (card_le_univ _)]
  rw [show (univ.image f).card^Fintype.card I = _ from e] at b
  let N := ((Fintype.piFinset (target f S r)).filter P).card
  have d : ((Fintype.card C).choose r)^S.card * u * c ≤ N*a^S.card*c :=
    le_trans (le_of_eq (by unfold c a; ac_rfl))
      (b.trans (le_of_eq (by unfold N c; rw [mul_comm _ ((Fintype.piFinset _).filter P).card, mul_assoc, mul_assoc])))
  exact Nat.le_of_pred_lt (Nat.lt_of_mul_lt_mul_right (hv.trans_le
    (Nat.le_of_mul_le_mul_right d hc)))

variable [Fintype W] [DecidableEq W] {d : ℕ} (G : J → Finset W) (g : W → C)
def edges (j : J) := (G j).val.map g

def pack (x : I → Multiset C) := ∑ i, (x i).map (Prod.mk i)
def rename (S : Finset I) (y : I → Equiv.Perm C) :=
  join fun i w => act S i (y i) (g w)

omit [Fintype C] [DecidableEq C] [Fintype J] [Nonempty J] [Fintype W] [DecidableEq W] in
lemma repack (S : Finset (Fin d)) (y : Fin d → Equiv.Perm C) (j : Fin d → J) :
    (tag (factors G d) j).val.map (rename g S y) =
      pack (run (row (edges G g) S) y j) := by
  rw [tag_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [run,row,edges,Multiset.map_map]
  rfl

omit [Fintype W] in
theorem chart (i : W ↪ C) (inj : Function.Injective G) (rank : ∀ j, (G j).card = r)
    (validG : ∀ j, (edges G g j).Nodup) (hG : balanced (edges G g) m)
    (S : Finset (Fin d)) {u t v : ℕ} (ht : t ≤ Fintype.card J ^ d)
    (hu : (u-1)*m^d < t)
    (hv : (v-1)*(univ.image (edges G g)).card^S.card < ((Fintype.card C).choose r)^S.card*u) :
    (v : ℝ) ≤ (((Fintype.card C).choose r)^S.card *
      (univ.image (edges G g)).card^(d-S.card) : ℕ) * delta (factors G d) (d*r) t := by
  have rank' : uniform (factors G d) (d*r) := by
    simpa using uniform_sum (factors G d) (fun _ => r) (fun _ j => rank j)
  have hs : t ≤ (family (factors G d)).card := by
    rw [family_size (factors G d) (fun _ => inj),Fintype.card_fun,Fintype.card_fin]
    exact ht
  have sub : ∀ j, edges G g j ∈ complete C r := fun j => in_complete.mpr
    ⟨validG j, by rw [edges,Multiset.card_map]; exact rank j⟩
  have pa : ∀ y, ∀ a ∈ family (factors G d), (a.val.map (rename g S y)).Nodup := by
    intro y a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    rw [tag_map]
    apply joined
    intro p b
    change ((G b).val.map ((act S p (y p)) ∘ g)).Nodup
    rw [← Multiset.map_map]
    exact Multiset.Nodup.map (act S p (y p)).injective (validG b)
  let T := Fintype.piFinset (target (edges G g) S r)
  have sz : T.card = ((Fintype.card C).choose r)^S.card *
      (univ.image (edges G g)).card^(d-S.card) := by
    unfold T
    rw [table_size,Fintype.card_fin]
  rw [← sz]
  apply template _ (rename g S) T pack _ _ _ ((Function.Embedding.refl _).prodMap i) pa _
    (uniform_family _ rank') hs
  intro P hit
  apply integer_test hG sub S (fun x => P (pack x)) (u := u) (t := t)
    (by rw [Fintype.card_fin]; exact hu) hv
  intro y
  have b := hit y
  rw [accepted,select_count (factors G d) (fun _ => inj)] at b
  rw [count_eq]
  simpa only [repack] using b
end Covers.Product.Chart
