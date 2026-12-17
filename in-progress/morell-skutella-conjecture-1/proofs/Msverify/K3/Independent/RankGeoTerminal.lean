/- Terminal incidence models for distinct and pooled targets. -/
import Msverify.K3.Independent.RankGeoTerminalPair

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward

variable {D b n : ℕ} {x y z : Fin n} {L : Finset (Fin n)} {t : Fin n → Fin 3}

namespace Distinct

def model (t : Fin n → Fin 3) : TwoLines n where
  A := univ.filter fun x => t x ≠ 2
  W := univ.filter fun x => t x ≠ 2
  sub := Subset.rfl
  Q x y := t x ≠ t y
  irrefl := fun _ h => h rfl
  sym := Ne.symm
  sep := by grind
  apartA := by simp only [mem_filter,mem_univ,true_and,not_not]; grind
  apartW := by simp only [mem_filter,mem_univ,true_and,not_not]; grind
  center := by grind

theorem pt (x : Fin n) :
    (model t).rank.pt x = univ.filter fun y => t y = t x := by
  ext y
  simp [TwoLines.rank,model,eq_comm]

theorem bounds (hn : n = 2*D+b) (hd : b < D) (h : Copies t (vector D b)) :
    (model t).Bounds D b := by
  have cp (x : Fin n) : ((model t).rank.pt x).card = vector D b (t x) := by
    rw [pt,h]
  have pc (x : Fin n) : ((model t).rank.pt x).card ≤ D := by
    rw [cp]
    generalize t x = i
    fin_cases i <;> simp [vector,hd.le]
  have ac : (model t).Aᶜ.card = b := by
    rw [show (model t).Aᶜ = univ.filter fun x => t x = 2 by ext x; simp [model],h]
    rfl
  refine ⟨pc,?_,by omega,?_⟩
  · change (model t).A.card ≤ 2*D
    have := card_add_card_compl (model t).A
    rw [Fintype.card_fin] at this
    omega
  intro x hx y hy
  have ty : t y = 2 := by simpa [model] using hy
  rw [cp y,ty]
  exact Nat.add_le_add_right (pc x) b

theorem hit :
    Hit D b (fun f => ∀ i, t (f i) = i) [] x y z ↔
      (t x = 0 ∧ t y = 1 ∧ t z = 2) ∨ (t y = 0 ∧ t x = 1 ∧ t z = 2) := by
  have h (a c d : Fin n) : Ends D b (fun f => ∀ i, t (f i) = i) [] ![a,c,d] ↔
      t a = 0 ∧ t c = 1 ∧ t d = 2 := by
    change (∀ i, t (![a,c,d] i) = i) ↔ _
    constructor
    · exact fun g => ⟨g 0,g 1,g 2⟩
    rintro ⟨g,j,k⟩ i
    fin_cases i
    · exact g
    · exact j
    exact k
  exact or_congr (h x y z) (h y x z)

theorem init (hn : n = 2*D+b) (hd : b < D) (h : Copies t (vector D b)) :
    Init D b (fun f => ∀ i, t (f i) = i) (model t).rank := by
  have cap := bounds hn hd h
  refine ⟨cap.good hd,?_,?_,?_⟩
  · intro x y z u
    simp only [hit]
    obtain ⟨q,r,s,_⟩ := u
    change t x ≠ t y at q
    change t x ≠ t z at r
    change t y ≠ t z at s
    grind
  · rintro F _ B ⟨_,x,rfl⟩
    apply PointCase.stop
    intro z hz k hk a _ o _
    rw [pt,mem_filter] at hz hk
    simp only [hit,hk.2,hz.2,imp_self,and_self]
  intro F atF K hK
  rw [cap.large hK]
  apply LineCase.stop
  intro x hx y hy z hz u
  rw [atF.1] at u
  have q : t x ≠ t y := u.1
  simp only [model,mem_filter,mem_univ,true_and,not_not] at hx hy hz
  rw [hit]
  grind

end Distinct

namespace Pooled

def model (L : Finset (Fin n)) : TwoLines n where
  A := L
  W := L
  sub := Subset.rfl
  Q x y := x ≠ y ∧ (x ∈ L ∨ y ∈ L)
  irrefl := by grind
  sym := by grind
  sep := by grind
  apartA := by grind
  apartW := by grind
  center := by grind

theorem pt_in (hx : x ∈ L) : (model L).rank.pt x = {x} := by
  ext y
  simp [TwoLines.rank,model,hx,eq_comm]

theorem pt_out (hx : x ∉ L) : (model L).rank.pt x = Lᶜ := by
  ext y
  rw [Rank.mem_pt,mem_compl]
  change ¬(x ≠ y ∧ (x ∈ L ∨ y ∈ L)) ↔ _
  grind

theorem bounds (hn : n = 2*D+b) (hb : 1 < b)
    (lo : D+b < L.card) (hi : L.card ≤ 2*D) : (model L).Bounds D b := by
  have := card_add_card_compl L
  rw [Fintype.card_fin] at this
  refine ⟨?_,hi,show Lᶜ.card ≤ D+b by omega,?_⟩
  · intro x
    by_cases hx : x ∈ L
    · rw [pt_in hx,card_singleton]
      omega
    rw [pt_out hx]
    omega
  intro x hx y hy
  rw [pt_in (L:=L) hx,pt_out (L:=L) hy,card_singleton]
  omega

theorem hit : Hit D b (pair L) [] x y z ↔ x ∈ L ∧ y ∈ L ∧ z ∉ L := by
  change (x ∈ L ∧ y ∈ L ∧ z ∉ L) ∨ (y ∈ L ∧ x ∈ L ∧ z ∉ L) ↔ _
  grind

theorem init (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    (lo : D+b < L.card) (hi : L.card ≤ 2*D) :
    Init D b (pair L) (model L).rank := by
  have cap := bounds hn hb lo hi
  refine ⟨cap.good hd,?_,?_,?_⟩
  · intro x y z u
    simp only [hit]
    simp only [TwoLines.rank,model] at u
    grind
  · rintro F _ B ⟨hB,x,rfl⟩
    apply PointCase.stop
    intro z hz k hk a _ o _
    by_cases hx : x ∈ L
    · rw [pt_in hx,card_singleton] at hB
      omega
    rw [pt_out hx,mem_compl] at hz hk
    simp only [hit,hz,hk,imp_self,and_self]
  intro F atF K hK
  rw [cap.large hK]
  apply LineCase.stop
  exact fun x hx y hy z hz _ => hit.mpr ⟨hx,hy,hz⟩

end Pooled

theorem terminal {D b n : ℕ} (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    {T : Pos n → Prop} (ht : Target D b T) : ∃ r, Init D b T r := by
  cases ht with
  | distinct t h => exact ⟨_,Distinct.init hn hd h⟩
  | pooled L lo hi => exact ⟨_,Pooled.init hn hb hd lo hi⟩

end Msverify.K3.LastEvent.Geo
