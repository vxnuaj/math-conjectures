module
public import PlanarCover.Resistance
public import PlanarCover.Negative
@[expose] public section
namespace Cover.Voltage
open Finset Sum
abbrev Poles (t : ℕ) := Bool ⊕ Fin t
def bip (t : ℕ) := Links.nb (fun _ : Fin t => false) (fun _ => true)
def Excludes {V : Type} (G : V → Finset V) (t : ℕ) :=
  ¬ Model G (fun i j : Poles t => j ∈ bip t i)

lemma bip_adj (t : ℕ) (i : Bool) (e : Fin t) :
    inr e ∈ bip t (inl i) := by cases i <;> simp [bip,Links.nb]

lemma bip_conn (t : ℕ) (ht : 0 < t) : SimpleConnected (bip t) := by
  refine ⟨Links.loopless _ _,Links.symm _ _,?_⟩
  intro c he x y _ _
  let j : Fin t := ⟨0,ht⟩
  have eq (u) : c u = c (inr j) := by
    cases u with
    | inl i => exact he _ _ trivial trivial (bip_adj t i j)
    | inr e =>
      exact (he _ _ trivial trivial (bip_adj t false e)).symm.trans
        (he _ _ trivial trivial (bip_adj t false j))
  exact (eq x).trans (eq y).symm

lemma obstruction (t : ℕ) (f : Poles t → ℚ)
    (h0 : f (inl false) = 0) (h1 : f (inl true) = 1) :
    (t:ℚ) ≤ E (bip t) f := by
  have h := Links.sum_inc (fun _ : Fin t => false) (fun _ => true)
    (fun _ => by decide) (fun u v => (f u - f v)^2)
  unfold E bip
  rw [h]
  calc
    _ = ∑ _e : Fin t, (1:ℚ) := by simp
    _ ≤ _ := sum_le_sum fun e _ => by rw [h0,h1]; linarith [sq_nonneg (2*f (inr e)-1)]

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
omit [Fintype V] [DecidableEq V] in
lemma thin_of_excludes (sym : ∀ u v, v ∈ G u ↔ u ∈ G v) {k : ℕ}
    (ex : Excludes G (k+1)) : Thin G k := by
  classical
  intro A B T ca cb hd ht
  by_contra! h
  have hc : Fintype.card (Fin (k+1)) ≤ Fintype.card T := by simpa using Nat.succ_le_of_lt h
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hc
  let L : Bool → Finset V := fun i => if i then B else A
  let S : Poles (k+1) → V → Prop := Sum.elim (fun i x => x ∈ L i) (fun e x => x = (p e).val)
  have t (e) := ht _ (p e).property
  have links (i : Bool) (e) : adj G (L i) (p e).val := by
    cases i
    · exact (t e).2.2.1
    · exact (t e).2.2.2
  have away (i : Bool) (e) : (p e).val ∉ L i := by
    cases i
    · exact (t e).1
    · exact (t e).2.1
  apply ex
  refine ⟨S,?_,?_,?_,?_⟩
  · rintro (i|e)
    · obtain ⟨a,ha,_⟩ := links i ⟨0,by omega⟩
      exact ⟨a,ha⟩
    · exact ⟨_,rfl⟩
  · rintro (i|e)
    · cases i
      · exact ca
      · exact cb
    · intro c _ x y hx hy
      change x = _ at hx
      change y = _ at hy
      rw [hx,hy]
  · rintro (i|e) (j|f) x hx hy
    · cases i <;> cases j
      · rfl
      · exact (disjoint_left.mp hd hx hy).elim
      · exact (disjoint_left.mp hd hy hx).elim
      · rfl
    · change x = _ at hy
      subst x; exact (away i f hx).elim
    · change x = _ at hx
      subst x; exact (away j e hy).elim
    · change x = _ at hx hy
      exact congrArg inr (p.injective (Subtype.ext (hx.symm.trans hy)))
  · rintro (i|e) (j|f) he
    · simp [bip,Links.nb] at he
    · obtain ⟨a,ha,hv⟩ := links i f
      exact ⟨a,_,ha,rfl,hv⟩
    · obtain ⟨a,ha,hv⟩ := links j e
      exact ⟨_,a,rfl,ha,(sym _ _).mp hv⟩
    · simp [bip,Links.nb] at he

/-- Distance lower bound on resistance, in Dirichlet form. -/
def Compares (G : V → Finset V) (C : ℕ) :=
  ∀ a b : V, ∀ d : ℕ, 0 < d → a ∉ ball G b (d-1) →
    ∃ f, f a = 1 ∧ f b = 0 ∧ (d:ℚ)*E G f ≤ 2*C

structure Family where
  mem : {W : Type} → [Fintype W] → [DecidableEq W] → (W → Finset W) → Prop
  simple : ∀ {W : Type} [Fintype W] [DecidableEq W] (N : W → Finset W), mem N →
    (∀ x, x ∉ N x) ∧ (∀ x y, y ∈ N x ↔ x ∈ N y)

def Closed (F : Family) :=
  ∀ {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (N : W → Finset W) (L : U → Finset U), F.mem N →
    (∀ x, x ∉ L x) → (∀ x y, y ∈ L x ↔ x ∈ L y) →
    Model N (fun i j => j ∈ L i) → F.mem L

theorem classification (F : Family) (cl : Closed F) :
    (∃ C : ℕ, 1 ≤ C ∧ ∀ {W : Type} [Fintype W] [DecidableEq W]
      (N : W → Finset W), F.mem N → SimpleConnected N → Compares N C) ↔
    (∃ k : ℕ, 1 ≤ k ∧ ∀ {W : Type} [Fintype W] [DecidableEq W]
      (N : W → Finset W), F.mem N → Excludes N (k+1)) := by
  constructor
  · rintro ⟨C,hC,cmp⟩
    refine ⟨2*C,by omega,?_⟩
    intro W _ _ N hN hm
    let t := 2*C+1
    have h := bip_conn t (by unfold t; omega)
    have hmem := cl N (bip t) hN h.1 h.2.1 hm
    obtain ⟨f,h1,h0,ef⟩ := cmp _ hmem h (inl true) (inl false) 1 (by decide)
      (by change inl true ∉ ({inl false} : Finset (Poles t)); simp)
    have e := obstruction t f h0 h1
    unfold t at e ef
    push_cast at e ef
    linarith
  · rintro ⟨k,hk,ex⟩
    refine ⟨10*k^5,Nat.mul_pos (by decide) (Nat.pow_pos hk),?_⟩
    intro W _ _ N hN h a b d hd ha
    obtain ⟨f,h1,h0,ef⟩ := comparison N h.2.1 (thin_of_excludes h.2.1 (ex N hN))
      hk a b d hd ha
    refine ⟨f,h1,h0,?_⟩
    push_cast
    linarith
end Cover.Voltage
