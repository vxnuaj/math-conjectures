/- Split the divergence equations into block rows, including the four
   joining arcs. No condition on reference loads is used. -/
import Msverify.EstablishedBounds.UnboundedGraph

namespace Msverify.Unbounded

variable {a r n : ℕ}

def P (y : Arc n → ℤ) (e : Fin 23) : ℤ := y (.inl e)
def M (y : Arc n → ℤ) (i : Fin n) (e : Fin 38) : ℤ := y (.inr (.inl (i,e)))
def T (y : Arc n → ℤ) (e : Fin 15) : ℤ := y (.inr (.inr e))

def core (u : Fin a → Endpt r) (v : Fin a → Fin r) (y : Fin a → ℤ) (j : Fin r) : ℤ :=
  div u (loc ∘ v) y (loc j)
def edge (u : Fin a → Endpt r) (y : Fin a → ℤ) (b : Fin 4) : ℤ :=
  ∑ e ∈ Finset.univ.filter (fun e => u e = wire b), y e

/-- A boundary vector belongs to the preceding block, counted from P. -/
def prev (y : Arc n → ℤ) (j : Fin (n+1)) : Fin 4 → ℤ :=
  Fin.cases (edge pt (P y)) (fun i => edge mt (M y i)) j

def plug (hr : 4 ≤ r) (z : Fin 4 → ℤ) (u : Fin r) : ℤ :=
  ∑ b : Fin 4, if b.castLE hr = u then z b else 0

theorem lump {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (u v : α → β) (f : β → γ) (y : α → ℤ) (w : γ) :
    div (f ∘ u) (f ∘ v) y w =
      ∑ b : β, if f b = w then div u v y b else 0 := by
  have one (U : α → β) :
      (∑ e ∈ Finset.univ.filter (fun e => f (U e) = w), y e) =
      ∑ b : β, if f b = w then ∑ e ∈ Finset.univ.filter (fun e => U e = b), y e else 0 := by
    simp only [Finset.sum_filter,Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    symm
    rw [Finset.sum_eq_single (U e)]
    · simp
    · intro b _ h
      simp [Ne.symm h]
    · simp
  have sub (b : β) (c d : ℤ) :
      (if f b = w then c - d else 0) =
        (if f b = w then c else 0) - (if f b = w then d else 0) := by split <;> simp
  simp only [div,Function.comp_apply,sub,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (one u) (one v)

theorem block (u : Fin a → Endpt r) (v : Fin a → Fin r) (f : Fin r → Node n)
    (j : Fin (n+1)) (y : Fin a → ℤ) (w : Node n) (hw : w ≠ none) :
    div (land f j ∘ u) (f ∘ v) y w =
      (∑ l, if f l = w then core u v y l else 0) +
      ∑ b, if port j b = w then edge u y b else 0 := by
  have he : f ∘ v = land f j ∘ (loc ∘ v) := rfl
  have out (b : Fin 4) : div u (loc ∘ v) y (wire b) = edge u y b := by
    simp [div,edge,loc,wire]
  rw [he,lump,Fintype.sum_option,Fintype.sum_sum_type]
  change (if (none : Node n) = w then _ else 0) +
    ((∑ l, if f l = w then core u v y l else 0) +
     ∑ b, if port j b = w then div u (loc ∘ v) y (wire b) else 0) = _
  simp [hw.symm,out]



theorem interfaces (y : Arc n → ℤ) (w : Node n) :
    (∑ b, if port 0 b = w then edge pt (P y) b else 0) +
    (∑ i, ∑ b, if port i.succ b = w then edge mt (M y i) b else 0) =
    (∑ i : Fin n, ∑ b : Fin 4, if mn i (b.castLE (by decide)) = w then
      prev y i.castSucc b else 0) +
    (∑ b : Fin 4, if tn (b.castLE (by decide)) = w then prev y (Fin.last n) b else 0) := by
  let f := fun j : Fin (n+1) => ∑ b, if port j b = w then prev y j b else 0
  trans ∑ j, f j
  · rw [Fin.sum_univ_succ f]
    simp only [f,prev,Fin.cases_zero,Fin.cases_succ]
  rw [Fin.sum_univ_castSucc]
  simp only [f,port,Fin.lastCases_last,Fin.lastCases_castSucc]

theorem split_div (y : Arc n → ℤ) (w : Node n) (hw : w ≠ none) :
    div (tail n) (head n) y w =
    (∑ l, if pn l = w then core pt ph (P y) l else 0) +
    (∑ i, ∑ l, if mn i l = w then core mt mh (M y i) l else 0) +
    (∑ l, if tn l = w then core tt th (T y) l else 0) +
    ((∑ i : Fin n, ∑ b : Fin 4, if mn i (b.castLE (by decide)) = w then
      prev y i.castSucc b else 0) +
    (∑ b : Fin 4, if tn (b.castLE (by decide)) = w then prev y (Fin.last n) b else 0)) := by
  have h : div (tail n) (head n) y w =
      div (land pn 0 ∘ pt) (pn ∘ ph) (P y) w +
      (∑ i, div (land (mn i) i.succ ∘ mt) (mn i ∘ mh) (M y i) w) +
      div (land tn (Fin.last n) ∘ tt) (tn ∘ th) (T y) w := by
    simp only [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Finset.sum_sub_distrib,tail,head,pack,P,M,T]
    abel
  have ht : ∀ b, edge tt (T y) b = 0 := by
    intro b
    have e : ∀ b, Finset.univ.filter (fun e => tt e = wire b) = ∅ := by decide +kernel
    simp [edge,e]
  rw [h,← interfaces]
  simp only [block _ _ _ _ _ _ hw,ht,ite_self,Finset.sum_const_zero,
    Finset.sum_add_distrib]
  abel

theorem divP (y : Arc n → ℤ) (l : Fin 16) :
    div (tail n) (head n) y (pn l) = core pt ph (P y) l := by
  rw [split_div y _ (by simp [pn])]
  simp [pn,mn,tn]

theorem divM (y : Arc n → ℤ) (i : Fin n) (l : Fin 25) :
    div (tail n) (head n) y (mn i l) =
    core mt mh (M y i) l + plug (by decide) (prev y i.castSucc) l := by
  rw [split_div y _ (by simp [mn])]
  simp [pn,mn,tn,plug,ite_and]

theorem divT (y : Arc n → ℤ) (l : Fin 11) :
    div (tail n) (head n) y (tn l) =
    core tt th (T y) l + plug (by decide) (prev y (Fin.last n)) l := by
  rw [split_div y _ (by simp [tn])]
  simp [pn,mn,tn,plug]


def Rows (y : Arc n → ℤ) (d : Fin 4 → ℤ) : Prop :=
  (∀ l, core pt ph (P y) l + plug (by decide) d l = 0) ∧
  (∀ i l, core mt mh (M y i) l + plug (by decide) (prev y i.castSucc) l = 0) ∧
  (∀ l, core tt th (T y) l + plug (by decide) (prev y (Fin.last n)) l = 0)

theorem rows_iff (y : Arc n → ℤ) (d : Fin 4 → ℤ) :
    Rows y d ↔ ∀ w, div (tail n) (head n) y w =
      intMultiflowBalance none sink d w := by
  have hp (l : Fin 16) : intMultiflowBalance (none : Node n) sink d (pn l) =
      -plug (by decide) d l := by
    simp [intMultiflowBalance,endpointBalance,plug,pn,sink,eq_comm]
  have hm (i : Fin n) (l : Fin 25) :
      intMultiflowBalance none sink d (mn i l) = 0 := by
    simp [intMultiflowBalance,endpointBalance,sink,pn,mn]
  have ht (l : Fin 11) : intMultiflowBalance none sink d (tn (n:=n) l) = 0 := by
    simp [intMultiflowBalance,endpointBalance,sink,pn,tn]
  constructor
  · rintro ⟨p,m,t⟩ w
    have other (z : Node n) (hz : z ≠ none) :
        div (tail n) (head n) y z = intMultiflowBalance none sink d z := by
      rcases z with _|l|⟨i,l⟩|l
      · exact (hz rfl).elim
      · erw [hp l,divP y l,← add_eq_zero_iff_eq_neg]
        exact p l
      · erw [hm i l,divM y i l]
        exact m i l
      · erw [ht l,divT y l]
        exact t l
    by_cases hw : w = none
    · subst w
      have a := sum_div_eq_zero (tail n) (head n) y
      have b := intMultiflowBalance_sum (none : Node n) sink d
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ none)] at a b
      have e : (∑ z ∈ Finset.univ.erase none, div (tail n) (head n) y z) =
          ∑ z ∈ Finset.univ.erase none, intMultiflowBalance (none : Node n) sink d z :=
        Finset.sum_congr rfl (fun z h => other z (Finset.mem_erase.mp h).1)
      omega
    exact other w hw
  intro h
  refine ⟨fun l => ?_,fun i l => ?_,fun l => ?_⟩
  · rw [← divP,h,hp,neg_add_cancel]
  · rw [← divM,h,hm]
  · rw [← divT,h,ht]

end Msverify.Unbounded
