/- Requiring every low arc to stay at most one unit after augmentation
   can conflict with a single reachable high, for every 0 < b < D. -/
import Msverify.K3.Live.Augment

namespace Msverify.K3.Augment

/-- Added mass (not normalized). The amount sent to the light terminal
is free. Only arcs on paths to that terminal are tested. -/
def Capped {W E : Type*} [Fintype E] [DecidableEq W] [DecidableEq E]
    {u v : E → W} {I : K3Instance u v} (Y : K3FractionalFlow u v I) : Prop :=
  ∃ (r : ℝ) (z : E → ℝ), RealSTFlow u v I.source (I.terminal 2) r z ∧
    ∀ Q : DirectedPath u v I.source (I.terminal 2), ∀ e, Q.flow e = 1 →
      (I.d2 + I.d3 < Y.aggregate e → 2 * I.d2 ≤ Y.aggregate e + z e) ∧
      (Y.aggregate e < I.d2 → Y.aggregate e + z e ≤ I.d2)

namespace Cap
open Q2.JointFractional

abbrev V := Fin 6
abbrev A := Fin 7
def tail : A → V := ![0,0,1,1,2,2,2]
def head : A → V := ![1,3,4,2,3,4,5]
def t : Fin 3 → V := ![3,4,5]

noncomputable section
variable {D b : ℝ}

def K (hb : 0 < b) (hd : b < D) : K3Instance tail head where
  source := 0
  terminal := t
  demand := ![D,D,b]
  dag := ⟨Fin.val,by decide⟩
  terminal_ne_source := by decide
  demand_pos i := by fin_cases i <;> simp <;> linarith
  demand_order₁₂ := le_rfl
  demand_order₂₃ := hd.le

variable (hb : 0 < b) (hd : b < D)

def split (D b : ℝ) : Fin 3 → A → ℝ :=
  let w := (D-b)/3
  ![![w,D-w,0,w,w,0,0], ![D,0,D-w,w,0,w,0], ![b,0,0,b,0,0,b]]

def mass (D b : ℝ) : A → ℝ :=
  let w := (D-b)/3
  ![2*D-2*w,D-w,D-w,D-w,w,w,b]

set_option maxHeartbeats 1000000 in
def X : K3FractionalFlow tail head (K hb hd) where
  commodity := split D b
  nonneg i a := by fin_cases i <;> fin_cases a <;> simp [split] <;> linarith
  divergence i v := by
    fin_cases i <;> fin_cases v <;>
      simp +decide [div,Finset.sum_filter,Fin.sum_univ_succ,tail,head,split,
        realEndpointBalance,K,t]

theorem data (e : A) : (X hb hd).aggregate e = mass D b e := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  fin_cases e <;> simp [X,split,mass] <;> ring

def q : DirectedPath tail head 0 (t 2) :=
  ⟨[0,3,6],by decide,by decide,rfl,rfl,by decide,by decide⟩

theorem strong : Strong (X hb hd) q := by
  constructor
  · intro e he
    have ht : e = 0 ∨ e = 3 ∨ e = 6 :=
      (show ∀ a, q.flow a = 1 → a = 0 ∨ a = 3 ∨ a = 6 by decide) e he
    rcases ht with rfl|rfl|rfl <;> exact hb
  · intro _ e _ he
    rw [data] at he
    change D+b ≤ mass D b e at he
    have : e = 0 := by fin_cases e <;> simp [mass] at he ⊢ <;> linarith
    rw [this]
    rfl

theorem impossible : ¬ Capped (X hb hd) := by
  rintro ⟨r,z,hz,h⟩
  have h₀ := (h q 0 rfl).1
  have h₃ := (h q 3 rfl).2
  rw [data] at h₀ h₃
  change (D+b < mass D b 0 → 2 * D ≤ mass D b 0 + z 0) at h₀
  change (mass D b 3 < D → mass D b 3 + z 3 ≤ D) at h₃
  have hu := hz.2 1
  have ht := hz.2 4
  simp +decide [div,Finset.sum_filter,Fin.sum_univ_succ,tail,head,realEndpointBalance,K,t] at hu ht
  simp [mass] at h₀ h₃
  linarith [h₀ (by linarith), h₃ (by linarith), hz.1 5]

def route : Routing tail head 0 t :=
  triple (t := t)
    ⟨[1],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,2],by decide,by decide,rfl,rfl,by decide,by decide⟩ q

theorem success : Works (X hb hd) q := by
  have h : ∀ a, pathLoad route a = ![(2:ℤ),1,1,1,0,0,1] a ∧
      q.flow a = ![(1:ℤ),0,0,1,0,0,1] a := by decide +kernel
  have hb' : Box (X hb hd) q (pathLoad route) := by
    intro a
    erw [target,data,(h a).1,(h a).2,Int.floor_le_iff,Int.le_ceil_iff,
      div_lt_iff₀ (K hb hd).d2_pos,lt_div_iff₀ (K hb hd).d2_pos]
    rw [show (K hb hd).d2 = D from rfl, show (K hb hd).d3 = b from rfl]
    fin_cases a <;> norm_num [mass] <;> constructor <;> linarith
  refine ⟨_,hb',route,rfl,?_⟩
  apply (good_iff _ _ rfl (threads_of_strong _ _ (strong hb hd)) _ hb').mpr
  exact fun e _ _ _ => (show ∀ a, (route 0).flow a +
    (route 1).flow a ≤ 1 by decide +kernel) e

theorem family : Function.Injective (K hb hd).terminal ∧ (K hb hd).d1 = D ∧
    (K hb hd).d2 = D ∧ (K hb hd).d3 = b ∧ (∀ e, 0 < (X hb hd).aggregate e) ∧
    (D+b < (X hb hd).aggregate 0 ∧ (X hb hd).aggregate 0 < 2*D) ∧
    Strong (X hb hd) q ∧ Works (X hb hd) q ∧ ¬ Capped (X hb hd) := by
  refine ⟨fun i j => (show ∀ i j, t i = t j → i = j by decide) i j,rfl,rfl,rfl,
    ?_,?_,strong hb hd,success hb hd,impossible hb hd⟩
  · intro e
    rw [data]
    fin_cases e <;> simp [mass] <;> linarith
  rw [data]
  simp [mass]
  constructor <;> linarith

end
end Cap
end Msverify.K3.Augment
