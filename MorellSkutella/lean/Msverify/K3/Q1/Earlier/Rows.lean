/-
The ordered LP of Core §§17.1–4. One pair of columns per position.
The signs below are in Ax ≤ b orientation. No designated PC1 exit.
-/
import Msverify.K3.Q1.RunAlgebra

namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset

inductive Letter
  | z | a1 | a2 | a3 | b1 | b2 | thin | mid
  deriving DecidableEq, Repr

open Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

def out : Letter → Bool
  | thin | mid => true
  | _ => false

def A : Letter → Bool
  | a1 | a2 | a3 => true
  | _ => false

def B : Letter → Bool
  | b1 | b2 => true
  | _ => false

def t : Letter → ℕ
  | a1 | b1 => 1
  | a2 | b2 => 2
  | a3 => 3
  | _ => 0

def bit (b : Bool) : ℕ := if b then 1 else 0
def na (x : Letter) := bit (A x)
def ta (x : Letter) := if A x then t x else 0
def tf (x : Letter) := if B x then t x else 0
def km (x : Letter) := bit (x == mid)
def ex (x : Letter) := bit (out x)
def n3 (x : Letter) := bit (x == a3)
def D (p : Parameters) := 2 + p.alpha + p.beta
def d (p : Parameters) := 1 + p.beta

theorem d_pos (p : Parameters) : 0 < d p := by
  unfold d
  linarith [p.beta_pos]

def cnt (w : Fin n → Letter) (s : Finset (Fin n)) (f : Letter → ℕ) : ℝ :=
  ∑ i ∈ s, (f (w i) : ℝ)

def bal (w : Fin n → Letter) (s : Finset (Fin n)) : ℝ :=
  cnt w s ta + cnt w s tf - cnt w s ex - cnt w s km

theorem cnt_nonneg (w : Fin n → Letter) (s : Finset (Fin n)) (f : Letter → ℕ) :
    0 ≤ cnt w s f := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem cnt_mono {s r : Finset (Fin n)} (hs : s ⊆ r) (w : Fin n → Letter) (f : Letter → ℕ) :
    cnt w s f ≤ cnt w r f :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)

theorem ta_le (w : Fin n → Letter) (s : Finset (Fin n)) :
    cnt w s ta ≤ 3 * cnt w s na := by
  unfold cnt
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  cases w i <;> norm_num [ta,na,A,t,bit]

theorem target_eq (w : Fin n → Letter) (s : Finset (Fin n)) :
    cnt w s t = cnt w s ta + cnt w s tf := by
  unfold cnt
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases w i <;> norm_num [ta,tf,t,A,B]

theorem target_integral (w : Fin n → Letter) (s : Finset (Fin n)) :
    cnt w s t ≤ 3 ∨ 4 ≤ cnt w s t := by
  have h : cnt w s t = ((∑ i ∈ s, t (w i) : ℕ) : ℝ) := by simp [cnt]
  rw [h]
  exact_mod_cast (show (∑ i ∈ s, t (w i)) ≤ 3 ∨ 4 ≤ ∑ i ∈ s, t (w i) by omega)

/-- Prefix at either pivot, with entries positive. -/
def sign (x : Letter) : ℝ := if out x then -1 else 1

structure Cell where
  u : ℝ
  v : ℝ
  r : ℝ

/-- Unit multiplier on EA, EB2, XC or the null row, respectively. -/
def localRow (p : Parameters) (x : Letter) : Cell :=
  if A x then ⟨-1,-1,-((t x : ℝ) + p.alpha)⟩
  else if B x then ⟨-1 / d p,-1,-(t x : ℝ)⟩
  else if out x then ⟨1,1,1 + (km x : ℝ) * d p⟩
  else ⟨0,0,0⟩

structure Buy where
  row : ℝ
  pair : ℝ
  third : ℝ

def Buy.ok (a : Buy) : Prop := 0 ≤ a.row ∧ 0 ≤ a.pair ∧ 0 ≤ a.third

def Buy.cell (a : Buy) (p : Parameters) (x : Letter) : Cell :=
  let l := localRow p x
  ⟨a.row*l.u + a.pair, a.row*l.v + a.third, a.row*l.r + a.pair*D p + a.third⟩

/-- A coefficient table. Fixed prefix and conservation costs are
stored once. Local right sides are stored on their own slots. -/
structure Table (n : ℕ) where
  atSlot : Fin n → Cell
  fixed : ℝ

def Table.rhs (q : Table n) := q.fixed + ∑ i, (q.atSlot i).r
def Table.cols (q : Table n) := ∀ i, 0 ≤ (q.atSlot i).u ∧ 0 ≤ (q.atSlot i).v
def Table.pass (q : Table n) := q.cols ∧ q.rhs < 0
def Table.lhs (q : Table n) (u v : Fin n → ℝ) :=
  ∑ i, ((q.atSlot i).u*u i + (q.atSlot i).v*v i)

def plus (q r : Table n) : Table n :=
  ⟨fun i => ⟨(q.atSlot i).u + (r.atSlot i).u, (q.atSlot i).v + (r.atSlot i).v,
    (q.atSlot i).r + (r.atSlot i).r⟩, q.fixed + r.fixed⟩

@[simp] theorem plus_rhs (q r : Table n) : (plus q r).rhs = q.rhs + r.rhs := by
  simp [Table.rhs,plus,sum_add_distrib]
  ring

def slots (p : Parameters) (w : Fin n → Letter) (s : Finset (Fin n))
    (a : Fin n → Buy) : Table n :=
  ⟨fun i => if i ∈ s then (a i).cell p (w i) else ⟨0,0,0⟩, 0⟩

def frame (w : Fin n → Letter) (s : Finset (Fin n)) (u v price : ℝ) : Table n :=
  ⟨fun i => ⟨if i ∈ s then sign (w i)*u else 0, if i ∈ s then sign (w i)*v else 0, 0⟩, price⟩

@[simp] theorem frame_rhs (s : Finset (Fin n)) (u v r : ℝ) :
    (frame w s u v r).rhs = r := by simp [Table.rhs,frame]

def rhsSlot (p : Parameters) (x : Letter) (a : Buy) := (a.cell p x).r

@[simp] theorem slots_rhs (s : Finset (Fin n)) (a : Fin n → Buy) :
    (slots p w s a).rhs = ∑ i ∈ s, rhsSlot p (w i) (a i) := by
  simp [Table.rhs,slots,apply_ite Cell.r,rhsSlot]

def Restart (w : Fin n → Letter) (s : Finset (Fin n)) :=
  s = ∅ ∨ ∃ e, out (w e) = true ∧ s = Iic e

/-- Both boundaries are specified even for zero-target end pivots. -/
def Span (w : Fin n → Letter) (s : Finset (Fin n)) :=
  ∃ b r, out (w b) = false ∧ Restart w r ∧ r ⊆ Iic b ∧ s = Iic b \ r

/-- Available combinations. A span bundles an in-prefix and an
optional out-prefix with the same weights. Separate out-prefixes
are needed for the possibility of a reversed T1 thread. -/
inductive Rows (p : Parameters) (w : Fin n → Letter) : Table n → Prop where
  | localWeights {s a} : (∀ i ∈ s, (a i).ok) → Rows p w (slots p w s a)
  | window {s u v} : Span w s → 0 ≤ u → 0 ≤ v →
      Rows p w (frame w s u v (u*D p+v))
  | restart {s u v} : Restart w s → 0 ≤ u → 0 ≤ v →
      Rows p w (frame w s (-u) (-v) 0)
  | conservation (u v) : Rows p w (frame w univ u v (u*D p+v))
  | add {q r} : Rows p w q → Rows p w r → Rows p w (plus q r)

def net (w : Fin n → Letter) (s : Finset (Fin n)) (u : Fin n → ℝ) :=
  ∑ i ∈ s, sign (w i)*u i

/-- Closed relaxation of the historical grouped system. Source
outside, all terminals inside. The unused EB1 row can be dropped. -/
structure Feasible (p : Parameters) (w : Fin n → Letter) (u v : Fin n → ℝ) : Prop where
  boxes : ∀ i, 0 ≤ u i ∧ u i ≤ D p ∧ 0 ≤ v i ∧ v i ≤ 1
  letters : ∀ i, (localRow p (w i)).u*u i + (localRow p (w i)).v*v i ≤ (localRow p (w i)).r
  upper : ∀ b, out (w b) = false → net w (Iic b) u ≤ D p ∧ net w (Iic b) v ≤ 1
  lower : ∀ e, out (w e) = true → 0 ≤ net w (Iic e) u ∧ 0 ≤ net w (Iic e) v
  total : net w univ u = D p ∧ net w univ v = 1

variable {u v : Fin n → ℝ}

theorem Restart.lower {s} (h : Restart w s) (f : Feasible p w u v) :
    0 ≤ net w s u ∧ 0 ≤ net w s v := by
  rcases h with rfl | ⟨e,he,rfl⟩
  · simp [net]
  exact f.lower e he

theorem Span.upper {s} (h : Span w s) (f : Feasible p w u v) :
    net w s u ≤ D p ∧ net w s v ≤ 1 := by
  rcases h with ⟨b,r,hb,hr,hs,rfl⟩
  have hu := f.upper b hb
  have hl := hr.lower f
  unfold net at *
  constructor <;> rw [sum_sdiff_eq_sub hs] <;> linarith

theorem frame_lhs (s : Finset (Fin n)) (a b r : ℝ) :
    (frame w s a b r).lhs u v = a*net w s u + b*net w s v := by
  simp [Table.lhs,frame,net,sum_add_distrib,ite_mul,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem slots_lhs (s : Finset (Fin n)) (a : Fin n → Buy) :
    (slots p w s a).lhs u v =
      ∑ i ∈ s, (((a i).cell p (w i)).u*u i + ((a i).cell p (w i)).v*v i) := by
  simp [Table.lhs,slots,apply_ite Cell.u,apply_ite Cell.v,ite_mul,sum_add_distrib]

theorem Rows.sound {q} (h : Rows p w q) (f : Feasible p w u v) : q.lhs u v ≤ q.rhs := by
  induction h with
  | @localWeights s a ha =>
    rw [slots_lhs,slots_rhs]
    apply sum_le_sum
    intro i hi
    obtain ⟨hr,hp,hz⟩ := ha i hi
    obtain ⟨_,hu,_,hv⟩ := f.boxes i
    simp only [rhsSlot,Buy.cell]
    linarith only [mul_le_mul_of_nonneg_left (f.letters i) hr,
      mul_le_mul_of_nonneg_left hu hp,mul_le_mul_of_nonneg_left hv hz]
  | window hs ha hb =>
    obtain ⟨hu,hv⟩ := hs.upper f
    rw [frame_lhs,frame_rhs]
    exact add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (by simpa using mul_le_mul_of_nonneg_left hv hb)
  | restart hs ha hb =>
    obtain ⟨hu,hv⟩ := hs.lower f
    rw [frame_lhs,frame_rhs]
    linarith [mul_nonneg ha hu, mul_nonneg hb hv]
  | conservation a b =>
    rw [frame_lhs,frame_rhs,f.total.1,f.total.2,mul_one]
  | @add q r _ _ ih jh =>
    rw [plus_rhs,show (plus q r).lhs u v = q.lhs u v + r.lhs u v by
      simp [Table.lhs,plus,add_mul,sum_add_distrib]; ring]
    exact add_le_add ih jh

theorem Rows.excludes {q} (h : Rows p w q) (hq : q.pass) : ¬ Feasible p w u v := by
  intro f
  apply hq.2.not_ge
  apply le_trans _ (h.sound f)
  exact sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg (hq.1 i).1 (f.boxes i).1)
      (mul_nonneg (hq.1 i).2 (f.boxes i).2.2.1)

end
end Msverify.K3.Q1.Earlier
