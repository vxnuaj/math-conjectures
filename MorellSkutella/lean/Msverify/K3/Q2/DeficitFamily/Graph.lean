/- Graph underlying the unbounded-deficit construction. See README.md. -/
import Msverify.K3.Q2.JointFractional
import Msverify.Foundations.Certificates

namespace Msverify.K3.Q2.DeficitFamily

abbrev Node (n : ℕ) := Fin (10*n+4)
abbrev Arc (n : ℕ) := (Fin n × Fin 17) ⊕ Fin 5

def left : Fin 17 → Fin 11 := ![0,0,1,2,3,3,4,4,5,5,6,6,7,7,8,8,9]
def right : Fin 17 → Fin 11 := ![1,2,3,3,5,4,5,6,7,6,7,8,9,8,9,10,10]
def sizes : Fin 17 → ℤ := ![4,4,4,4,3,5,4,1,2,5,4,2,1,5,4,3,5]

def start : Fin 5 → Fin 5 := ![1,1,1,0,0]
def finish : Fin 5 → Fin 5 := ![2,3,4,2,3]
def goal : Fin 3 → Fin 5 := ![2,3,4]

variable {n : ℕ}

def loc (i : Fin n) (j : Fin 11) : Node n := ⟨10*i.val+j.val,by omega⟩
def port (n : ℕ) (i : Fin 5) : Node n :=
  if i = 0 then 0 else ⟨10*n+i.val-1,by omega⟩
def boundary (i : Fin (n+1)) : Node n := ⟨10*i.val,by omega⟩

def tail (n : ℕ) : Arc n → Node n
  | .inl (i,j) => loc i (left j)
  | .inr a => port n (start a)

def head (n : ℕ) : Arc n → Node n
  | .inl (i,j) => loc i (right j)
  | .inr a => port n (finish a)

def t (n : ℕ) (i : Fin 3) : Node n := port n (goal i)

theorem ranked (n : ℕ) : IsRankedDAG (tail n) (head n) := by
  refine ⟨Fin.val,?_⟩
  rintro (⟨i,j⟩|a)
  · have h : ∀ k, (left k).val < (right k).val := by decide
    exact Nat.add_lt_add_left (h j) _
  · fin_cases a <;> simp +decide [tail,head,port,start,finish]

theorem distinct (n : ℕ) : Function.Injective (t n) := by
  intro i j h
  have he := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;> simp +decide [t,port,goal] at he ⊢

theorem away (n : ℕ) (i) : t n i ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  fin_cases i <;> simp +decide [t,port,goal] at he

def join (n : ℕ) (f : Fin 17 → ℤ) (g : Fin 5 → ℤ) : Arc n → ℤ
  | .inl (_,j) => f j
  | .inr a => g a

/-- Push a local divergence through any vertex map, with collisions summed. -/
theorem push {V A W : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq W]
    (u v : A → V) (F : V → W) (f : A → ℤ) (w : W) :
    (∑ a, ((if F (u a) = w then f a else 0) - if F (v a) = w then f a else 0)) =
      ∑ z ∈ Finset.univ.filter (fun z => F z = w), div u v f z := by
  let S := Finset.univ.filter (fun z => F z = w)
  unfold div
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_fiberwise_eq_sum_filter Finset.univ S u f,
    Finset.sum_fiberwise_eq_sum_filter Finset.univ S v f]
  simp [S, Finset.sum_filter]

theorem push_pair {V A W : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq W]
    (u v : A → V) (F : V → W) (f : A → ℤ)
    (s d : V) (k : ℤ) (h : ∀ z, div u v f z = endpointBalance s d k z) (w : W) :
    (∑ a, ((if F (u a) = w then f a else 0) - if F (v a) = w then f a else 0)) =
      endpointBalance (F s) (F d) k w := by
  rw [push]
  simp_rw [h]
  rw [sum_endpointBalance]
  simp [endpointBalance,eq_comm]

theorem block_sum (f : Fin 17 → ℤ) (k : ℤ)
    (h : ∀ z, div left right f z = endpointBalance 0 10 k z)
    (w : Node n) :
    (∑ i : Fin n, ∑ j, ((if loc i (left j) = w then f j else 0) -
      if loc i (right j) = w then f j else 0)) =
      endpointBalance (port n 0) (port n 1) k w := by
  let b := fun i : Fin (n+1) => if boundary i = w then k else 0
  have step (i : Fin n) : endpointBalance (loc i 0) (loc i 10) k w =
      b i.castSucc - b i.succ := by
    have h₀ : loc i 0 = boundary i.castSucc := by ext; simp [loc,boundary]
    have h₁ : loc i 10 = boundary i.succ := by ext; simp [loc,boundary]; omega
    simp [b,h₀,h₁,endpointBalance,eq_comm]
  simp_rw [fun i => push_pair left right (loc i) f 0 10 k h w, step]
  have h₀ : boundary (0 : Fin (n+1)) = port n 0 := by ext; simp [boundary,port]
  have h₁ : boundary (Fin.last n) = port n 1 := by ext; simp [boundary,port]
  have he : endpointBalance (port n 0) (port n 1) k w = b 0 - b (Fin.last n) := by
    simp [b,h₀,h₁,endpointBalance,eq_comm]
  rw [he,Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc b,Fin.sum_univ_succ b]

theorem balance (n : ℕ) (f : Fin 17 → ℤ) (g : Fin 5 → ℤ) (i : Fin 3) (k D : ℤ)
    (hf : ∀ z, div left right f z = endpointBalance 0 10 k z)
    (hg : ∀ z, div start finish g z =
      endpointBalance 0 (goal i) D z - endpointBalance 0 1 k z)
    (w : Node n) :
    div (tail n) (head n) (join n f g) w = endpointBalance 0 (t n i) D w := by
  have hout : (∑ a, ((if port n (start a) = w then g a else 0) -
      if port n (finish a) = w then g a else 0)) =
      endpointBalance (port n 0) (t n i) D w - endpointBalance (port n 0) (port n 1) k w := by
    rw [push]
    simp_rw [hg]
    rw [Finset.sum_sub_distrib,sum_endpointBalance,sum_endpointBalance]
    simp [endpointBalance,eq_comm,t]
  unfold div
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [tail,head,join]
  rw [block_sum f k hf,hout,add_sub_cancel]
  rfl

end Msverify.K3.Q2.DeficitFamily
