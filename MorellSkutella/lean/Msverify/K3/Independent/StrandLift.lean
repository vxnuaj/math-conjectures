/- Realizing a finite history with exact strand and gate errors. -/
import Msverify.K3.Independent.StrandTrace
namespace Msverify.K3.Game.Network

open Forward Finset Vertex
variable {k n : ℕ} {d : Fin k → ℕ} {R : ℕ}

def Safe (d : Fin k → ℕ) (R : ℕ) (g : Fin k → Fin n) : Prop :=
  ∀ j, |(∑ i, if g i = j then (d i : ℤ) else 0) - 1| < (R : ℤ)

def Lines (d : Fin k → ℕ) (R : ℕ) (L : List (Finset (Fin n))) (g : Fin k → Fin n) : Prop :=
  ∃ f : Fin k → Fin (L.length+1) → Fin n,
    (∀ i, f i 0 = g i) ∧
    (∀ i, ∀ m : Fin L.length, Exchange (L.get m) (f i m.succ) (f i m.castSucc)) ∧
    (∀ m : Fin L.length,
      |weight d (L.get m) (fun i => f i m.succ) - ((L.get m).card : ℤ)| < (R : ℤ)) ∧
    ∀ l, Safe d R (fun i => f i l)

theorem initial {g : Fin k → Fin n} (h : Safe d R g) : Lines d R [] g :=
  ⟨fun i _ => g i,fun _ => rfl,fun _ m => Fin.elim0 m,fun m => Fin.elim0 m,fun _ => h⟩

theorem extend {g h : Fin k → Fin n} {E : Finset (Fin n)} {L : List (Finset (Fin n))}
    (prior : Lines d R L g)
    (fit : |weight d E g - (E.card : ℤ)| < (R : ℤ))
    (move : ∀ i, Exchange E (g i) (h i)) (ok : Safe d R h) :
    Lines d R (E::L) h := by
  obtain ⟨f,e,mv,gate,safe⟩ := prior
  let u (i) : Fin (L.length+2) → Fin n := Fin.cons (h i) (f i)
  refine ⟨u,fun _ => rfl,?_,?_,?_⟩
  · intro i m
    refine Fin.cases ?_ (fun j => ?_) m
    · change Exchange E (f i 0) (h i)
      rw [e]; exact move i
    · change Exchange (L.get j) (f i j.succ) (f i j.castSucc)
      exact mv i j
  · intro m
    refine Fin.cases ?_ (fun j => ?_) m
    · change |weight d E (fun i => f i 0) - (E.card : ℤ)| < (R : ℤ)
      simp_rw [e]
      exact fit
    · exact gate j
  · intro l
    exact Fin.cases ok safe l

theorem realize {g : Fin k → Fin n} {t : Fin n → Fin k} {L : List (Finset (Fin n))}
    (ht : ∀ i, t (g i) = i) (h : Lines d R L g) :
    ∃ p : Routing (tail L.get) (head L.get t) source sink,
      (∀ a, |routingLoad (tail L.get) (head L.get t)
        (fun i => (d i : ℝ)) p a - mass L.get (fun _ => 1) a| < (R : ℝ)) ∧
      ∀ i j, (p i).flow (strand 0 j) = if j = g i then 1 else 0 := by
  obtain ⟨f,e,mv,gateFit,safe⟩ := h
  choose p hp using fun i => lift_track (f i) (show t (f i 0) = i by rw [e,ht]) (mv i)
  refine ⟨p,?_,fun i j => by rw [hp]; simp [follow,e]⟩
  rintro (⟨l,j⟩|m)
  · have eq : routingLoad (tail L.get) (head L.get t) (fun i => (d i : ℝ)) p (strand l j) =
        ((∑ i, if f i l = j then (d i : ℤ) else 0 : ℤ) : ℝ) := by
      rw [routingLoad,Int.cast_sum]
      apply sum_congr rfl
      intro i _
      rw [hp]
      simp [follow,mul_ite,eq_comm]
    rw [eq,mass]
    exact_mod_cast safe l j
  have eq : routingLoad (tail L.get) (head L.get t) (fun i => (d i : ℝ)) p (gate m) =
      (weight d (L.get m) (fun i => f i m.succ) : ℝ) := by
    rw [routingLoad,weight,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [hp]
    simp [follow,mul_ite]
  rw [eq,mass,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast gateFit m

end Msverify.K3.Game.Network
