/- Exact strand information for the event network in both directions. -/
import Msverify.K3.Independent.FiniteNetwork

namespace Msverify.K3.Game.Network
open Finset Forward Vertex

variable {Ω : Type*} [DecidableEq Ω] [Fintype Ω] {n r : ℕ}
  {E : Fin n → Finset Ω} {t : Ω → Fin r} {j : Fin r}

theorem detailed (q : Track E t j) :
    ∃ f : Fin (n+1) → Ω, t (f 0) = j ∧
      (∀ m : Fin n, Exchange (E m) (f m.succ) (f m.castSucc)) ∧
      (∀ l i, q.flow (strand l i) = if i = f l then 1 else 0) ∧
      ∀ m : Fin n, q.flow (gate m) = if f m.succ ∈ E m then 1 else 0 := by
  choose f hf using picked q
  refine ⟨f,?_,?_,hf,?_⟩
  · have he := DirectedPath.div_flow (tail E) (head E t) q (sink j)
    rw [div_sink] at he
    have eq (i) : (if t i = j then q.flow (strand 0 i) else 0) =
        if i = f 0 then (if t (f 0) = j then (1:ℤ) else 0) else 0 := by
      rw [hf]
      by_cases h : i = f 0 <;> simp [h]
    simp only [eq,sum_ite_eq',mem_univ,if_true,endpointBalance] at he
    by_contra hn
    simp [hn] at he
  · intro m
    by_cases hn : f m.succ = f m.castSucc
    · exact Or.inl hn
    right
    constructor
    · by_contra h
      have he := idle q m (f m.succ) h
      simp [hf,hn] at he
    by_contra h
    have he := idle q m (f m.castSucc) h
    simp [hf,Ne.symm hn] at he
  · intro m
    rw [← in_gate]
    simp [hf]



def follow (E : Fin n → Finset Ω) (f : Fin (n+1) → Ω) : Arc Ω n → ℤ
  | .inl (l,i) => if i = f l then 1 else 0
  | .inr m => if f m.succ ∈ E m then 1 else 0

theorem lift_track (f : Fin (n+1) → Ω) (h : t (f 0) = j)
    (move : ∀ m, Exchange (E m) (f m.succ) (f m.castSucc)) :
    ∃ q : Track E t j, ∀ a, q.flow a = follow E f a := by
  have bal : IntegralMultiflow (tail E) (head E t) source
      (fun _ : Fin 1 => sink j) (fun _ => 1) (follow E f) := by
    refine ⟨?_,fun v => ?_⟩
    · rintro (⟨l,i⟩|m) <;> simp [follow] <;> split <;> norm_num
    simp only [intMultiflowBalance,Fin.sum_univ_one]
    cases v with
    | source => rw [div_source]; simp [follow,endpointBalance]
    | sink k =>
      rw [div_sink, sum_eq_single (f 0)]
      · by_cases e : j = k <;> simp [follow,h,endpointBalance,e,Ne.symm]
      · intro i _ hi; simp [follow,hi]
      · simp
    | enter m => rw [div_enter]; simp [follow,endpointBalance]
    | leave m =>
      have e : f m.succ ∈ E m ↔ f m.castSucc ∈ E m := by
        rcases move m with eq|hh
        · rw [eq]
        · exact iff_of_true hh.1 hh.2
      rw [div_leave]
      simp [follow,endpointBalance,e]
    | stay m i =>
      rw [div_pass]
      rcases move m with eq|hh
      · simp [follow,endpointBalance,eq]
      by_cases e : i ∈ E m
      · simp [e,endpointBalance]
      have a : i ≠ f m.succ := fun h => e (h.symm ▸ hh.1)
      have b : i ≠ f m.castSucc := fun h => e (h.symm ▸ hh.2)
      simp [e,endpointBalance,follow,a,b]
  obtain ⟨p,hp⟩ := Eight.units (ranked E t) (fun _ => by simp) bal
  exact ⟨p 0,fun a => by simpa using (hp a).symm⟩

variable {k : ℕ}
theorem read_last {t : Fin n → Fin k} {d : Fin k → ℕ} {R : ℕ}
    (L : List (Finset (Fin n)))
    (p : Routing (Network.tail L.get) (Network.head L.get t) source sink)
    (hp : ∀ a, |routingLoad (Network.tail L.get) (Network.head L.get t)
      (fun i => (d i : ℝ)) p a - mass L.get (fun _ => 1) a| < (R : ℝ)) :
    ∃ f, (∀ i, t (f i) = i) ∧ Run d R L f ∧
      ∀ i j, (p i).flow (strand 0 j) = if j = f i then 1 else 0 := by
  let E := L.get
  choose f tf hf hs hg using fun i => detailed (p i)
  refine ⟨_,tf,assemble L f hf ?_,fun i => hs i 0⟩
  intro m
  have hl : routingLoad (Network.tail E) (Network.head E t)
      (fun i => (d i : ℝ)) p (gate m) =
      (weight d (L.get m) (fun i => f i m.succ) : ℝ) := by
    rw [routingLoad,weight,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [hg]
    simp [mul_ite]
  specialize hp (gate m)
  rw [hl, mass, sum_const, nsmul_eq_mul, mul_one] at hp
  exact_mod_cast hp


end Msverify.K3.Game.Network
