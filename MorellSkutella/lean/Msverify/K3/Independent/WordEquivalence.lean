/- A graph-free reformulation of the entire three-demand question. -/
import Msverify.K3.Independent.Word
import Msverify.K3.Live.EqualTop

namespace Msverify.K3.Word

open Finset Forward Vertex

def Selection : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (t : Ω → Fin 3) (d : Fin 3 → ℝ),
    (∀ i, 0 < p i) → (∀ j, 0 < d j) → Antitone d → d 0 = d 1 →
    (∀ j, (∑ i, if t i = j then p i else 0) = d j) →
    ∀ L : List (Finset Ω), ∃ i j k, t i = 0 ∧ t j = 1 ∧ t k = 2 ∧
      History p (d 1) (d 2) L i j k

theorem sufficient (solve : Selection) : C1.ThreeDemands := by
  apply EqualTop.iff_tied.mpr
  intro V A fv fa ev ea u v I X ht ho he
  classical
  obtain ⟨w,⟨W⟩⟩ := Packets.data X
  apply of_history W he (allow := fun _ => True) (fun _ => trivial)
  intro L _
  obtain ⟨i,j,k,hi,hj,hk,h⟩ := solve _ W.value W.label I.demand W.positive I.demand_pos
    (EqualTop.order I) he W.atLabel L
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,j,mem_filter.mpr ⟨mem_univ _,hj⟩,
    k,mem_filter.mpr ⟨mem_univ _,hk⟩,h⟩

theorem assemble {Ω : Type*} [DecidableEq Ω] {p : Ω → ℝ} {D b : ℝ}
    (L : List (Finset Ω)) (f g h : Fin (L.length+1) → Ω)
    (hf : ∀ m : Fin L.length, Exchange (L.get m) (f m.succ) (f m.castSucc))
    (hg : ∀ m : Fin L.length, Exchange (L.get m) (g m.succ) (g m.castSucc))
    (hh : ∀ m : Fin L.length, Exchange (L.get m) (h m.succ) (h m.castSucc))
    (fit : ∀ m : Fin L.length,
      |load D b (L.get m) (f m.succ) (g m.succ) (h m.succ) - ∑ i ∈ L.get m, p i| ≤ D) :
    History p D b L (f 0) (g 0) (h 0) := by
  induction L with
  | nil => exact .free ..
  | cons E L ih =>
    have prior := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
      (fun m => hf m.succ) (fun m => hg m.succ) (fun m => hh m.succ)
      (fun m => fit m.succ)
    exact .step prior (fit 0) (hf 0) (hg 0) (hh 0)

theorem necessary (solve : C1.ThreeDemands) : Selection := by
  intro Ω fo eo p t d hp hd hs he ht L
  let E := L.get
  obtain ⟨r,hr⟩ := solve _ _ (tail E) (head E t) source sink d (mass E p)
    ((C1.ranked_iff_acyclic _ _).mp (ranked E t))
    (fun i j hij => Vertex.sink.inj hij) (fun i => by simp) hd
    (equation E t p d (fun i => (hp i).le) ht)
  obtain ⟨f,tf,hf,ef⟩ := trace (r 0)
  obtain ⟨g,tg,hg,eg⟩ := trace (r 1)
  obtain ⟨h,th,hh,eh⟩ := trace (r 2)
  refine ⟨_,_,_,tf,tg,th,assemble L f g h hf hg hh ?_⟩
  intro m
  specialize hr (gate m)
  rw [C1.largest_eq_of_sorted hs,routingLoad,Fin.sum_univ_three,he,ef,eg,eh] at hr
  simp only [E,mass,Int.cast_ite,Int.cast_one,Int.cast_zero,mul_ite,mul_one,mul_zero] at hr
  rw [abs_le,load]
  constructor <;> linarith

theorem equivalent : C1.ThreeDemands ↔ Selection := ⟨necessary,sufficient⟩

end Msverify.K3.Word
