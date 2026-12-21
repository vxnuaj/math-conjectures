/- Both attained optima, with the same labels as the lower bounds. -/
import Msverify.Counterexample.Nine

namespace Msverify.Nine

open Node Case Letter Link Pair Spur Joint Elbow

def witness : (r : Case) → Routes r
  | nine => fun
    | .inl (i,A) => by
      refine ⟨[link i e35,link i e34,link i e33,link i e27,link i e21,link i e18,link i e9,link i e8,link i e7,link i e1],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
    | .inl (i,B) => by
      refine ⟨[link i e35,link i e24,link i e23,link i e22,link i e18,link i e15,link i e14,link i e13,link i e10,link i e2],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
    | .inl (i,C) => by
      refine ⟨[link i e35,link i e34,link i e33,link i e32,link i e26,link i e19,link i e17,link i e16,link i e14,link i e4,link i e3],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
    | .inr (.inl (i,U)) => by
      refine ⟨[spur i f19,spur i f7,spur i f1],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [spur,tail,head,minor]
    | .inr (.inl (i,V)) => by
      refine ⟨[spur i f19,spur i f17,spur i f16,spur i f15,spur i f5,spur i f3,spur i f2],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [spur,tail,head,minor]
    | .inr (.inr ()) => by
      refine ⟨[spur (⟨0,by decide⟩) f21,spur (⟨0,by decide⟩) f13,spur (⟨0,by decide⟩) f12,spur (⟨0,by decide⟩) f0],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [spur,tail,head,center]
  | ten => fun
    | .inl (i,A) =>
      if i.val = 0 then by
        refine ⟨[link i e35,link i e34,link i e33,link i e32,link i e26,link i e19,link i e17,link i e6,link i e1],
          ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
      else by
        refine ⟨[link i e35,link i e34,link i e33,link i e27,link i e21,link i e18,link i e9,link i e8,link i e7,link i e1],
          ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
    | .inl (i,B) =>
      if i.val = 0 then by
        refine ⟨[link i e35,link i e34,link i e12,link i e10,link i e2],
          ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
      else by
        refine ⟨[link i e35,link i e24,link i e23,link i e22,link i e18,link i e15,link i e14,link i e13,link i e10,link i e2],
          ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
    | .inl (i,C) =>
      if i.val = 0 then by
        refine ⟨[link i e35,link i e34,link i e33,link i e27,link i e21,link i e18,link i e15,link i e14,link i e4,link i e3],
          ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
      else by
        refine ⟨[link i e35,link i e34,link i e33,link i e32,link i e26,link i e19,link i e17,link i e16,link i e14,link i e4,link i e3],
          ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,major]
    | .inr (.inl (i,_)) => Fin.elim0 i
    | .inr (.inr ()) => by
      refine ⟨[link (⟨0,by decide⟩) e30,link (⟨0,by decide⟩) e29,link (⟨0,by decide⟩) e28,link (⟨0,by decide⟩) e21,link (⟨0,by decide⟩) e18,link (⟨0,by decide⟩) e9,link (⟨0,by decide⟩) e0],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,center]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem attain (r : Case) (e : Arc r) : |load (witness r) e - x e| ≤ high r + 1 := by
  rcases e with ⟨i,k⟩|⟨i,k⟩
  all_goals simp only [load,routingLoad,Index,Fintype.sum_sum_type,Fintype.sum_prod_type,
    letter_sum,pair_sum,Fintype.sum_unique]
  all_goals cases r
  all_goals try exact Fin.elim0 i
  all_goals
    have eq2 (g : Fin (count nine) → ℝ) :
        ∑ i, g i = g ⟨0,by decide⟩ + g ⟨1,by decide⟩ := Fin.sum_univ_two g
    have eq3 (g : Fin (count ten) → ℝ) :
        ∑ i, g i = g ⟨0,by decide⟩ + g ⟨1,by decide⟩ + g ⟨2,by decide⟩ :=
      Fin.sum_univ_three g
    have eq0 (g : Fin (extra ten) → ℝ) : ∑ i, g i = 0 := by
      change (∑ i : Fin 0, g i) = 0
      simp
    have eq1 (g : Fin (extra nine) → ℝ) : ∑ i, g i = g ⟨0,by decide⟩ :=
      Fin.sum_univ_one g
    simp only [eq0,eq1,eq2,eq3]
  all_goals simp [demand,high,low,witness,
    DirectedPath.flow,arcListFlow,link,spur]
  all_goals fin_cases i
  all_goals cases k
  all_goals simp +decide [x,abs_le,longMass,shortMass]
  all_goals norm_num

theorem exact_error (r : Case) :
    (∀ p : Routing tail head source (sink ∘ labels r),
      ∃ e, high r + 1 ≤ |routingLoad tail head (demand ∘ labels r) p e - x e|) ∧
    (∃ p : Routing tail head source (sink ∘ labels r),
      ∀ e, |routingLoad tail head (demand ∘ labels r) p e - x e| ≤ high r + 1) := by
  refine ⟨discrepancy r,fun i => witness r (labels r i),fun e => ?_⟩
  have he : routingLoad tail head (demand ∘ labels r) (terminal := sink ∘ labels r)
      (fun i => witness r (labels r i)) e = load (witness r) e :=
    Equiv.sum_comp (labels r) (fun j => demand j * ((witness r j).flow e : ℝ))
  rw [he]
  exact attain r e

end Msverify.Nine
