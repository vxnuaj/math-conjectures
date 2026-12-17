/- The flexible two-group exit theorem on the slot network, including both equalities. -/
import Msverify.K3.Independent.Flexible
import Msverify.K3.Independent.RankSplice

namespace Msverify.K3.LastEvent
open Finset Game Game.Network Game.Network.Vertex Ratio
variable {n D b : ℕ} {A K H : Finset (Fin n)} {P : Events n}

theorem groups (P : Events n) (t : Fin n → Fin 3)
    (hp : 0 < b) (hu : b ≤ D) (hn : n = 2*D+b)
    (hx : b ≤ (univ.filter fun i => t i = 0).card)
    (hy : 0 < (univ.filter fun i => t i = 1).card)
    (hj : (univ.filter fun i => t i = 2).card ≤ D) :
    ∃ i j k, t i = 0 ∧ t j = 1 ∧ t k = 0 ∧ Run (vector D b) (D+1) P ![i,j,k] := by
  let v : Fin 3 → ℝ := fun a => (univ.filter fun i => t i = a).card
  let E := P.get
  have vt (a) : (∑ i, if t i = a then (1:ℝ) else 0) = v a := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have total : v 0 + v 1 + v 2 = 2*(D:ℝ)+b := by
    have he : ∑ a, v a = (n:ℝ) := by
      simp_rw [← vt]
      rw [sum_comm]
      simp
    rw [Fin.sum_univ_three] at he
    rw [he]
    exact_mod_cast hn
  have frac := (C1.equationOne_iff (fun i j h => Vertex.sink.inj h)
    (fun i => by simp)).mp (equation E t _ _ (fun _ => by norm_num) vt)
  have h0 : (b:ℝ) ≤ v 0 := by unfold v; exact_mod_cast hx
  have h1 : 0 < v 1 := by unfold v; exact_mod_cast hy
  have h2 : v 2 ≤ D := by unfold v; exact_mod_cast hj
  have h3 : 0 ≤ v 2 := by unfold v; positivity
  have dat : Flexible.Data (Network.tail E) (Network.head E t) source (sink 0) (sink 1)
      (mass E (fun _ => 1)) D b := by
    refine ⟨frac.1,by exact_mod_cast hp,by exact_mod_cast hu,fun S => ?_⟩
    let m : ℝ := ∑ j, if sink j ∈ S then v j else 0
    refine ⟨m,?_,?_,?_,?_,?_,?_⟩
    · exact sum_nonneg fun j _ => by unfold v; split <;> positivity
    · rw [← total]
      unfold m
      rw [Fin.sum_univ_three]
      split_ifs <;> linarith
    · intro h
      unfold m
      rw [Fin.sum_univ_three,if_neg h]
      split_ifs <;> linarith
    · intro h
      unfold m
      rw [Fin.sum_univ_three,if_neg h]
      split_ifs <;> linarith
    · intro h h'
      simp [m,Fin.sum_univ_three,h,h']
      split <;> linarith
    simp only [frac.2,multiflowBalance,Fin.sum_univ_three,sum_add_distrib,
      sum_realEndpointBalance,m]
    rw [← total]
    split <;> ring
  obtain ⟨l,h,r,_,_,_,he⟩ := dat.route (Network.ranked E t) (by simp) (by simp)
  obtain ⟨p,hp0,hpm,hpg⟩ := Network.trace l
  obtain ⟨q,hq0,hqm,hqg⟩ := Network.trace h
  obtain ⟨z,hz0,hzm,hzg⟩ := Network.trace r
  let w : Fin 3 → Fin (P.length+1) → Fin n := ![q,z,p]
  refine ⟨q 0,z 0,p 0,hq0,hz0,hp0,?_⟩
  have eq : ![q 0,z 0,p 0] = fun i => w i 0 := by funext i; fin_cases i <;> rfl
  rw [eq]
  refine assemble P w (fun i m => ?_) (fun m => ?_)
  · fin_cases i
    · exact hqm m
    · exact hzm m
    exact hpm m
  have ha := he (gate m)
  rw [hpg,hqg,hzg,mass,sum_const,nsmul_eq_mul,mul_one] at ha
  apply (fit_iff (D:=D) (b:=b)).mpr
  change |((if q m.succ ∈ P.get m then (D:ℤ) else 0) +
      (if z m.succ ∈ P.get m then (D:ℤ) else 0) +
      (if p m.succ ∈ P.get m then (b:ℤ) else 0)) - ((P.get m).card : ℤ)| ≤ (D:ℤ)
  dsimp only [E] at ha
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  split_ifs at ha ⊢ <;> simpa [add_comm,add_left_comm,add_assoc] using ha

theorem flexible (P : Events n) (hp : 0 < b) (hu : b ≤ D) (hn : n = 2*D+b)
    (dis : Disjoint A K) (hx : b ≤ A.card) (hy : 0 < K.card)
    (both : D+b ≤ A.card + K.card) :
    ∃ i ∈ A, ∃ j ∈ K, ∃ k ∈ A, Run (vector D b) (D+1) P ![i,j,k] := by
  let t (i : Fin n) : Fin 3 := if i ∈ A then 0 else if i ∈ K then 1 else 2
  have eq0 (i) : t i = 0 ↔ i ∈ A := by unfold t; split_ifs <;> simp_all
  have eq1 (i) : t i = 1 ↔ i ∈ K := by
    by_cases a : i ∈ A
    · simp [t,a,disjoint_left.mp dis a]
    simp [t,a]
  have eq2 (i) : t i = 2 ↔ i ∉ A ∪ K := by
    unfold t; rw [mem_union]; split_ifs <;> simp_all
  have s0 : univ.filter (fun i => t i = 0) = A := by ext; simp [eq0]
  have s1 : univ.filter (fun i => t i = 1) = K := by ext; simp [eq1]
  have s2 : univ.filter (fun i => t i = 2) = univ \ (A ∪ K) := by ext; simp [eq2]
  obtain ⟨i,j,k,hi,hj,hk,h⟩ := groups P t hp hu hn (by rwa [s0]) (by rwa [s1])
    (by rw [s2,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint dis]; omega)
  exact ⟨i,(eq0 i).mp hi,j,(eq1 j).mp hj,k,(eq0 k).mp hk,h⟩

theorem remap {f g : Pos n} (h : Run (vector D b) (D+1) (H::P) f)
    (m : ∀ i, Forward.Exchange H (f i) (g i)) :
    Run (vector D b) (D+1) (H::P) g := by
  cases h with
  | step pre fit mv =>
    refine .step pre fit (fun i => ?_)
    rcases mv i with eq | ⟨a,c⟩
    · rw [eq]; exact m i
    rcases m i with e | ⟨_,d⟩
    · exact Or.inr ⟨a,e ▸ c⟩
    exact Or.inr ⟨a,d⟩

theorem together (P : Events n) (hp : 0 < b) (hu : b ≤ D) (hn : n = 2*D+b)
    (dis : Disjoint H K) (hx : b ≤ H.card) (hy : 0 < K.card)
    (both : D+b ≤ H.card + K.card) :
    ∃ j ∈ K, ∀ i ∈ H, ∀ k ∈ H, Run (vector D b) (D+1) (H::P) ![i,j,k] := by
  obtain ⟨x,hx',j,hj,y,hy',h⟩ := flexible (H::P) hp hu hn dis hx hy both
  refine ⟨j,hj,fun i hi k hk => remap h ?_⟩
  intro a
  fin_cases a
  · exact Or.inr ⟨hx',hi⟩
  · exact Or.inl rfl
  exact Or.inr ⟨hy',hk⟩

theorem full (P : Events n) (hp : 0 < b) (hu : b ≤ D) (hn : n = 2*D+b)
    (big : D+b < H.card) (f : Pos n) (inside : ∀ i, f i ∈ H) :
    Run (vector D b) (D+1) (H::P) f := by
  have h0 := inside 0
  have hx : b ≤ (H.erase (f 0)).card := by rw [card_erase_of_mem h0]; omega
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := flexible (H::P) hp hu hn
    (show Disjoint (H.erase (f 0)) {f 0} by simp) hx (by simp)
    (by rw [card_erase_of_mem h0,card_singleton]; omega)
  apply remap h
  intro a
  refine Or.inr ⟨?_,inside a⟩
  fin_cases a
  · exact mem_of_mem_erase hi
  · exact (mem_singleton.mp hj).symm ▸ h0
  exact mem_of_mem_erase hk

theorem exterior (P : Events n) (hp : 0 < b) (hu : b ≤ D) (hn : n = 2*D+b)
    (big : D+b < H.card) {x y w : Fin n} (hx : x ∈ H) (hy : y ∈ H) (hw : w ∉ H) :
    Run (vector D b) (D+1) (H::P) ![x,w,y] := by
  obtain ⟨j,hj,h⟩ := together P hp hu hn
    (show Disjoint H {w} by simp [hw]) (by omega) (by simp) (by omega)
  rw [mem_singleton] at hj
  subst j
  exact h x hx y hy

end Msverify.K3.LastEvent
