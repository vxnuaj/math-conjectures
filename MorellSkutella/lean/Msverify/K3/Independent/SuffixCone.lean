/- A tied failure admits a supported covering path missing both
heavy terminals, even if one of them can reach the light terminal. -/
import Msverify.K3.Independent.SuffixDelete
import Msverify.K3.Independent.Depth

namespace Msverify.K3.Independent.Suffix.Region

open Finset Omit Frontier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f t v w : V} {x : A → ℝ} {D b : ℝ} {C S : Finset V}

open Depth Q2.JointFractional

omit [DecidableEq A] in
theorem To.lt (h : To tail head x s t) (hne : t ≠ s) {r : V → ℕ}
    (hr : ∀ i, r (tail i) < r (head i)) : r s < r t := by
  let S := univ.filter fun v => v = s ∨ r s < r v
  have hs : Shut tail head x S := by
    intro i hi
    obtain ⟨_,ht,hh⟩ := mem_filter.mp hi
    have he : r s ≤ r (tail i) := by
      rcases (mem_filter.mp ht).2 with he|he
      · rw [he]
      exact he.le
    exact (hh (mem_filter.mpr ⟨mem_univ _,Or.inr (he.trans_lt (hr i))⟩)).elim
  exact (mem_filter.mp (h S hs (by simp [S]))).2.resolve_left hne

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem end_mem (p : DirectedPath tail head s t) : t ∈ s :: p.arcs.map head :=
  List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨p.arcs.getLast p.arcs_ne_nil,List.getLast_mem p.arcs_ne_nil,p.end_eq⟩)

variable {I : K3Instance tail head} {X : K3FractionalFlow tail head I}

theorem source_reaches (X : K3FractionalFlow tail head I) (he : I.d1 = I.d2)
    (i : Fin 3) : To tail head X.aggregate I.source (I.terminal i) := by
  intro S hs hm
  have hc := X.aggregate_cut_identity S
  rw [hs.zero (X.isFractional tail head).1,if_pos hm,he] at hc
  have hn := sum_nonneg (s := inCut tail head S)
    (fun e _ => (X.isFractional tail head).1 e)
  fin_cases i <;> by_contra hv <;>
    split_ifs at hc <;> first | contradiction | linarith [I.d2_pos,I.d3_pos]

theorem far_terminal (X : K3FractionalFlow tail head I) (he : I.d1 = I.d2)
    (i : Fin 3) (hf : ∀ p : DirectedPath tail head I.source (I.terminal 2),
      I.terminal i ∉ I.source :: p.arcs.map head) :
    I.terminal i ∈ away tail head X.aggregate (I.terminal 2) := by
  refine mem_away.mpr fun ht => ?_
  by_cases hne : I.terminal 2 = I.terminal i
  · obtain ⟨P,_⟩ := Depth.thread X he
    exact hf P (hne ▸ end_mem P)
  have nn := (X.isFractional tail head).1
  obtain ⟨P,hP⟩ := (source_reaches X he i).path I.dag nn (I.terminal_ne_source i)
  obtain ⟨Q,_⟩ := ht.path I.dag nn hne
  obtain ⟨R,hR⟩ := append_path I.dag (I.terminal_ne_source 2) P Q
  have hm := (List.mem_cons.mp (end_mem P)).resolve_left (I.terminal_ne_source i)
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp hm
  have hr : R.flow a = 1 := by
    have := (P.flow_eq_one_iff_mem a).mpr ha
    have := Q.flow_nonneg a
    have := hR a
    have := R.flow_le_one a
    omega
  exact hf R (List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨a,(R.flow_eq_one_iff_mem a).mp hr,heq⟩))

def Order (I : K3Instance tail head) (u f : V) : Prop :=
  u = I.terminal 0 ∧ f = I.terminal 1 ∨ u = I.terminal 1 ∧ f = I.terminal 0

omit [Fintype V] in
theorem Order.final (he : I.d1 = I.d2) (ho : Order I u f)
    (hg : Good tail head I.source u f (I.terminal 2) X.aggregate I.d2 I.d3) :
    ∃ p, FinalGood tail head X p := by
  obtain ⟨P,Q,R,_,_,_,hb⟩ := hg
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨triple (t := I.terminal) P Q R,fun a => ?_⟩
    rw [routingLoad,Fin.sum_univ_three]
    change |I.d1*(P.flow a : ℝ) + I.d2*(Q.flow a : ℝ) + I.d3*(R.flow a : ℝ) -
      X.aggregate a| ≤ I.d1
    rw [he]
    exact hb a
  refine ⟨triple (t := I.terminal) Q P R,fun a => ?_⟩
  rw [routingLoad,Fin.sum_univ_three]
  change |I.d1*(Q.flow a : ℝ) + I.d2*(P.flow a : ℝ) + I.d3*(R.flow a : ℝ) -
    X.aggregate a| ≤ I.d1
  rw [he,add_comm (I.d2 * (Q.flow a : ℝ)) _]
  exact hb a

theorem Order.different (he : I.d1 = I.d2) (bad : Fails X) (ho : Order I u f) :
    I.terminal 2 ≠ u := by
  intro hu
  subst u
  have hf : f ≠ I.source := by
    rcases ho with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact I.terminal_ne_source _
  obtain ⟨R,P,Q,hr,hp,hq,hb⟩ := (LatePair.data X he ho).route I.dag (I.terminal_ne_source 2) hf
  refine bad (ho.final he ⟨P,Q,R,hp,hq,hr,fun i => ?_⟩)
  rw [add_comm (_+_),← add_assoc]
  exact hb i

theorem Order.scene (he : I.d1 = I.d2) (bad : Fails X) (ho : Order I u f)
    (hu : To tail head X.aggregate u (I.terminal 2))
    (hf : f ∈ away tail head X.aggregate (I.terminal 2)) :
    Scene tail head I.source u f (I.terminal 2) X.aggregate I.d2 I.d3
      (ancestors tail head X.aggregate u) := by
  obtain ⟨p,hp⟩ := Depth.thread X he
  obtain ⟨_,_,hl,hh⟩ := bad.high he hp
  have hne := ho.different he bad
  have hn : u ≠ I.source ∧ To tail head X.aggregate I.source u := by
    rcases ho with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact ⟨I.terminal_ne_source _,source_reaches X he _⟩
  refine ⟨I.dag,(X.isFractional tail head).1,I.d3_pos,by linarith,
    mem_anc.mpr ⟨hn.1.symm,hn.2⟩,by simp [mem_anc],?_,?_,hne,hu,hf,?_,?_,?_⟩
  · intro hm
    exact mem_away.mp hf ((mem_anc.mp hm).2.trans hu)
  · intro hm
    obtain ⟨r,hr⟩ := I.dag
    exact (hu.lt hne hr).not_ge ((mem_anc.mp hm).2.rank hr)
  · intro i hi hm
    exact before_head I.dag hi (mem_anc.mp hm).2
  · intro i hi hu
    exact before_head I.dag hi (hu.symm ▸ To.id u)
  intro S
  rw [crossing_identity,X.aggregate_cut_identity,he]
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs <;> ring

theorem Order.omit_other (he : I.d1 = I.d2) (bad : Fails X) (ho : Order I u f)
    (hf : f ∈ away tail head X.aggregate (I.terminal 2)) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Covers X.aggregate (I.d2+I.d3) P ∧ u ∉ I.source :: P.arcs.map head ∧
        f ∉ I.source :: P.arcs.map head := by
  have miss (P : DirectedPath tail head I.source (I.terminal 2)) (hp : Supported X.aggregate P) :
      f ∉ I.source :: P.arcs.map head := fun hm =>
    not_away (Detour.closed_suffix I.dag P hp hm _ away_shut hf)
  obtain ⟨P,hp⟩ := Depth.thread X he
  by_cases hm : u ∈ I.source :: P.arcs.map head
  · have hu : To tail head X.aggregate u (I.terminal 2) :=
      fun S hs => Detour.closed_suffix I.dag P hp.1 hm S hs
    have h := ho.scene he bad hu hf
    have hlt : mass tail head X.aggregate (ancestors tail head X.aggregate u) {u} +
        mass tail head X.aggregate (ancestors tail head X.aggregate u)
          (away tail head X.aggregate (I.terminal 2)) < I.d2+I.d3 :=
      lt_of_not_ge fun hge => bad (ho.final he (h.solve hge))
    obtain ⟨q,hq,hall,huq⟩ := h.delete hlt
    exact ⟨q,⟨hq,fun _ _ i _ hi => hall i hi⟩,huq,miss q hq⟩
  exact ⟨P,hp,hm,miss P hp.1⟩

/-- A tied failure admits a covering guide missing both heavy terminals. -/
theorem both_missed (he : I.d1 = I.d2) (bad : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Covers X.aggregate (I.d2+I.d3) P ∧ I.terminal 0 ∉ I.source :: P.arcs.map head ∧
      I.terminal 1 ∉ I.source :: P.arcs.map head := by
  obtain ⟨i,hi,hf⟩ := LatePair.omitted X he bad
  have hh := far_terminal X he i hf
  rcases hi with rfl|rfl
  · obtain ⟨P,hp,hu,hf⟩ := Order.omit_other he bad
      (show Order I (I.terminal 1) (I.terminal 0) from Or.inr ⟨rfl,rfl⟩) hh
    exact ⟨P,hp,hf,hu⟩
  exact Order.omit_other he bad (Or.inl ⟨rfl,rfl⟩) hh

end Msverify.K3.Independent.Suffix.Region
