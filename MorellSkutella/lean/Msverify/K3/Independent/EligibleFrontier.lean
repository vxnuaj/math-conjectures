/- Choose a frontier from a positive covering path, even if other large
arcs later in the graph cannot reach the light terminal on support. -/
import Msverify.K3.Independent.Depth

namespace Msverify.K3.Frontier

open Q2.JointFractional Direct Omit Depth

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {C : Finset V} {H : A} {P : DirectedPath tail head I.source (I.terminal 2)}

theorem Split.repair (h : Split X C H) (p : Routing tail head I.source I.terminal)
    (hc : ∀ a, head a ∉ C → ⌊z X a⌋ ≤ pathLoad p a ∧ pathLoad p a ≤ ⌈z X a⌉) :
    ∃ r : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate r ∧ ∀ a, tail a ∉ C → r.flow a = (p 2).flow a := by
  obtain ⟨a,ha,hp⟩ := path_exit h.init h.src (h.dest 2) (p 2)
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  obtain ⟨_,_,R,_,_,hs,_⟩ :=
    (h.input ha (h.cross p hc 2 a ha hp)).route I.dag (h.ne hH) (h.ne ha)
  obtain ⟨r,hr⟩ := splice I.dag h.init h.src (h.dest 2) (p 2) ha hp R hs
  refine ⟨r,?_,fun e he => by rw [hr,if_neg he]⟩
  intro e he
  rw [hr] at he
  split at he
  · simpa [early,‹tail e ∈ C›] using hs e he
  rename_i ht
  by_contra hn
  have hh := (hc e (fun hm => ht (h.init e hm))).2
  have hz := le_antisymm (not_lt.mp hn) ((X.isFractional tail head).1 e)
  simp only [z,ForcedFull.mass,h.tied,sub_self,zero_mul,hz,zero_div,
    Int.ceil_zero,pathLoad] at hh
  have := (p 0).flow_nonneg e
  have := (p 1).flow_nonneg e
  omega

theorem eligible_split (ht : I.d1 = I.d2) (bad : Fails X)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    ∃ C H, Split X C H ∧ P.flow H = 1 ∧
      ∀ p : Routing tail head I.source I.terminal,
        (∀ a, head a ∉ C → ⌊z X a⌋ ≤ pathLoad p a ∧ pathLoad p a ≤ ⌈z X a⌉) → Late X C p := by
  obtain ⟨ρ,hr⟩ := I.dag
  let E := Finset.univ.filter fun a =>
    I.d2 + I.d3 < X.aggregate a ∧ P.flow a = 1
  have mem (a : A) : a ∈ E ↔ I.d2 + I.d3 < X.aggregate a ∧ P.flow a = 1 := by simp [E]
  obtain ⟨e,he,hx,_⟩ := bad.high ht hp
  obtain ⟨H,hH,hmax⟩ := Finset.exists_max_image E (fun a => ρ (head a))
    ⟨e,(mem e).mpr ⟨hx,he⟩⟩
  obtain ⟨hh,hpH⟩ := (mem H).mp hH
  have h2 := head_le hr P hpH
  let C := Finset.univ.filter fun v => ρ v < ρ (head H)
  have left : tail H ∈ C := by simp [C,hr H]
  have right : head H ∉ C := by simp [C]
  have init (a) (ha : head a ∈ C) : tail a ∈ C := by
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
    exact (hr a).trans ha
  have hi : inCut tail head C = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨_,hne,hm⟩ := Finset.mem_filter.mp he
    exact hne (init e hm)
  have hd : I.terminal 2 ∉ C := by simp [C,not_lt,h2]
  have hc := X.aggregate_cut_identity C
  have he := Finset.single_le_sum (f := X.aggregate)
    (fun e _ => (X.isFractional tail head).1 e)
    (show H ∈ outCut tail head C by simp [outCut,left,right])
  rw [hi,Finset.sum_empty,ht,if_neg hd] at hc
  have hs : I.source ∈ C ∧ I.terminal 0 ∉ C ∧ I.terminal 1 ∉ C := by
    split_ifs at hc <;> first | linarith [I.d2_pos,I.d3_pos] | tauto
  have h : Split X C H := by
    refine ⟨ht,init,hs.1,?_,left,right,hh⟩
    intro i
    fin_cases i
    · exact hs.2.1
    · exact hs.2.2
    exact hd
  refine ⟨C,H,h,hpH,fun p hwin a ha => ?_⟩
  apply local_bound ht p (hwin a fun h => ha (init a h))
  intro h1
  by_contra! hhigh
  obtain ⟨q,hq,heq⟩ := h.repair p hwin
  have hm := hmax a ((mem a).mpr ⟨hhigh,hp.2 q hq a ((heq a ha).trans h1) hhigh.le⟩)
  exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hr a).trans_le hm⟩)

theorem eligible (ht : I.d1 = I.d2) (bad : Fails X)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    ∃ C H a, Obstruction X C H a ∧ P.flow H = 1 := by
  obtain ⟨C,H,h,hpH,hL⟩ := eligible_split ht bad hp
  have hn (p) (hl : Late X C p) (hc : Cross X C p) (hp : (p 2).flow H = 1) :
      ¬ ((p 0).flow H = 1 ∨ (p 1).flow H = 1) :=
    fun hh => bad (h.red p hl hc hp hh)
  obtain ⟨p,h2,hc⟩ := h.round
  have hl := hL p hc
  have hp := h.cross p hc
  have hh : (p 0).flow H = 1 ∧ (p 1).flow H = 1 := by
    have := hn p hl hp
    have := (p 0).flow_eq_zero_or_one H
    have := (p 1).flow_eq_zero_or_one H
    have := (p 2).flow_eq_zero_or_one H
    unfold pathLoad at h2
    omega
  obtain ⟨a,ha,he⟩ := path_exit h.init h.src (h.dest 2) (p 2)
  have pos := hp 2 a ha he
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have noBlue : ¬ Blue tail head I.source (head H) (head a) (early tail C X.aggregate)
      I.d2 I.d3 := by
    rintro ⟨P,Q,R,hP,hQ,hR,hb⟩
    exact bad (h.join p hl hH hH ha hh.1 hh.2 he P Q R hP hQ hR hb)
  refine ⟨C,H,a,⟨h,ha,pos,?_,noBlue,⟨p,hl,hp,hh.1,hh.2,he⟩,hn⟩,hpH⟩
  intro heq
  apply noBlue
  rw [heq]
  exact same_exit (h.input hH (by linarith [h.high,I.d2_pos,I.d3_pos])) I.dag (h.ne hH)

end Msverify.K3.Frontier
