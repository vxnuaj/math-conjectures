module
public import PlanarCover.Levels
/-! Growing a ranked subgraph, solving there and extending by threshold averaging. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G H : V → Finset V}
variable {A B X Y P Q : Finset V} {f g : V → ℚ} {x y : V} {r l : V → ℕ} {k m : ℕ}

def induced (G : V → Finset V) (X : Finset V) (x : V) :=
  (G x).filter fun y => x ∈ X ∧ y ∈ X

lemma sub_induced (G : V → Finset V) (X : Finset V) : Subgraph (induced G X) G :=
  fun _ => filter_subset _ _

lemma clean_induced (cl : Clean G) (X : Finset V) : Clean (induced G X) := by
  exact ⟨fun x i => cl.1 x (sub_induced G X x i),fun x y => by simp [induced,cl.2 x y,and_comm]⟩

lemma conn_in (c : conn G A) (s : A ⊆ X) : conn (induced G X) A :=
  fun j e => c j fun _ _ a b d => e _ _ a b (mem_filter.mpr ⟨d,s a,s b⟩)

def Ranked (G : V → Finset V) (X A B : Finset V) (r : V → ℕ) :=
  ∀ x ∈ interior X A B, adj G A x ∨ adj G B x ∨ 5 ≤ (G x ∩ prior X r x).card

lemma Ranked.flip (t : Ranked G X A B r) : Ranked G X B A r :=
  fun x h => or_left_comm.mp (t x (by simpa only [interior,union_comm] using h))

lemma ranked_induced (o : Growth G 5 A P r) (B : Finset V) :
    Ranked (induced G (P ∪ B)) (P ∪ B) A B r := by
  intro x h
  obtain ⟨a,b,c⟩ := inside.mp h
  rcases o.added x ((mem_union.mp a).resolve_right c) b with ⟨v,hv,e⟩|d
  · exact .inl ⟨v,hv,mem_filter.mpr ⟨e,mem_union_left _ (o.inc hv),a⟩⟩
  refine .inr (.inr (d.trans (card_le_card ?_)))
  intro y i
  obtain ⟨e,z⟩ := mem_inter.mp i
  obtain ⟨u,s⟩ := mem_filter.mp z
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨e,a,mem_union_left _ u⟩,mem_filter.mpr ⟨mem_union_left _ u,s⟩⟩

lemma Ranked.side (h : Ranked G X A B r) (sym : Sym G) (d : Parts G X A B P Q) :
    preserves G P Q A r := by
  intro x hx nx
  have n : x ∉ B := fun e => disjoint_left.mp d.disj hx (d.right e)
  have a : x ∈ X := d.union ▸ mem_union_left Q hx
  by_cases j : adj G Q x
  · exact .inl j
  right
  rcases h _ (inside.mpr ⟨a,nx,n⟩) with u|⟨y,yb,e⟩|t
  · exact .inl u
  · exact False.elim (j ⟨y,d.right yb,e⟩)
  refine .inr (t.trans (card_le_card ?_))
  intro y i
  obtain ⟨e,m⟩ := mem_inter.mp i
  obtain ⟨z,s⟩ := mem_filter.mp m
  rw [← d.union] at z
  have p := (mem_union.mp z).resolve_right (fun v => j ⟨y,v,(sym _ _).mp e⟩)
  exact mem_inter.mpr ⟨e,mem_filter.mpr ⟨p,s⟩⟩

variable [Fintype V] {q : ℚ}

lemma energy_out (h : Fixed P Q g) (u : P ∪ Q = X) :
    E (cut G X) g ≤ total G (free P Q g) := by
  rw [← cut_energy]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases z : x ∈ X ∧ y ∈ X
  · rw [normal,if_pos z]
    simpa using h.nn x y
  have w : ¬(x ∈ P ∧ y ∈ Q ∨ y ∈ P ∧ x ∈ Q) := by
    rw [← u] at z
    simp only [mem_union] at z
    tauto
  simp [normal,z,free,tag,w]

lemma energy_split (eq : ∀ x ∈ X, g x = f x) :
    E G g = E (induced G X) f + E (cut G X) g := by
  unfold E induced cut
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x ∈ X ∧ y ∈ X
  · simp [h,eq x h.1,eq y h.2]
  rw [if_neg h,if_pos h,zero_add]

omit [DecidableEq V] in
lemma energy_avg (d : Levels f) (z : ℚ → V → ℚ) (G : V → Finset V) :
    E G (fun x => d.avg (fun t => z t x)) ≤ d.avg (fun t => E G (z t)) := by
  unfold E
  rw [d.exchange univ (fun x t => ∑ y ∈ G x, (z t x-z t y)^2)]
  refine sum_le_sum fun x _ => ?_
  rw [d.exchange (G x) (fun y t => (z t x-z t y)^2)]
  refine sum_le_sum fun y _ => ?_
  rw [← d.sub (fun t => z t x) (fun t => z t y)]
  exact d.convex _

lemma extend_ranked (cl : Clean G) (th : Thin G k) (h : Solved (induced G X) X A B f)
    (sp : ∀ x ∉ X, (G x ∩ (X \ B)).card ≤ 5) :
    Price G A B (E (induced G X) f + 130*k) := by
  obtain ⟨d⟩ := levels h.range
  have each (t) (ht : t ∈ d.D) : ∃ g : V → ℚ,
      (∀ v ∈ X, g v = step t (f v)) ∧ (∀ v, 0 ≤ g v ∧ g v ≤ 1) ∧
      E (cut G X) g ≤ 130*k := by
    have j := h.level (d.bound _ ht).1 (d.bound _ ht).2
    have i := sub_induced G X
    have s : Allow G (high X f t) (low X f t) 5 := by
      intro x u v
      have n : x ∉ X := by rw [← j.union,mem_union]; tauto
      refine le_trans (card_le_card ?_) (sp x n)
      exact inter_subset_inter Subset.rfl (fun _ y => mem_sdiff.mpr
        ⟨(mem_filter.mp y).1,fun e => disjoint_left.mp j.disj y (j.right e)⟩)
    obtain ⟨g,z,e⟩ := sparse_side cl th (conn_up i j.cp) (conn_up i j.cq)
      (h.nb.mono j.right) j.disj (by decide) s
    refine ⟨g,?_,z.range,(energy_out z j.union).trans (e.trans (by norm_num))⟩
    intro v hv
    by_cases b : t ≤ f v
    · exact (z.one _ (mem_filter.mpr ⟨hv,b⟩)).trans (if_pos b).symm
    exact (z.zero _ (mem_filter.mpr ⟨hv,lt_of_not_ge b⟩)).trans (if_neg b).symm
  choose! z a b e using each
  let g := fun x => d.avg fun t => z t x
  have eq (x) (hx : x ∈ X) : g x = f x :=
    (d.agree (fun t ht => a t ht x hx)).trans (d.recover x)
  refine ⟨g,⟨fun x hx => (eq _ (h.left hx)).trans (h.one x hx),
    fun x hx => (eq _ (h.right hx)).trans (h.zero x hx),?_⟩,?_⟩
  · intro v
    exact ⟨(d.const 0).symm.le.trans (d.mono fun t ht => (b t ht v).1),
      (d.mono fun t ht => (b t ht v).2).trans (d.const 1).le⟩
  rw [energy_split eq]
  exact add_le_add_right ((energy_avg d z _).trans
    ((d.mono fun t ht => e t ht).trans (d.const _).le)) _


theorem reduction (cl : Clean G) (th : Thin G k)
    (ca : conn G A) (na : A.Nonempty) (cb : conn G B) (nb : B.Nonempty)
    (d : Disjoint A B) (nq : 0 ≤ q)
    (bound : ∀ (H : V → Finset V) X r f, Subgraph H G → Clean H → Thin H k →
      Solved H X A B f → Ranked H X A B r → E H f ≤ q) :
    Price G A B (q + 130*k) := by
  let P := basin G 5 B A
  let X := P ∪ B
  have g := grows G 5 A Bᶜ
  have ap : A ⊆ P := g.inc
  have bp : Disjoint B P := basin_out d.symm
  have cp : conn G P := g.connected cl.2 (by decide) ca
  have t : Allow G P B 5 := fun _ n h => (stopped (mem_compl.mpr h) n).2.le
  by_cases touch : Touch G P B
  · let H := induced G X
    have sub := sub_induced G X
    have a : A ⊆ X := ap.trans subset_union_left
    have b : B ⊆ X := subset_union_right
    have e := clean_induced cl X
    have c : Channel H X A B :=
      ⟨⟨e.2,conn_in (join cp cb touch) Subset.rfl,
        fun _ _ h => (mem_filter.mp h).2.2⟩,a,b,d,conn_in ca a,conn_in cb b,na,nb⟩
    obtain ⟨f,h⟩ := c.solve
    have u := bound _ X _ f sub e (thin_down sub th) h (ranked_induced g B)
    have sp (x) (n : x ∉ X) : (G x ∩ (X \ B)).card ≤ 5 := by
      have xp : x ∉ P := fun j => n (mem_union_left _ j)
      refine le_trans (card_le_card (inter_subset_inter Subset.rfl ?_))
        (t x xp (fun j => n (b j)))
      intro y hy
      obtain ⟨i,j⟩ := mem_sdiff.mp hy
      exact (mem_union.mp i).resolve_right j
    obtain ⟨z,w,m⟩ := extend_ranked cl th h sp
    exact ⟨z,w,m.trans (add_le_add_left u _)⟩
  obtain ⟨f,h,u⟩ := sparse_side cl th cp cb nb bp.symm (by decide) t
  refine ⟨f,⟨fun _ i => h.one _ (ap i),h.zero,h.range⟩,?_⟩
  have eq : E G f = total G (free P B f) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y e => ?_
    have n : ¬(x ∈ P ∧ y ∈ B ∨ y ∈ P ∧ x ∈ B) := by
      rintro (⟨a,b⟩|⟨a,b⟩)
      · exact touch ⟨x,a,y,b,e⟩
      exact touch ⟨y,a,x,b,(cl.2 _ _).mp e⟩
    simp [free,tag,n]
  rw [eq]
  exact u.trans (by push_cast; linarith only [nq])

end Cover.Voltage.Slabs
end

