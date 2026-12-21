module
public import PlanarCover.Bridges
/-! Source to wired set with an auxiliary path disjoint from the interior. -/
@[expose] public section
namespace Cover.Voltage.Five
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
variable {U A B Z H C : Finset V} {a b t : V}

def Single (G : V → Finset V) (U : Finset V) :=
  ∀ a b Z, a ∉ U → b ∉ U → a ≠ b → Bridge G {a} {b} Z →
    Disjoint Z U → Trial G U {a} {b} 2

lemma left_trial (sym : Sym G) (au : a ∉ U) (ab : a ∉ B)
    (ub : Disjoint U B) (cb : conn G B) (p : Bridge G {a} B Z)
    (zu : Disjoint Z U) (r : Reach G U a B C) (e : Exit G U C t)
    (ih : ∀ S : Finset V, S.card < U.card → Single G S) :
    Trial G (U ∩ C) {a} {t} 2 := by
  obtain ⟨tu,tc,at'⟩ := e
  have lt : (U ∩ C).card < U.card :=
    card_lt_card ⟨inter_subset_left,fun le => tc (mem_inter.mp (le tu)).2⟩
  have bt := r.endpt _ tu tc at'
  have sub : B ⊆ Z ∪ B := subset_union_right
  have tt : Touch G {t} (Z ∪ B) := by
    obtain ⟨y,hy,ey⟩ := bt
    exact ⟨t,mem_singleton_self _,y,sub hy,(sym _ _).mp ey⟩
  have dis : Disjoint (Z ∪ B) U := disjoint_union_left.mpr ⟨zu,ub.symm⟩
  refine ih _ lt a t (Z ∪ B) (fun h => au (mem_inter.mp h).1)
    (fun h => tc (mem_inter.mp h).2) (by rintro rfl; contradiction) ?_ (dis.mono_right inter_subset_left)
  exact ⟨join p.con cb (p.tb.rev sym),disjoint_union_left.mpr ⟨p.da,by simpa using ab⟩,
    by simpa using disjoint_left.mp dis.symm tu,p.ta.sub Subset.rfl subset_union_left,tt⟩

lemma right_trial (sym : Sym G) (ub : Disjoint U B) (cb : conn G B)
    (p : Bridge G {a} B Z) (zu : Disjoint Z U) (r : Reach G U a B C)
    (ab : a ∉ B) (e : Exit G U C t) (hb : b ∈ B)
    (ih : ∀ S : Finset V, S.card < U.card → Single G S) :
    Trial G (U \ insert t C) {t} {b} 2 := by
  obtain ⟨tu,tc,at'⟩ := e
  let Y := U \ insert t C
  have ty : t ∉ Y := by simp [Y]
  have lt : Y.card < U.card := card_lt_card ⟨sdiff_subset,fun le => ty (le tu)⟩
  have cb' : Disjoint C B := r.away ab ub
  have tB := disjoint_left.mp ub tu
  have bU := disjoint_left.mp ub.symm hb
  have cm := join (join r.con p.con (r.lift p zu).ta) cb
    ((p.tb.rev sym).sub subset_union_right Subset.rfl)
  obtain ⟨W,cw,sw,bw,cw',aw⟩ := tail sym cm r.con ⟨a,r.start⟩
    (subset_union_left.trans subset_union_left) (mem_union_right _ hb)
    (disjoint_left.mp cb'.symm hb)
  have tw : t ∉ W := by
    intro h
    rcases mem_union.mp (sw h) with m|m
    · exact (mem_union.mp m).elim tc (disjoint_left.mp zu.symm tu)
    · exact tB m
  have wy : Disjoint W Y := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨xu,nx⟩ := mem_sdiff.mp hy
    rcases mem_union.mp (sw hx) with m|m
    · exact (mem_union.mp m).elim (fun z => nx (mem_insert_of_mem z))
        (disjoint_left.mp zu.symm xu)
    · exact disjoint_left.mp ub xu m
  obtain ⟨x,hx,ex⟩ := at'
  obtain ⟨y,hy,ey⟩ := aw
  exact ih _ lt t b W ty (fun h => bU (mem_sdiff.mp h).1)
    (by rintro rfl; contradiction)
    ⟨cw',by simpa using tw,by simpa using bw,
      ⟨t,mem_singleton_self _,x,cw hx,(sym _ _).mp ex⟩,
      ⟨b,mem_singleton_self _,y,hy,(sym _ _).mp ey⟩⟩ wy


lemma detour_step (sym : Sym G) (ex : Excludes G 3) (au : a ∉ U) (ab : a ∉ B)
    (ub : Disjoint U B) (cb : conn G B) (p : Bridge G {a} B Z)
    (zu : Disjoint Z U) (hb : H ⊆ B)
    (ih : ∀ S : Finset V, S.card < U.card → Single G S) :
    Trial G U {a} H (1+H.card) := by
  obtain ⟨C,r⟩ := reach G U a B
  by_cases hex : ∃ t, Exit G U C t
  · obtain ⟨t,e⟩ := hex
    have l := left_trial sym au ab ub cb p zu r e ih
    have rr : Trial G (U \ insert t C) {t} H (H.card*2) :=
      (Trial.many G (fun b h => (right_trial sym ub cb p zu r ab e (hb h) ih).swap)).swap
    have d := r.away ab ub
    have uniq (x) (hx : Exit G U C x) : x = t := by
      by_contra ne
      exact no_three sym ex r.con cb d (r.lift p zu) (r.exit ub hx) (r.exit ub e)
        (by simpa using disjoint_left.mp zu.symm hx.1)
        (by simpa using disjoint_left.mp zu.symm e.1)
        (by simpa using ne)
    have step (x y) (ey : y ∈ G x) (h : active U {a} H x y) (cx : x ∈ C) :
        y ∈ C ∨ y = t := by
      by_cases cy : y ∈ C
      · exact .inl cy
      obtain ⟨yu,ya,_⟩ := r.cut sym au hb ey h cx cy
      exact .inr (uniq _ ⟨yu,cy,ya⟩)
    refine (Trial.splice_bound (U := U) l rr (by simpa using r.start) (d.mono_right hb)
      (fun h => disjoint_left.mp ub e.1 (hb h)) e.2.1 ?_ ?_ ?_).weaken ?_
    · intro z hz
      rcases r.inside z hz with h|h
      · exact .inr (mem_singleton.mpr h)
      · exact .inl (mem_inter.mpr ⟨h.1,hz⟩)
    · intro z hz nz
      rcases hz with h|h|h
      · by_cases he : z = t
        · exact .inr (.inl he)
        exact .inl (mem_sdiff.mpr ⟨h,by simp [he,nz]⟩)
      · exact (nz (by rw [mem_singleton.mp h]; exact r.start)).elim
      · exact .inr (.inr h)
    · rintro x y ey h (cx|cy)
      · exact ⟨.inl cx,step _ _ ey h cx⟩
      · exact ⟨step _ _ ((sym _ _).mp ey) ((symm_active ..).mp h) cy,.inl cy⟩
    · simp only [card_singleton,Nat.cast_one]; linarith
  · exact (r.zero sym au ab ub hb (fun x h => hex ⟨x,h⟩)).weaken (by positivity)

theorem single (sym : Sym G) (ex : Excludes G 3) (U : Finset V) : Single G U := by
  suffices ∀ n : ℕ, U.card ≤ n → Single G U from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    intro hn a b Z au bu ab p zu
    have h := detour_step sym ex au (B := {b}) (by simpa using ab)
      (by simpa using bu) (one G b) p zu Subset.rfl (fun S lt => ih _ (lt.trans_le hn) _ le_rfl)
    norm_num at h
    exact h

/-- Free energy is at most (1+h)/2 in the one-orientation convention. -/
theorem detour (sym : Sym G) (ex : Excludes G 3) (au : a ∉ U) (ab : a ∉ B)
    (ub : Disjoint U B) (cb : conn G B) (p : Bridge G {a} B Z)
    (zu : Disjoint Z U) (hb : H ⊆ B) : Trial G U {a} H (1+H.card) :=
  detour_step sym ex au ab ub cb p zu hb (fun S _ => single sym ex S)

end Cover.Voltage.Five
