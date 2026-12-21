/- At the event that split the point from its former line, the
two companion positions have forced origins. -/
import Msverify.K3.Independent.RankArrowsPointMoves

namespace Msverify.K3.LastEvent.PointTrace

open Finset Forward RankArrows

variable {n D b : ℕ} {P S : Events n} {T : Pos n → Prop} {F : Frame n}
  {A B C K : Finset (Fin n)} {x y z i j k a o v : Fin n}

theorem outside_pair (h : Supply D b P K B) (dis : Disjoint C B) (mid : D < C.card)
    (hv : v ∉ B ∪ C) : ∃ c ∈ C, Ready D b P K c v ∨ Ready D b P K v c := by
  have vc : v ∈ Bᶜ := mem_compl.mpr fun t => hv (mem_union_left _ t)
  have sub : C ⊆ Bᶜ := fun i h => mem_compl.mpr fun t => disjoint_left.mp dis h t
  obtain ⟨c,hc,e⟩ := Cover.meet h vc sub mid
  exact ⟨_,hc,e.symm⟩

theorem pivot_fit (hd : b < D) (size : C.card ≤ D+b) (dis : Disjoint C B)
    (hk : k ∈ B) (hc : x ∈ C) (hv : v ∉ B ∪ C) :
    Pass D b C k v x ∧ Pass D b C x v k ∧ Pass D b C k x v := by
  have nk : k ∉ C := fun h => disjoint_left.mp dis h hk
  have nv : v ∉ C := fun h => hv (mem_union_right _ h)
  have t := pair_pass hd size nk (x:=x) (y:=v) (fun _ => Or.inl hc)
    (fun _ h => (nv h).elim)
  exact ⟨t.1,t.2,arrow_pass hd size nk (fun _ => Or.inr hc) (fun h => (nv h).elim)⟩

theorem pivot_choices (hd : b < D) (rules : PointRules D b T F)
    (short : Short D b (S ++ [C])) (bad : ¬ Solves D b T ((S ++ [C]) ++ P))
    (dis : Disjoint C B) (mid : D < C.card)
    (all : ∀ k ∈ B, ∀ c ∈ C, ∀ v ∉ B ∪ C, F.U (S ++ [C]) k c v)
    (h : Supply D b P K B) (hk : k ∈ K) (kb : k ∈ B) (hv : v ∉ B ∪ C) :
    (∀ c ∈ C, Hit D b T (S ++ [C]) k v c) ∨
    (∀ c ∈ C, Hit D b T (S ++ [C]) k c v) := by
  obtain ⟨d,dc,edge⟩ := outside_pair h dis mid hv
  have av : Available D b P d v k := edge.elim
    (fun t => (t _ hk).2) (fun t => (t _ hk).2.symm)
  have t := rules.label short (all k kb d dc v hv)
  have size := short C (by simp)
  rcases t with lit|lit|lit
  · refine Or.inr (fun c hc => change lit ?_ (stay _) (Or.inr ⟨hc,dc⟩) (stay _))
    exact (pivot_fit hd size dis kb hc hv).2.2
  · refine Or.inl (fun c hc => change lit ?_ (stay _) (stay _) (Or.inr ⟨hc,dc⟩))
    exact (pivot_fit hd size dis kb hc hv).1
  exact (av.contra bad lit).elim

/-- The exterior companion must take the light label at the distinguished
point member k. A crossing assignment in the other direction would
produce a directed obstruction to the carried prefix restriction. -/
theorem pivot_light (hn : n = 2*D+b) (hd : b < D) (rules : PointRules D b T F)
    (short : Short D b (S ++ [C])) (bad : ¬ Solves D b T ((S ++ [C]) ++ P))
    (dis : Disjoint C B) (mid : D < C.card) (hi : (B ∪ C).card ≤ 2*D)
    (all : ∀ k ∈ B, ∀ c ∈ C, ∀ v ∉ B ∪ C, F.U (S ++ [C]) k c v)
    (h : Supply D b P K B) (hk : k ∈ K) (kb : k ∈ B)
    (block : Block D b T (S ++ [C]) B k) :
    ∀ v ∉ B ∪ C, ∀ c ∈ C, Hit D b T (S ++ [C]) k c v := by
  have ch := fun v => pivot_choices hd rules short bad dis mid all h hk kb (v:=v)
  intro v hv
  rcases ch v hv with wrong|ok
  · exfalso
    let O := (B ∪ C)ᶜ
    have size : b ≤ O.card := by
      dsimp only [O]
      rw [card_compl,Fintype.card_fin]
      omega
    have co : Disjoint C O :=
      disjoint_left.mpr (fun _ hc ho => mem_compl.mp ho (mem_union_right _ hc))
    have eq : C ∪ O = Bᶜ := by
      rw [disjoint_left] at dis
      dsimp only [O]
      ext
      simp
      grind
    apply block
    rw [← eq]
    exact RankArrows.start hd.le mid size co ⟨v,mem_compl.mpr hv,wrong⟩
      (fun u hu => ch u (mem_compl.mp hu))
  exact ok

theorem correct_side
    (bad : ¬ Solves D b T ((S ++ [C]) ++ P)) (hk : k ∈ K)
    (light : ∀ v ∉ B ∪ C, ∀ c ∈ C, Hit D b T (S ++ [C]) k c v)
    (hv : v ∉ B ∪ C) (hc : x ∈ C) : ¬ Ready D b P K v x :=
  fun t => (t _ hk).1.contra bad (light _ hv _ hc)

theorem pivot_prefix (hd : b < D) (size : C.card ≤ D+b)
    (bad : ¬ Solves D b T ((S ++ [C]) ++ P))
    (dis : Disjoint C B) (mid : D < C.card) (sub : K ⊆ B)
    (h : Supply D b P K B) (hk : k ∈ K)
    (light : ∀ v ∉ B ∪ C, ∀ c ∈ C, Hit D b T (S ++ [C]) k c v) :
    ∀ c ∈ C, ∀ v ∉ B ∪ C, Ready D b (C::P) K c v := by
  intro c hc v hv
  obtain ⟨d,dc,e⟩ := outside_pair h dis mid hv
  have a := e.resolve_right (correct_side bad hk light hv dc)
  exact a.outside hd size (Disjoint.mono_right sub dis)
    (fun _ => Or.inl dc) (fun _ t => (hv (mem_union_right _ t)).elim)
    (Or.inr ⟨dc,hc⟩) (stay _)

theorem pivot_tracked (hd : b < D) (size : C.card ≤ D+b)
    (bad : ¬ Solves D b T ((S ++ [C]) ++ P))
    (dis : Disjoint C B) (hk : k ∈ K)
    (light : ∀ v ∉ B ∪ C, ∀ c ∈ C, Hit D b T (S ++ [C]) k c v)
    (bz : z ∈ B) (na : a ∉ B) (no : o ∉ B) (ready : Ready D b P K a o)
    (miss : ¬ Hit D b T (S ++ [C]) z a o)
    (place : (a ∈ C ∧ o ∉ C) ∨ (o ∈ C ∧ a ∉ C))
    (m : Exchange C a i) (t : Exchange C o j) :
    i ∈ B ∪ C ∧ j ∉ B ∪ C ∧ ¬ Hit D b T S z i j := by
  have ca := place.resolve_right fun r => correct_side bad hk light
    (fun h => (mem_union.mp h).elim na r.2) r.1 ready
  have vo : o ∉ B ∪ C := fun h => (mem_union.mp h).elim no ca.2
  have fit := (pivot_fit hd size dis bz ca.1 vo).2.2
  exact ⟨mem_union_right _ ((same m).mp ca.1),
    (t.resolve_right (ca.2 ∘ And.left)) ▸ vo,fun hit => miss (hit.back fit (stay _) m t)⟩

end Msverify.K3.LastEvent.PointTrace
