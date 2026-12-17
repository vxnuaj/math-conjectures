/- A large parallel class traced forward in time.
   Either the point disappears with complete label symmetry, which
   contradicts the failed label, or a later large line can be used. -/
import Msverify.K3.Independent.RankArrowsPointPivot

namespace Msverify.K3.LastEvent
open Finset Forward RankArrows

namespace PointTrace

variable {D b n : ℕ} {T : Pos n → Prop} {S P : Events n} {F : Frame n}
  {A B K E : Finset (Fin n)} {z a o k : Fin n}

def NextLine (D b : ℕ) (T : Pos n → Prop) (F : Frame n) (S P : Events n)
    (K : Finset (Fin n)) : Prop :=
  ∃ (R Q : Events n) (L C : Finset (Fin n)) (x y w : Fin n),
    R.length < S.length ∧ S ++ P = R ++ C::Q ∧ Short D b R ∧ F.line R L ∧
    L.card ≤ 2*D ∧ D < C.card ∧ C.card ≤ D+b ∧ C ⊆ L ∧ K ⊆ L ∧ Disjoint K C ∧
    x ∈ L ∧ y ∈ L ∧ w ∉ L ∧ F.U R x y w ∧ ¬Hit D b T R x y w ∧
    (∀ k ∈ K, ∀ c ∈ C, ∀ v ∉ L, Available D b (C::Q) k v c ∧ Available D b (C::Q) c v k)

theorem NextLine.prior (h : NextLine D b T F S (E::P) K) :
    NextLine D b T F (S ++ [E]) P K := by
  obtain ⟨R,Q,L,C,x,y,w,len,eq,rest⟩ := h
  refine ⟨R,Q,L,C,x,y,w,?_,?_,rest⟩
  · simp only [List.length_append,List.length_singleton]
    omega
  simpa using eq

theorem start_supply (dis : Disjoint A B) (aSize : A.card ≤ D)
    (oSize : ((A ∪ B)ᶜ).card < D)
    (both : ∀ i ∈ A, ∀ j ∉ A ∪ B, Ready D b P K i j) :
    Supply D b P K B := by
  let O := (A ∪ B)ᶜ
  have ao : Disjoint A O :=
    disjoint_left.mpr (fun _ ai oi => mem_compl.mp oi (mem_union_left _ ai))
  have eq : A ∪ O = Bᶜ := by
    rw [disjoint_left] at dis
    dsimp only [O]
    ext
    simp
    grind
  unfold Supply
  rw [← eq]
  exact Cover.start ao aSize oSize.le (fun i ai j oj =>
    ⟨Or.inl (both _ ai _ (mem_compl.mp oj)),Or.inr (both _ ai _ (mem_compl.mp oj))⟩)

theorem start_block (bad : ¬ Solves D b T (S ++ P))
    (oSize : ((A ∪ B)ᶜ).card < D) (hk : k ∈ K)
    (both : ∀ i ∈ A, ∀ j ∉ A ∪ B, Ready D b P K i j)
    (extra : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Available D b P i k j) : Block D b T S B k := by
  intro win
  have sm : (Bᶜ \ A).card < D := by
    rw [show Bᶜ \ A = (A ∪ B)ᶜ by ext; simp; tauto]
    exact oSize
  obtain ⟨x,xa,y,yb,d,hit⟩ := win.hit sm
  by_cases ya : y ∈ A
  · exact (extra _ ya _ xa d.symm).symm.contra bad hit
  have yok : y ∉ A ∪ B := fun h => (mem_union.mp h).elim ya (mem_compl.mp yb)
  exact (both _ xa _ yok _ hk).1.contra bad hit

/-- The point stage consumes a nonempty prefix of the remaining events,
returning an ordinary triple whose exterior label is still impossible. -/
theorem tracePoint {S P : Events n} {B : Finset (Fin n)} {a o : Fin n} (hn : n = 2*D+b) (hd : b < D) (rules : PointRules D b T F)
    (short : Short D b S) (bad : ¬ Solves D b T (S ++ P)) (pt : F.point S B)
    (sub : K ⊆ B) (hk : k ∈ K)
    (supply : Supply D b P K B) (block : Block D b T S B k)
    (bz : z ∈ B) (na : a ∉ B) (no : o ∉ B) (ready : Ready D b P K a o)
    (orig : F.U S z a o) (miss : ¬ Hit D b T S z a o) :
    NextLine D b T F S P K := by
  obtain ⟨big,cap⟩ := rules.bounds short pt
  have step := rules.step short pt
  have room := room_of_point hn big
  cases step with
  | stop swap =>
    obtain ⟨l,r⟩ := swap z bz k (sub hk) a na o no
    obtain ⟨u,v⟩ := ready _ hk
    rcases rules.label short orig with q|q|q
    · exact (miss q).elim
    · exact (u.contra bad (r q)).elim
    exact (v.contra bad (l q)).elim
  | @inside S E small later stay_basis =>
    have s : Short D b S := fun J hj => short J (List.mem_append_left _ hj)
    have fail : ¬ Solves D b T (S ++ E::P) := by simpa using bad
    have tiny := (card_le_card small).trans cap
    have ai : a ∉ E := fun t => na (small t)
    have oi : o ∉ E := fun t => no (small t)
    have no_light : ¬ Hit D b T S z a o := fun hit =>
      miss (hit.back (point_pass hd tiny oi ai z).1 (stay _) (stay _) (stay _))
    exact NextLine.prior (tracePoint hn hd rules s fail later sub hk
      (supply.inside hd tiny small) (block.inside hd tiny small)
      bz na no (ready.inside hd tiny ai oi) (stay_basis _ bz _ na _ no orig) no_light)
  | @outside S E B' dis later ext grow _ basis_step =>
    have s : Short D b S := fun J hj => short J (List.mem_append_left _ hj)
    have fail : ¬ Solves D b T (S ++ E::P) := by simpa using bad
    have size := short E (by simp)
    obtain ⟨one,two,i,ni,j,nj,m,t,after⟩ := basis_step _ bz _ na _ no orig
    have nz : z ∉ E := fun h => disjoint_left.mp dis h bz
    have test := arrow_pass hd size nz (x:=o) (y:=a)
      (fun q => (one q).symm) (fun r p => hd.le.trans (two p r).le)
    have no_light : ¬ Hit D b T S z i j :=
      fun hit => miss (hit.back test (stay _) m t)
    exact NextLine.prior (tracePoint hn hd rules s fail later (sub.trans ext) hk
      (supply.outside hd size dis sub ext room)
      (block.outside hd size dis ext grow (sub hk) room)
      (ext bz) ni nj (ready.outside hd size (Disjoint.mono_right sub dis) one two m t)
      after no_light)
  | @pivot S C dis mid later hi all basis_step =>
    have size := short C (by simp)
    have s : Short D b S := fun J hj => short J (List.mem_append_left _ hj)
    have light := pivot_light hn hd rules short bad dis mid hi all supply hk (sub hk) block
    obtain ⟨place,i,j,m,t,after⟩ := basis_step _ bz _ na _ no orig
    obtain ⟨inside,outside,miss'⟩ :=
      pivot_tracked hd size bad dis hk light bz na no ready miss place m t
    have avail := pivot_prefix hd size bad dis mid sub supply hk light
    exact ⟨S,P,_,C,z,i,j,by simp,by simp,s,later,hi,mid,size,subset_union_right,
      sub.trans subset_union_left,Disjoint.mono_left sub dis.symm,mem_union_left _ bz,
      inside,outside,after,miss',fun k hk c hc v hv => avail c hc v hv k hk⟩
termination_by S.length
decreasing_by all_goals subst_vars; simp

end PointTrace

open PointTrace

/-- Conditional transition from a disappearing large line, through its
large point, to another large line with strictly fewer suffix events. -/
theorem point_phase {D b n : ℕ} {T : Pos n → Prop} {S P : Events n} {F : Frame n}
    {A B K : Finset (Fin n)} {z a o : Fin n}
    (hn : n = 2*D+b) (_hb : 1 < b) (hd : b < D) (rules : PointRules D b T F)
    (short : Short D b S) (bad : ¬ Solves D b T (S ++ P))
    (pt : F.point S B) (sub : K ⊆ B) (_many : b < K.card)
    (dis : Disjoint A B) (aSize : A.card ≤ D) (oSize : ((A ∪ B)ᶜ).card < D)
    (both : ∀ k ∈ K, ∀ i ∈ A, ∀ j ∉ A ∪ B, Available D b P k j i ∧ Available D b P i j k)
    (extra : ∃ k ∈ K, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Available D b P i k j)
    (hz : z ∈ B) (ha : a ∈ A) (ho : o ∉ A ∪ B)
    (orig : F.U S z a o) (miss : ¬ Hit D b T S z a o) :
    ∃ (R Q : Events n) (L C : Finset (Fin n)) (x y w : Fin n),
      R.length < S.length ∧ S ++ P = R ++ C::Q ∧ Short D b R ∧ F.line R L ∧
      L.card ≤ 2*D ∧ D < C.card ∧ C.card ≤ D+b ∧ C ⊆ L ∧ K ⊆ L ∧ Disjoint K C ∧
      x ∈ L ∧ y ∈ L ∧ w ∉ L ∧ F.U R x y w ∧ ¬Hit D b T R x y w ∧
      (∀ k ∈ K, ∀ c ∈ C, ∀ v ∉ L,
        Available D b (C::Q) k v c ∧ Available D b (C::Q) c v k) := by
  have ready : ∀ i ∈ A, ∀ j ∉ A ∪ B, Ready D b P K i j :=
    fun i hi j hj k hk => both k hk i hi j hj
  obtain ⟨k,hk,two⟩ := extra
  exact PointTrace.tracePoint hn hd rules short bad pt sub hk (start_supply dis aSize oSize ready)
    (start_block bad oSize hk ready two) hz (disjoint_left.mp dis ha)
    (fun t => ho (mem_union_right _ t)) (ready _ ha _ ho) orig miss

end Msverify.K3.LastEvent
