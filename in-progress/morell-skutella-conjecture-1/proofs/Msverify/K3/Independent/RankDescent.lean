import Msverify.K3.Independent.RankRelease
import Msverify.K3.Independent.RankArrowsPoint

namespace Msverify.K3.LastEvent
open Finset Game Ratio Forward
variable {n D b : ℕ} {P S : Events n} {L R X E K H : Finset (Fin n)}
  {x y z k : Fin n} {e : Fin n → Fin n → Prop}

variable {T : Pos n → Prop} {F : Frame n}

/-- An ordinary triple straddling a large line, with no way to put the
light label outside it, even allowing both orders of the heavies. -/
def Stuck (D b : ℕ) (T : Pos n → Prop) (F : Frame n) (S P : Events n)
    (L : Finset (Fin n)) : Prop :=
  Short D b S ∧ (¬ Solves D b T (S ++ P)) ∧ F.line S L ∧ Packed D b P L ∧
  ∃ x ∈ L, ∃ y ∈ L, ∃ z ∉ L, F.U S x y z ∧ ¬ Hit D b T S x y z

theorem peel {Q : Events n} (short : Short D b (Q ++ [E]))
    (bad : ¬ Solves D b T ((Q ++ [E]) ++ P)) :
    Short D b Q ∧ E.card ≤ D+b ∧ ¬ Solves D b T (Q ++ E::P) :=
  ⟨fun a h => short a (List.mem_append_left _ h),short _ (by simp),by simpa using bad⟩

theorem advance (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D) (rules : Rules D b T F)
    (old : Stuck D b T F S P L) :
    ∃ Q P' L', Q.length < S.length ∧ Stuck D b T F Q P' L' := by
  obtain ⟨short,bad,line,g,x,hx,y,hy,z,hz,t,miss⟩ := old
  obtain ⟨low,high⟩ := rules.size short line
  cases rules.trace short line with
  | stop light => exact (miss (light _ hx _ hy _ hz t)).elim
  | @inside Q E sub later step =>
    obtain ⟨sh,cap,fail⟩ := peel short bad
    obtain ⟨fit,i,hi,j,hj,mx,my,a⟩ := step _ hx _ hy _ hz t
    exact ⟨Q,E::P,L,by simp,sh,fail,later,g.inside hn hb hd high sub cap,
      i,hi,j,hj,z,hz,a,fun h => miss (h.back fit mx my (Or.inl rfl))⟩
  | @outside Q E L' dis later ext step =>
    obtain ⟨sh,_,fail⟩ := peel short bad
    obtain ⟨w,hw,mv,a⟩ := step _ hx _ hy _ hz t
    have sm : E.card ≤ D := by
      have le := card_le_univ (E ∪ L)
      rw [Fintype.card_fin,card_union_of_disjoint dis] at le
      omega
    obtain ⟨U,f,h⟩ := g
    have fit : Pass D b E x y z := by
      rw [Pass.iff,if_neg (disjoint_right.mp dis hx),if_neg (disjoint_right.mp dis hy),abs_le]
      split <;> omega
    exact ⟨Q,E::P,L',by simp,sh,fail,later,⟨U,f,h.miss hd.le ext sm dis⟩,
      x,ext hx,y,ext hy,w,hw,a,fun u => miss (u.back fit (Or.inl rfl) (Or.inl rfl) mv)⟩
  | @split Q A B eq sm later step =>
    obtain ⟨sh,_,fail⟩ := peel short bad
    obtain ⟨u,hu,i,hi,out,a,pair⟩ := step _ hx _ hy _ hz t
    obtain ⟨_,bound⟩ := rules.bounds sh later
    have sub : A ⊆ L := eq.symm ▸ subset_union_left
    have other : L \ A ⊆ B := by
      rw [eq]
      exact fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
    obtain ⟨U,f,h⟩ := g
    obtain ⟨J,sj,many,both,k,hk,two⟩ :=
      h.release hn hb hd sub sm ((card_le_card other).trans bound)
    have same : A \ B ∪ B = L := by rw [eq]; ext; simp
    have os : ((A \ B ∪ B)ᶜ).card < D := by
      rw [same,card_compl,Fintype.card_fin]
      omega
    have no : ¬ Hit D b T Q u i z := by
      intro hit
      have za := mt (@sub z) hz
      have e := (mem_sdiff.mp hi).1
      rcases pair with ⟨b0,rfl⟩|⟨b0,rfl⟩
      · exact miss (hit.symm.back (by rw [Pass.iff,if_pos b0,if_neg out,if_neg za,abs_le]; omega)
          (Or.inr ⟨b0,e⟩) (Or.inl rfl) (Or.inl rfl))
      exact miss (hit.back (by rw [Pass.iff,if_neg out,if_pos b0,if_neg za,abs_le]; omega)
        (Or.inl rfl) (Or.inr ⟨b0,e⟩) (Or.inl rfl))
    obtain ⟨R',P',L',C,x',y',w,lt,equal,sh',line',_,mid,_,cs,js,d,
        hx',hy',hw,t',miss',both'⟩ :=
      point_phase hn hb hd rules.toPointRules sh fail later (sj.trans other) many
        (show Disjoint (A \ B) B from disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)) ((card_le_card sdiff_subset).trans sm) os
        (fun r hr j hj v hv => both _ hr _ (mem_sdiff.mp hj).1 _ (by rwa [same] at hv))
        ⟨k,hk,fun j hj l hl _ => two _ (mem_sdiff.mp hj).1 _ (mem_sdiff.mp hl).1⟩ hu hi
        (by rwa [same]) a no
    exact ⟨R',C::P',L',by simp; omega,sh',by rwa [← equal],line',
      Packed.two hn hb hd mid many d.symm cs js both',x',hx',y',hy',w,hw,t',miss'⟩

theorem impossible (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D) (r : Rules D b T F)
    (h : Stuck D b T F S P L) : False := by
  suffices ∀ m : ℕ, ∀ (S P : Events n) L, S.length = m → Stuck D b T F S P L → False from
    this _ _ _ _ rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W Q U len old
    obtain ⟨V,Z,A,lt,z⟩ := advance hn hb hd r old
    exact ih V.length (lt.trans_eq len) V Z A rfl z

theorem local_of_geometry (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    (geometry : Geometry D b n) : Local D b n := by
  intro T ht S P H short big bad
  obtain ⟨F,r⟩ := geometry T ht
  rcases r.start short big with ⟨x,hx,y,hy,z,hz,t⟩|⟨L,sub,line,offers⟩
  · have solve (x y z) (i : x ∈ H) (j : y ∈ H) (k : z ∈ H) (h : Hit D b T S x y z) :
        False := by
      have a : Available D b (H::P) x y z := full P (by omega) hd.le hn big _ (by
        intro u; fin_cases u
        · exact i
        · exact j
        exact k)
      exact a.contra bad h
    rcases r.label short t with h|h|h
    · exact (solve _ _ _ hx hy hz h).elim
    · exact (solve _ _ _ hx hz hy h).elim
    exact (solve _ _ _ hy hz hx h).elim
  refine ⟨L,sub,(r.size short line).2,?_⟩
  intro z hz w hw
  obtain ⟨h,hh,t⟩ := offers _ hz _ hw
  refine ⟨h,hh,?_⟩
  by_contra miss
  exact impossible hn hb hd r (S:=S) (P:=H::P) (L:=L)
    ⟨short,bad,line,Packed.start P hn hb hd sub big,h,sub hh,z,hz,w,hw,t,miss⟩

theorem conditional (hyp : ∀ D b n, n = 2*D+b → 1 < b → b < D → Geometry D b n) :
    C1.ThreeDemands :=
  graph fun D b n hn hb hd => local_of_geometry hn hb hd (hyp D b n hn hb hd)

end Msverify.K3.LastEvent
