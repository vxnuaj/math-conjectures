module
public import PlanarCover.MarkedPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! A two-terminal path with a complete decoration on every extension. -/
@[expose] public section
namespace Cover.Voltage.Parallel
open Finset Five Strip
variable {V : Type} [DecidableEq V] {a b w : V} {d : Net V}

lemma append_vertex (bo : b ∈ d.live) (nw : w ∉ d.live) :
    ∃ e : Net V, Ext d e 1 ∧ w ∈ e.live ∧ e.level w = d.level b + 1 ∧ e.G = aug d.G b w := by
  have ne : b ≠ w := fun h => nw (h ▸ bo)
  let K := aug d.G b w
  let level (x) := if x = w then d.level b + 1 else d.level x
  have lo (x) (hx : x ∈ d.live) : level x = d.level x := if_neg (by rintro rfl;contradiction)
  have hi : level w = d.level b+1 := if_pos rfl
  have simple (x) : x ∉ K x := by
    intro e
    rcases aug_mem.mp e with z|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d.simple _ z
    · contradiction
    · contradiction
  have present (x y) (e : y ∈ K x) : x ∈ insert w d.live := by
    rcases aug_mem.mp e with z|⟨p,_⟩|⟨p,_⟩
    · exact mem_insert_of_mem (d.present _ _ z)
    · rw [p]; exact mem_insert_of_mem bo
    · rw [p]; exact mem_insert_self ..
  have lip (x y) (e : y ∈ K x) : level x ≤ level y + 1 := by
    rcases aug_mem.mp e with z|⟨p,q⟩|⟨p,q⟩
    · rw [lo _ (d.present _ _ z),lo _ (d.present _ _ ((d.sym _ _).mp z))]
      exact d.lip _ _ z
    · rw [p,q,hi,lo _ bo]; omega
    · rw [p,q,hi,lo _ bo]
  have c : conn K d.live := fun z e => d.connected z fun x y hx hy j =>
    e x y hx hy (aug_mem.mpr (.inl j))
  have t : adj K d.live w := ⟨_,bo,aug_mem.mpr (.inr (.inl ⟨rfl,rfl⟩))⟩
  have cc : conn K (insert w d.live) := by
    simpa using grow K d.live {w} c (by simpa using t)
  exact ⟨⟨insert w d.live,K,level,simple,aug_sym d.sym,present,lip,cc⟩,
    ⟨subset_insert ..,card_insert_of_notMem nw,lo⟩,mem_insert_self ..,hi,rfl⟩

variable [Fintype V]

lemma append_energy (bo : b ∈ d.live) (nw : w ∉ d.live) (f : V → ℚ) :
    E (aug d.G b w) f = E d.G f + 2*(f b-f w)^2 := by
  have ne : b ≠ w := fun h => nw (h ▸ bo)
  have wb : w ∉ d.G b := fun e => nw (d.present _ _ ((d.sym _ _).mp e))
  have bw : b ∉ d.G w := fun e => nw (d.present _ _ e)
  have e : darts (aug d.G b w) = insert (b,w) (insert (w,b) (darts d.G)) := by
    ext ⟨x,y⟩
    simp only [darts,mem_filter,mem_univ,true_and,aug_mem,mem_insert,Prod.mk.injEq]
    tauto
  rw [energy_sum,energy_sum,e,sum_insert (by simp [darts,wb,ne]),sum_insert (by simp [darts,bw])]
  ring

lemma series_cost {x y z A B m r : ℚ} (rp : 0 < r) (mp : 0 < m)
    (p : 2*r*(x-y)^2 ≤ m*A) (q : A + 2*r*(y-z)^2 ≤ B) :
    2*r*(x-z)^2 ≤ (m+1)*B := by
  apply le_of_mul_le_mul_left _ mp
  linarith only [mul_le_mul_of_nonneg_left p (show 0 ≤ m+1 by positivity),
    mul_le_mul_of_nonneg_left q (show 0 ≤ m*(m+1) by positivity),
    mul_nonneg rp.le (sq_nonneg ((x-y)-m*(y-z)))]

lemma path_net (j r : ℕ) (size : 2 + j * (1 + tips r) ≤ Fintype.card V) :
    ∃ (d : Net V) (a b : V), d.live.card = 2 + j*(1+tips r) ∧
      a ∈ d.live ∧ b ∈ d.live ∧ a ≠ b ∧ d.level a = 1 ∧ d.level b = 1+j ∧
      Safe (aug d.G a b) [(a,b)] ∧
      ∀ f : V → ℚ, 2*c r*(f a-f b)^2 ≤ ((j:ℚ)+2)*E d.G f := by
  induction j with
  | zero =>
    obtain ⟨x,_⟩ := room (S := (∅ : Finset V)) (by simp;omega)
    obtain ⟨y,hy⟩ := room (S := ({x} : Finset V)) (by simp;omega)
    have ne : x ≠ y := by simpa [ne_comm] using hy
    refine ⟨seed ne,x,y,by simp [seed,ne],by simp [seed],by simp [seed],ne,rfl,rfl,?_,?_⟩
    · have eq : aug (seed ne).G x y = (seed ne).G := by
        ext i j
        rw [aug_mem]
        change j ∈ link x y i ∨ _ ↔ j ∈ link x y i
        rw [link_mem ne]
        tauto
      rw [eq]
      exact (seed_safe ne).tail
    intro f
    have eq : darts (seed ne).G = {(x,y),(y,x)} := by
      ext ⟨i,j⟩
      simp only [darts,mem_filter,mem_univ,true_and,seed,link_mem ne,
        mem_insert,mem_singleton,Prod.mk.injEq]
    rw [energy_sum,eq,sum_insert (by simp [ne]),sum_singleton]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (c_bounds r).2.1.le (sq_nonneg (f x-f y))]
  | succ j ih =>
    rw [Nat.succ_mul] at size ⊢
    obtain ⟨d,a,b,h,ao,bo,ab,la,lb,t,cost⟩ := ih (by omega)
    obtain ⟨w,nw⟩ := room (S := d.live) (by omega)
    obtain ⟨e,i,we,le,eq⟩ := append_vertex bo nw
    have t1 : Safe (aug e.G a w) [(b,w),(a,w)] := by rw [eq]; exact add_last t ab ao bo nw
    have bw : w ∈ e.G b := by rw [eq]; exact aug_mem.mpr (.inr (.inl ⟨rfl,rfl⟩))
    have t2 : Safe e.G [(b,w)] := by
      apply restrict_marks (G := aug e.G a w)
      · refine ⟨fun z m => t1.edges _ (by simp at m; simp [m]),?_⟩
        intro X Y T m n u v l z
        have w' := t1.bound X Y T m n u v l z
        simp only [load] at w' ⊢
        omega
      · exact fun _ _ e => aug_mem.mpr (.inl e)
      intro z m
      simp only [List.mem_singleton] at m
      subst z
      exact bw
    obtain ⟨g,k,_,o,p⟩ := decorate_both r t2 t1 (i.sub ao) we (by rw [i.count];omega)
    refine ⟨g,a,w,by rw [k.count,i.count,h];omega,k.sub (i.sub ao),k.sub we,
      fun m => nw (m ▸ ao),(k.fix _ (i.sub ao)).trans ((i.fix _ ao).trans la),?_,o,?_⟩
    · rw [k.fix _ we,le,lb];omega
    intro f
    have more : E d.G f + 2*c r*(f b-f w)^2 ≤ E g.G f := by
      have z := p f
      rw [eq,append_energy bo nw] at z
      linarith only [z]
    rw [Nat.cast_succ,show (j:ℚ)+1+2 = (j:ℚ)+2+1 by ring]
    exact series_cost (c_pos r) (by positivity) (cost f) more

theorem path (q r : ℕ) : Scaled 2 1 q (c r) := by
  let W := Fin (2+(q+2)*(1+tips r))
  have n : Fintype.card W = 2+(q+2)*(1+tips r) := Fintype.card_fin _
  obtain ⟨d,a,b,l,ao,bo,ne,la,lb,t,w⟩ := path_net (V := W) (q+2) r n.ge
  have s : Safe d.G [] := restrict_marks t.tail (fun _ _ e => aug_mem.mpr (.inl e)) (by simp)
  have sc := (full s (l.trans n.symm)).1
  refine ⟨W,inferInstance,inferInstance,d.G,a,b,sc,path_limits t,?_,?_⟩
  · intro m
    have z := distant (d := d) b a _ m
    omega
  intro f ha hb
  have e := w f
  rw [ha,hb,sub_zero,one_pow,mul_one] at e
  push_cast at e
  linarith only [nn d.G f,e]

end Cover.Voltage.Parallel
