module
public import PlanarCover.ResistanceReduction
public import PlanarCover.Rope
import Mathlib.Tactic.FieldSimp
/-! A fully decorated branch for a singleton part of a partition.
The pole edge is virtual, and the spare mark on it is retained after
every extension. The ratio is exactly c r at every positive length. -/
@[expose] public section
namespace Cover.Voltage.Parallel
open Finset Five Strip
variable {V : Type} [DecidableEq V] {d e : Net V}
  {x y a b : V} {r : ℕ} {L : List (V × V)}

lemma keep_virtual [Fintype V] (dec : Decorated r d e x y) (ao : a ∈ d.live) (bo : b ∈ d.live)
    (s : Safe (aug d.G a b) ((x,y)::L)) : Safe (aug e.G a b) L := by
  induction dec generalizing L with
  | base => exact s.tail
  | @next d e g h x y w r i left _ l z =>
    have sub : d.live ⊆ e.live := by rw [i.vertices]; exact subset_insert ..
    have t := s.ear (extra_ear i.ear (fun q => i.fresh (q ▸ ao)) (fun q => i.fresh (q ▸ bo)))
    exact z (left.preserve.1 (sub ao)) (left.preserve.1 (sub bo)) (l (sub ao) (sub bo) t)

def first (ne : a ≠ b) : Net V :=
  { seed ne with
    level := fun v => if v = a then 0 else 1
    lip := by intros; split_ifs <;> decide }

variable [Fintype V]

structure Length (d : Net V) (a b : V) (j r : ℕ) : Prop where
  ao : a ∈ d.live
  bo : b ∈ d.live
  ab : a ≠ b
  la : d.level a = 0
  lb : d.level b = j
  safe : Safe (aug d.G a b) [(a,b)]
  walk : b ∈ ball d.G a j
  lower : ∀ f : V → ℚ, 2*c r*(f a-f b)^2 ≤ (j:ℚ)*E d.G f
  test : ∃ f : V → ℚ, f a = 0 ∧ f b = j ∧ E d.G f = 2*c r*j

lemma length_base (r : ℕ) (size : 2 + tips r ≤ Fintype.card V) :
    ∃ (d : Net V) (a b : V), d.live.card = 2 + tips r ∧ Length d a b 1 r := by
  obtain ⟨x,_⟩ := room (S := (∅ : Finset V)) (by simp;omega)
  obtain ⟨y,hy⟩ := room (S := ({x} : Finset V)) (by simp;omega)
  have ne : x ≠ y := by simpa [ne_comm] using hy
  let d := first ne
  have n : d.live.card = 2 := by simp [d,first,seed,ne]
  have t : Safe d.G [(x,y),(x,y)] := seed_safe ne
  have i : x ∈ d.live := by simp [d,first,seed]
  have j : y ∈ d.live := by simp [d,first,seed]
  have e : y ∈ d.G x := t.edges _ List.mem_cons_self
  have eq : aug d.G x y = d.G := by
    ext u v
    rw [aug_mem]
    change v ∈ link x y u ∨ _ ↔ v ∈ link x y u
    rw [link_mem ne]
    tauto
  obtain ⟨g,h,_,_,z⟩ := realize (k := 2) le_rfl r t (by rw [n];exact size)
  refine ⟨g,x,y,by rw [h.count,n],⟨h.sub i,h.sub j,ne,?_,?_,
    keep_virtual z i j (by rw [eq]; exact t),?_,?_,?_⟩⟩
  · rw [h.fix x i]; simp [d,first]
  · rw [h.fix y j]; simp [d,first,ne.symm]
  · exact (z.preserve.2 _ j _ i 1).mp (absorb d.G 0 (center _ _ _) e)
  · intro f
    have u := z.lower f
    change E (link x y) f + _ ≤ _ at u
    rw [link_energy_aux x y ne] at u
    push_cast
    linarith only [u]
  let f := fun v => if v = x then (0:ℚ) else 1
  obtain ⟨v,vf,s⟩ := z.lift f
  refine ⟨v,(vf _ i).trans (if_pos rfl),by rw [vf _ j]; simp [f,ne.symm],?_⟩
  change E g.G v = E (link x y) f + _ at s
  rw [link_energy_aux x y ne] at s
  rw [s]
  simp [f,ne.symm]
  ring

lemma length_more {j : ℕ} (p : 0 < j) (z : Length d a b j r)
    (size : d.live.card + (1 + tips r) ≤ Fintype.card V) :
    ∃ (g : Net V) (w : V), g.live.card = d.live.card + (1 + tips r) ∧ Length g a w (j+1) r := by
  obtain ⟨w,nw⟩ := room (S := d.live) (by omega)
  obtain ⟨e,i,we,le,eq⟩ := append_vertex z.bo nw
  have t : Safe (aug e.G a w) [(b,w),(a,w)] := by
    rw [eq]; exact add_last z.safe z.ab z.ao z.bo nw
  have bw : w ∈ e.G b := by rw [eq]; exact aug_mem.mpr (.inr (.inl ⟨rfl,rfl⟩))
  have t2 : Safe e.G [(b,w)] := by
    refine restrict_marks (G := aug e.G a w) ?_ (fun _ _ g => aug_mem.mpr (.inl g)) ?_
    · refine ⟨fun u m => t.edges _ (by simp at m; simp [m]),?_⟩
      intro X Y T m n u v l o
      have j := t.bound X Y T m n u v l o
      simp only [load] at j ⊢
      omega
    intro u m
    simp only [List.mem_singleton] at m
    subst u
    exact bw
  obtain ⟨g,k,_,_,h⟩ := realize (k := 2) le_rfl r t2 (by rw [i.count];omega)
  refine ⟨g,w,by rw [k.count,i.count]; omega,⟨k.sub (i.sub z.ao),k.sub we,
    fun m => nw (m ▸ z.ao),(k.fix _ (i.sub z.ao)).trans ((i.fix _ z.ao).trans z.la),
    by rw [k.fix _ we,le,z.lb],keep_virtual h (i.sub z.ao) we t,?_,?_,?_⟩⟩
  · apply (h.preserve.2 _ we _ (i.sub z.ao) _).mp
    refine absorb _ _ ?_ bw
    rw [eq]
    exact ball_map (D := aug d.G b w) id (fun _ _ u => .inr (aug_mem.mpr (.inl u))) z.walk
  · intro f
    have more : E d.G f + 2*c r*(f b-f w)^2 ≤ E g.G f := by
      have q := h.lower f
      rw [eq,append_energy z.bo nw] at q
      linarith only [q]
    rw [Nat.cast_succ]
    exact series_cost (c_pos r) (by positivity) (z.lower f) more
  obtain ⟨f,fa,fb,cost⟩ := z.test
  let u := fun x => if x = w then (j:ℚ)+1 else f x
  have old (x) (m : x ∈ d.live) : u x = f x := if_neg (by rintro rfl;exact nw m)
  have uw : u w = (j:ℚ)+1 := if_pos rfl
  obtain ⟨v,l,energy⟩ := h.lift u
  refine ⟨v,by rw [l _ (i.sub z.ao),old _ z.ao,fa],by rw [l _ we,uw,Nat.cast_succ],?_⟩
  rw [energy,eq,append_energy z.bo nw,live_cost old,cost,old _ z.bo,fb,uw,Nat.cast_succ]
  ring

lemma length_all (n r : ℕ) (size : 2 + tips r + n*(1+tips r) ≤ Fintype.card V) :
    ∃ (d : Net V) (a b : V), d.live.card = 2 + tips r + n*(1+tips r) ∧
      Length d a b (n+1) r := by
  induction n with
  | zero =>
    rw [zero_mul,add_zero] at size ⊢
    exact length_base r size
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc] at size ⊢
    obtain ⟨d,a,b,h,t⟩ := ih (by omega)
    obtain ⟨g,w,cost,v⟩ := length_more (by omega) t (by rw [h];exact size)
    exact ⟨g,a,w,by rw [cost,h],v⟩

theorem decorated_path (r D : ℕ) (p : 0 < D) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : W → Finset W) (x y : W),
      SimpleConnected G ∧ Limits G x y 2 1 ∧ distance G x y = D ∧
      (distance G x y:ℝ)/resistance G x y = (c r:ℝ) := by
  let W := Fin (2+tips r+(D-1)*(1+tips r))
  obtain ⟨d,x,y,n,h⟩ := length_all (V := W) (D-1) r (Fintype.card_fin _).ge
  rw [Nat.sub_add_cancel p] at h
  have safe : Safe d.G [] := restrict_marks h.safe.tail (fun _ _ e => aug_mem.mpr (.inl e)) (by simp)
  have sc := (full safe (n.trans (Fintype.card_fin _).symm)).1
  have dist : distance d.G x y = D := by
    rw [distance_symm sc]
    have v := distant (d := d) y x _ (distance_mem sc x y)
    rw [distance_symm sc x y,h.la,h.lb,zero_add] at v
    exact ((Slabs.within sc).mp h.walk).antisymm v
  refine ⟨W,_,_,d.G,x,y,sc,path_limits h.safe,dist,?_⟩
  rw [dist,resistance,div_inv_eq_mul]
  have m : (0:ℚ) < D := by exact_mod_cast p
  have u : (0:ℝ) < D := by exact_mod_cast p
  apply le_antisymm
  · obtain ⟨f,a,b,z⟩ := h.test
    have v := cap_le (G := d.G) (a := x) (b := y) (f := fun i => 1-f i/D)
      (by simp [a]) (by simp [b,div_self m.ne'])
    rw [flip,scale,z] at v
    push_cast at v
    apply le_of_mul_le_mul_left _ u
    linarith only [(le_div_iff₀ (pow_pos u 2)).mp v]
  have l := lower_capacity (G := d.G) h.ab (K := 2*c r/D) (by
    intro f fa fb
    rw [div_le_iff₀ m,mul_comm (E _ _)]
    simpa only [fa,fb,sub_zero,one_pow,mul_one] using h.lower f)
  push_cast at l
  linarith only [(div_le_iff₀ u).mp l]

end Cover.Voltage.Parallel
