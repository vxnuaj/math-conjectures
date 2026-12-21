import Ferrers
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [DecidableEq I]
abbrev Vec (I : Type) := I → Bool
abbrev BC (I : Type) := Vec I → Prop
def joinBits (s : Finset I) (x y : Vec I) : Vec I := fun i => if i ∈ s then x i else y i
def shattered (s : Finset I) (P : BC I) := ∀ x, ∃ y, P (joinBits s x y)
def strong (s : Finset I) (P : BC I) := ∃ y, ∀ x, P (joinBits s x y)
def globalTest (P : BC I) := ∀ s, shattered s P → strong s P

variable {P : BC I}
theorem global_step (h : globalTest P) (q : Bool) (i : I) (a b : Bool) :
    globalTest (step (V := fun _ => Bool) q i a b P) := by
  intro t ht
  let s := t.erase i
  have eq (x y : Vec I) (u : Bool) :
      update (joinBits t x y) i u = joinBits s x (update y i u) := by
    funext j; by_cases e : j = i <;> simp [joinBits,s,e]
  have nw (x y : Vec I) :
      joinBits (insert i s) x y = joinBits s x (update y i (x i)) := by
    funext j; by_cases e : j = i <;> simp [joinBits,s,e]
  have alt (x y : Vec I) (u : Bool) :
      joinBits (insert i s) (update x i u) y = joinBits s x (update y i u) := by
    funext j; by_cases e : j = i <;> simp [joinBits,s,e]
  simp only [shattered,strong,step,eq] at ht ⊢
  have hs : shattered s P := by
    intro x
    obtain ⟨y,g⟩ := ht x
    split at g
    · exact ⟨_,g.1⟩
    exact g.elim (fun k => ⟨_,k⟩) (fun k => ⟨_,k⟩)
  obtain ⟨y,hy⟩ := h _ hs
  have back (x : Vec I) : P (joinBits s x (update y i (y i))) := by simpa using hy x
  by_cases direct : ∀ x, if q then P (joinBits s x (update y i a)) ∧ P (joinBits s x (update y i b))
      else P (joinBits s x (update y i a)) ∨ P (joinBits s x (update y i b))
  · exact ⟨y,direct⟩
  have all : shattered (insert i s) P := by
    intro x
    simp only [nw]
    by_cases e : x i = y i
    · rw [e]; exact ⟨y,back x⟩
    obtain ⟨z,g⟩ := ht x
    refine ⟨z,?_⟩
    by_contra no
    apply direct
    intro l
    have m := back l
    have side (u : Bool) (a : P (joinBits s x (update z i u))) :
        P (joinBits s l (update y i u)) := by
      have ne : x i ≠ u := fun eq => no (by rw [eq];exact a)
      have e' : y i = u := by
        revert e ne; cases x i <;> cases y i <;> cases u <;> decide
      rw [← e']; exact m
    split at g <;> rename_i eq <;> simp only [eq,↓reduceIte]
    · exact ⟨side _ g.1,side _ g.2⟩
    exact g.imp (side _) (side _)
  obtain ⟨z,hz⟩ := h _ all
  refine ⟨z,fun x => ?_⟩
  have v (u : Bool) : P (joinBits s x (update z i u)) := by rw [← alt];exact hz _
  split <;> [exact ⟨v _,v _⟩; exact .inl (v _)]


theorem fixBits (h : globalTest P) (s : Finset I) (x : Vec I) :
    globalTest (fun y => P (joinBits s x y)) := by
  induction s using Finset.induction_on with
  | empty => simpa [joinBits]
  | @insert i s hi ih =>
    have g := global_step ih false i (x i) (x i)
    have e (y) : joinBits s x (update y i (x i)) = joinBits (insert i s) x y := by
      funext j; by_cases l : j = i <;> simp [joinBits,l]
    unfold step at g
    simpa only [Bool.false_eq_true,↓reduceIte,or_self,e] using g

theorem bits_two (a b z : Bool) (h : a ≠ b) : z = a ∨ z = b := by
  cases a <;> cases b <;> cases z <;> simp_all

variable [Fintype I]
theorem global_squares (h : globalTest P) (s : Finset I) :
    Squares (V := fun _ => Bool) s P := by
  intro i j _ _ ne a b c d x
  simp only [step,Bool.false_eq_true,↓reduceIte,update_comm ne]
  intro m
  by_cases ab : a = b
  · subst b;tauto
  by_cases cd : c = d
  · subst d;tauto
  let u := (univ.erase i).erase j
  have e (z y : Vec I) :
      joinBits u x (joinBits {i} z y) = update (update x j (y j)) i (z i) := by
    funext k
    by_cases ki : k = i
    · subst k;simp [joinBits,u]
    by_cases kj : k = j
    · subst k;simp [joinBits,u,Ne.symm ne]
    simp [joinBits,u,ki,kj]
  have sh : shattered {i} (fun y => P (joinBits u x y)) := by
    intro z
    simp only [e]
    have cc (v : Bool) (p : P (update (update x j v) i (z i))) :
        ∃ y : Vec I, P (update (update x j (y j)) i (z i)) := ⟨fun _ => v,p⟩
    rcases bits_two a b (z i) ab with l | l
    · exact m.1.elim (fun p => cc c (by rw [l];exact p)) (fun p => cc d (by rw [l];exact p))
    exact m.2.elim (fun p => cc c (by rw [l];exact p)) (fun p => cc d (by rw [l];exact p))
  obtain ⟨y,hy⟩ := fixBits h u x _ sh
  have p (v : Bool) : P (update (update x j (y j)) i v) := by
    simpa only [e] using hy (fun _ => v)
  rcases bits_two c d (y j) cd with l|l
  · left;rw [← l];exact ⟨p _,p _⟩
  right;rw [← l];exact ⟨p _,p _⟩

theorem global_to_ample (h : globalTest P) (s : Finset I) :
    Ample (V := fun _ => Bool) s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    rw [ample_iff]
    exact ⟨global_squares h s,fun q i a b hi =>
      ih _ (erase_ssubset hi) (global_step h q i a b)⟩


def quantify (q : Bool) (s : Finset I) (P : BC I) (x : Vec I) :=
  if q then ∀ y, P (joinBits s y x) else ∃ y, P (joinBits s y x)

omit [Fintype I] in
theorem quant_block (q : Bool) (s : Finset I) :
    Block (fun _ : I => Bool) q s (quantify q s) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : quantify (I := I) q ∅ = id := by
      funext P x
      have j (y : Vec I) : joinBits ∅ y x = x := by funext i;simp [joinBits]
      cases q <;> simp [quantify,j]
    rw [e]
    exact .nil
  | @insert i s hi ih =>
    have e : quantify q (insert i s) =
        fun P => quantify q s (step (V := fun _ => Bool) q i false true P) := by
      funext P x
      have m (y : Vec I) (u : Bool) :
          joinBits (insert i s) (update y i u) x = update (joinBits s y x) i u := by
        funext k
        by_cases eq : k = i <;> simp [joinBits,eq]
      have f (y : Vec I) : joinBits (insert i s) y x = update (joinBits s y x) i (y i) := by
        simpa using m y (y i)
      apply propext
      cases q <;> simp only [quantify,Bool.false_eq_true,↓reduceIte,step]
      · constructor
        · rintro ⟨y,g⟩
          refine ⟨y,?_⟩
          rw [f] at g
          cases eq : y i <;> rw [eq] at g <;> tauto
        rintro ⟨y,a|b⟩
        · exact ⟨update y i false,by rw [m];exact a⟩
        exact ⟨update y i true,by rw [m];exact b⟩
      constructor
      · intro h y;rw [← m,← m];exact ⟨h _,h _⟩
      intro h y
      rw [f];cases y i
      · exact (h y).1
      exact (h y).2
    rw [e]
    exact ih.snoc i false true hi

theorem cube_iff : Ample (V := fun _ => Bool) univ P ↔ globalTest P := by
  refine ⟨?_,fun h => global_to_ample h _⟩
  intro h s sh
  have b := h (quant_block true s) (quant_block false (univ \ s))
    (subset_univ _) (subset_univ _) (disjoint_left.mpr (fun _ h v => (mem_sdiff.mp v).2 h)) (fun _ => false)
  have left (x y z : Vec I) : joinBits (univ \ s) y (joinBits s x z) = joinBits s x y := by
    funext i;by_cases e : i ∈ s <;> simp [joinBits,e]
  have right (x y z : Vec I) : joinBits s x (joinBits (univ \ s) y z) = joinBits s x y := by
    funext i;by_cases e : i ∈ s <;> simp [joinBits,e]
  simp only [quantify,Bool.false_eq_true,↓reduceIte,left,right] at b
  exact b sh

theorem cube_global (q : I → ℝ) (hq : ∀ i, 0 < q i ∧ q i < 1) (C : Finset (I → Bool)) :
    (cubeMat q C).det = edgeProd q C ↔ globalTest (fun z => z ∈ C) :=
  (cube_bound q hq C).2.1.trans cube_iff

end Ferrers.Stab
