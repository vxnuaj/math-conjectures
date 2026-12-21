module
public import PlanarCover.RealClass
/-! Closure under one-vertex sums and the obstruction trees. -/
@[expose] public section
namespace Cover.Voltage
open Finset Sum Heap

def embeddedEdge {A W : Type} (G : A → Finset A) (f : A → W) (x y : W) : Prop :=
  ∃ u v, v ∈ G u ∧ f u = x ∧ f v = y

/-- The entire vertex and edge sets are the indicated unions. The two
images are injective, with exactly one vertex in common. -/
structure OneSum {A B W : Type} (G : A → Finset A) (H : B → Finset B)
    (K : W → Finset W) (f : A → W) (g : B → W) : Prop where
  left : Function.Injective f
  right : Function.Injective g
  meet : ∃ a b, ∀ x y, f x = g y ↔ x = a ∧ y = b
  vertices : ∀ w, (∃ x, f x = w) ∨ ∃ y, g y = w
  edges : ∀ x y, y ∈ K x ↔ embeddedEdge G f x y ∨ embeddedEdge H g x y

def JoinClosed (F : Family) := ∀ {A B W : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
    (G : A → Finset A) (H : B → Finset B) (K : W → Finset W)
    (f : A → W) (g : B → W), F.mem G → F.mem H → OneSum G H K f g → F.mem K

lemma subgraph {A W : Type} (G : A → Finset A) (K : W → Finset W)
    (f : A → W) (i : Function.Injective f) (h : ∀ u v, v ∈ G u → f v ∈ K (f u)) :
    Model K (fun u v => v ∈ G u) := by
  refine ⟨fun x y => f x = y,fun x => ⟨_,rfl⟩,?_,?_,?_⟩
  · rintro x c _ _ _ rfl rfl
    rfl
  · exact fun x y z a b => i (a.trans b.symm)
  · exact fun x y e => ⟨_,_,rfl,rfl,h _ _ e⟩

lemma all_bip {F : Family} (cl : Closed F) (all : ¬ forbidden F) (k : ℕ) :
    F.mem (bip k) := by
  have h : F.mem (bip (k+1+1)) := by
    by_contra out
    apply all
    refine ⟨k+1,by omega,?_⟩
    intro W _ _ G m model
    have sc := bip_conn (k+1+1) (by omega)
    exact out (cl G _ m sc.1 sc.2.1 model)
  let f : Poles k → Poles (k+1+1) := Sum.map id fun i => i.castSucc.castSucc
  refine cl _ _ h (Links.loopless _ _) (Links.symm _ _) (subgraph _ _ f ?_ ?_)
  · exact map_injective.mpr ⟨Function.injective_id,
      (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)⟩
  · rintro (x|x) (y|y) edge <;> simp_all [bip,Links.nb,f]

namespace Bud
variable {b k : ℕ}

def old : V b k → V (b+1) k := Sum.map Fin.castSucc fun e => (e.1.castSucc,e.2)
def attach (b : ℕ) : Hub b := ⟨(b+1)/2,by omega⟩
def newHub (b : ℕ) : Bool → Hub (b+1)
  | false => Fin.last (b+1)
  | true => (attach b).castSucc
def piece (b : ℕ) : Poles k → V (b+1) k :=
  Sum.map (newHub b) fun i => (Fin.last b,i)

lemma old_inj : Function.Injective (@old b k) := by
  apply map_injective.mpr
  refine ⟨Fin.castSucc_injective _,?_⟩
  intro x y e
  have g := congrArg Prod.snd e
  exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst e)) g

lemma piece_inj : Function.Injective (@piece k b) := by
  apply map_injective.mpr
  refine ⟨?_,fun x y e => congrArg Prod.snd e⟩
  rintro (_|_) (_|_) e
  · rfl
  · exact ((attach b).castSucc_ne_last e.symm).elim
  · exact ((attach b).castSucc_ne_last e).elim
  · rfl

lemma meet (x : V b k) (y : Poles k) :
    old x = piece b y ↔ x = inl (attach b) ∧ y = inl true := by
  rcases x with x|x <;> rcases y with (_|_)|y <;>
    simp [old,piece,newHub,Fin.castSucc_ne_last]

lemma vertices (w : V (b+1) k) :
    (∃ x, old x = w) ∨ ∃ y, piece b y = w := by
  rcases w with x|⟨x,j⟩
  · by_cases h : x = Fin.last (b+1)
    · exact Or.inr ⟨inl false,congrArg inl h.symm⟩
    obtain ⟨z,rfl⟩ := Fin.eq_castSucc_of_ne_last h
    exact Or.inl ⟨inl z,rfl⟩
  · by_cases h : x = Fin.last b
    · subst x; exact Or.inr ⟨inr j,rfl⟩
    obtain ⟨z,rfl⟩ := Fin.eq_castSucc_of_ne_last h
    exact Or.inl ⟨inr (z,j),rfl⟩

lemma child_eq (e : Link b k) : child (e.1.castSucc,e.2) = (child e).castSucc :=
  Fin.succ_castSucc _
lemma par_eq (e : Link b k) : par (e.1.castSucc,e.2) = (par e).castSucc := rfl

lemma old_edges (u v : V b k) (e : v ∈ N b k u) : old v ∈ N (b+1) k (old u) := by
  rcases u with x|x <;> rcases v with y|y <;>
    simp [old,N,Links.nb] at e ⊢
  · rcases e with h|h
    · exact Or.inl ((child_eq y).trans (congrArg Fin.castSucc h))
    · exact Or.inr ((par_eq y).trans (congrArg Fin.castSucc h))
  · rcases e with h|h
    · exact Or.inl ((congrArg Fin.castSucc h).trans (child_eq x).symm)
    · exact Or.inr ((congrArg Fin.castSucc h).trans (par_eq x).symm)

lemma piece_edges (b : ℕ) (u v : Poles k) (e : v ∈ bip k u) :
    piece b v ∈ N (b+1) k (piece b u) := by
  rcases u with (_|_)|x <;> rcases v with (_|_)|y <;>
    simp [bip,Links.nb,N,piece,newHub,child,par,Fin.succ_last,attach] at e ⊢


lemma in_bud (e : Link (b+1) k) (x : Hub (b+1))
    (h : inr e ∈ N (b+1) k (inl x)) :
    embeddedEdge (N b k) old (inl x) (inr e) ∨
    embeddedEdge (bip k) (piece b) (inl x) (inr e) := by
  simp only [N,Links.nb,mem_image,mem_filter,mem_univ,true_and,inr.injEq] at h
  rcases e with ⟨i,j⟩
  obtain ⟨_,hx,rfl⟩ := h
  by_cases c : i = Fin.last b
  · subst i
    right
    rcases hx with rfl|rfl
    · exact ⟨inl false,inr j,bip_adj _ _ _,by simp [piece,newHub,child],rfl⟩
    · exact ⟨inl true,inr j,bip_adj _ _ _,rfl,rfl⟩
  · obtain ⟨u,rfl⟩ := Fin.eq_castSucc_of_ne_last c
    left
    rcases hx with rfl|rfl
    · exact ⟨inl (child (u,j)),inr (u,j),by simp [N,Links.nb],
        congrArg inl (child_eq (u,j)).symm,rfl⟩
    · exact ⟨inl (par (u,j)),inr (u,j),by simp [N,Links.nb],rfl,rfl⟩

lemma step (b k : ℕ) : OneSum (N b k) (bip k) (N (b+1) k) old (piece b) := by
  refine ⟨old_inj,piece_inj,⟨_,_,meet⟩,vertices,?_⟩
  intro x y
  constructor
  · intro h
    rcases x with u|u <;> rcases y with v|v
    · simp [N,Links.nb] at h
    · exact in_bud _ _ h
    · rcases in_bud u v ((Links.symm _ _ _ _).mp h) with
        ⟨f,g,hf,a,c⟩|⟨f,g,hf,a,c⟩
      · exact Or.inl ⟨g,f,(Links.symm _ _ _ _).mp hf,c,a⟩
      · exact Or.inr ⟨g,f,(Links.symm _ _ _ _).mp hf,c,a⟩
    · simp [N,Links.nb] at h
  · rintro (⟨u,v,e,rfl,rfl⟩|⟨u,v,e,rfl,rfl⟩)
    · exact old_edges _ _ e
    · exact piece_edges _ _ _ e

lemma one_vertex {F : Family} (cl : Closed F) (k : ℕ) (h : F.mem (bip k)) :
    F.mem (N 0 k) := by
  let f : V 0 k → Poles k := fun _ => inl false
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) _
    · exact congrArg inl (Fin.ext (by have := x.isLt; have := y.isLt; omega))
    · exact y.1.elim0
    · exact x.1.elim0
    · exact x.1.elim0
  refine cl _ _ h (Links.loopless _ _) (Links.symm _ _) (subgraph _ _ f inj ?_)
  rintro x y e
  have eq : y = x := inj rfl
  subst y
  exact (Links.loopless child par x e).elim

end Bud

theorem heap_mem {F : Family} (cl : Closed F) (join : JoinClosed F)
    (all : ¬ forbidden F) (b k : ℕ) : F.mem (N b k) := by
  have h := all_bip cl all k
  induction b with
  | zero => exact Bud.one_vertex cl k h
  | succ b ih => exact join _ _ _ _ _ ih h (Bud.step _ _)

end Cover.Voltage
