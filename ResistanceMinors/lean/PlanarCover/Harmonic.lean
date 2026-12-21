module
public import PlanarCover.HighMarks
public import PlanarCover.Stack
/-! Rational Dirichlet solutions and the connectivity of both voltage sets. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G H : V → Finset V}
variable {A B X Y S : Finset V} {f g : V → ℚ} {x y : V} {r : V → ℕ} {k : ℕ}

def lap (G : V → Finset V) (f : V → ℚ) (x : V) := ∑ y ∈ G x, (f x - f y)

def interior (X A B : Finset V) := X \ (A ∪ B)

lemma inside : x ∈ interior X A B ↔ x ∈ X ∧ x ∉ A ∧ x ∉ B := by
  simp [interior]

structure Domain (G : V → Finset V) (X : Finset V) : Prop where
  sym : Sym G
  con : conn G X
  supp : ∀ u, G u ⊆ X

namespace Domain
variable (h : Domain G X)
include h

lemma exit (ny : Y.Nonempty) (sub : Y ⊆ X) (miss : ∃ u ∈ X, u ∉ Y)
    (eq : ∀ u ∈ Y, lap G f u = 0) :
    ∃ u ∈ Y, ∃ v ∈ G u, v ∉ Y ∧ f u ≤ f v := by
  obtain ⟨x,hx,m⟩ := exists_max_image Y f ny
  obtain ⟨w,hw,nw⟩ := miss
  by_contra! bad
  let P := Y.filter (fun v => f v = f x)
  have p : x ∈ P := mem_filter.mpr ⟨hx,rfl⟩
  suffices X ⊆ P from nw (mem_filter.mp (this hw)).1
  refine closed_reach h.sym h.con p (sub hx) ?_
  intro u hu v e _
  obtain ⟨a,b⟩ := mem_filter.mp hu
  have t (z) (ez : z ∈ G u) : 0 ≤ f u - f z := by
    by_cases j : z ∈ Y
    · exact sub_nonneg.mpr (b.symm ▸ m z j)
    exact sub_nonneg.mpr (bad _ a _ ez j).le
  have d := single_le_sum t e
  change f u - f v ≤ lap G f u at d
  rw [eq u a] at d
  have l := sub_nonpos.mp d
  have j : v ∈ Y := by_contra fun n => (bad u a v e n).not_ge l
  exact mem_filter.mpr ⟨j,le_antisymm (m _ j) (b ▸ l)⟩

lemma maximum (sx : S ⊆ X) (miss : ∃ u ∈ X, u ∉ S)
    (eq : ∀ u ∈ S, lap G f u = 0) (b : ℚ) (bound : ∀ u ∈ X, u ∉ S → f u ≤ b) :
    ∀ x ∈ X, f x ≤ b := by
  intro x hx
  by_contra! n
  let Y := X.filter fun u => b < f u
  have ys : Y ⊆ S := by
    intro u hu
    obtain ⟨a,e⟩ := mem_filter.mp hu
    exact by_contra fun v => e.not_ge (bound u a v)
  obtain ⟨w,hw,nw⟩ := miss
  obtain ⟨u,hu,v,e,d,l⟩ := h.exit (f := f) (Y := Y) ⟨x,mem_filter.mpr ⟨hx,n⟩⟩
    (ys.trans sx) ⟨w,hw,fun t => nw (ys t)⟩ (fun _ a => eq _ (ys a))
  exact d (mem_filter.mpr ⟨h.supp u e,lt_of_lt_of_le (mem_filter.mp hu).2 l⟩)

lemma solve (sx : S ⊆ X) (miss : ∃ u ∈ X, u ∉ S) (base : V → ℚ) :
    ∃ f, (∀ u ∉ S, f u = base u) ∧ ∀ u ∈ S, lap G f u = 0 := by
  induction S using Finset.induction_on generalizing base with
  | empty => exact ⟨base,fun _ _ => rfl,by simp⟩
  | @insert v S nv ih =>
    have sub := subset_insert v S
    have a := sub.trans sx
    have b : ∃ u ∈ X, u ∉ S := by
      obtain ⟨u,hu,nu⟩ := miss
      exact ⟨u,hu,fun e => nu (sub e)⟩
    obtain ⟨f,hf,mf⟩ := ih a b base
    obtain ⟨g,hg,mg⟩ := ih a b (fun u => if u = v then 1 else 0)
    have gx : lap G g v ≠ 0 := by
      intro z
      have t : ∀ u ∈ insert v S, lap G g u = 0 := by
        simpa [z] using mg
      have p := h.maximum sx miss t 0 (by
        intro u _ n
        simp only [mem_insert,not_or] at n
        simp [hg u n.2,n.1]) v (sx (mem_insert_self ..))
      norm_num [hg v nv] at p
    let q := lap G f v / lap G g v
    refine ⟨fun u => f u - q*g u,?_,?_⟩
    · intro u n
      simp only [mem_insert,not_or] at n
      simp [hf _ n.2,hg _ n.2,n.1]
    · intro u m
      have t : lap G (fun z => f z - q * g z) u = lap G f u - q * lap G g u := by
        unfold lap
        rw [mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [t]
      rcases mem_insert.mp m with rfl|i
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ gx).symm
      simp [mf _ i,mg _ i]

end Domain

def flipV (f : V → ℚ) := fun v => 1 - f v

omit [DecidableEq V] in
lemma lap_flip (G : V → Finset V) (f : V → ℚ) (u : V) :
    lap G (flipV f) u = -lap G f u := by
  unfold lap flipV
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

structure Channel (G : V → Finset V) (X A B : Finset V) : Prop extends Domain G X where
  left : A ⊆ X
  right : B ⊆ X
  disj : Disjoint A B
  ca : conn G A
  cb : conn G B
  na : A.Nonempty
  nb : B.Nonempty

structure Solved (G : V → Finset V) (X A B : Finset V) (f : V → ℚ) : Prop
    extends Channel G X A B, Fixed A B f where
  harm : ∀ u ∈ interior X A B, lap G f u = 0


lemma Channel.solve (h : Channel G X A B) : ∃ f, Solved G X A B f := by
  let S := interior X A B
  have t : S ⊆ X := sdiff_subset
  obtain ⟨b,hb⟩ := h.nb
  have miss : ∃ u ∈ X, u ∉ S := ⟨b,h.right hb,by simp [S,inside,hb]⟩
  obtain ⟨f,z,e⟩ := h.toDomain.solve t miss (fun u => if u ∈ A then 1 else 0)
  refine ⟨f,h,⟨?_,?_,?_⟩,e⟩
  · intro u a
    rw [z _ (by simp [S,inside,a]),if_pos a]
  · intro u a
    rw [z _ (by simp [S,inside,a]),if_neg (disjoint_left.mp h.disj.symm a)]
  · intro u
    by_cases hu : u ∈ X
    · have l := h.toDomain.maximum t miss (f := flipV f)
        (fun v hv => by rw [lap_flip,e v hv,neg_zero]) 1 (by
          intro v _ n
          unfold flipV
          rw [z v n]
          split <;> norm_num) u hu
      have m := h.toDomain.maximum t miss e 1 (by
          intro v _ n
          rw [z v n]
          split <;> norm_num) u hu
      exact ⟨by unfold flipV at l; linarith,m⟩
    rw [z _ (fun d => hu (t d)),if_neg (fun a => hu (h.left a))]
    norm_num

namespace Solved
variable (h : Solved G X A B f)
include h

lemma dual : Solved G X B A (flipV f) := by
  refine ⟨⟨h.toDomain,h.right,h.left,h.disj.symm,h.cb,h.ca,h.nb,h.na⟩,⟨?_,?_,?_⟩,?_⟩
  · intro v a
    simp [flipV,h.zero _ a]
  · intro v a
    simp [flipV,h.one _ a]
  · intro v
    unfold flipV
    obtain ⟨a,b⟩ := h.range v
    constructor <;> linarith
  · intro v hv
    rw [lap_flip,h.harm _ (by simpa [interior,union_comm] using hv),neg_zero]

lemma upper_closed (sub : Y ⊆ X) (ay : A ⊆ Y) (by' : Disjoint B Y)
    (up : ∀ u ∈ Y, ∀ v ∈ X, f u ≤ f v → v ∈ Y) : conn G Y := by
  intro c j
  obtain ⟨a,ha⟩ := h.na
  have ac := h.ca c (fun u v bu bv e => j u v (ay bu) (ay bv) e)
  have same (x) (hx : x ∈ Y) : c x = c a := by
    by_contra n
    let Z := Y.filter (fun u => c u ≠ c a)
    have s : Z ⊆ Y := filter_subset _ _
    have m : ∃ u ∈ X, u ∉ Z := ⟨a,h.left ha,by simp [Z]⟩
    have eq (u) (z : u ∈ Z) : lap G f u = 0 :=
      h.harm _ (inside.mpr ⟨sub (s z),fun e => (mem_filter.mp z).2 (ac _ _ e ha),
        disjoint_left.mp by'.symm (s z)⟩)
    obtain ⟨u,hu,v,e,d,l⟩ := h.toDomain.exit (Y := Z)
      ⟨x,mem_filter.mpr ⟨hx,n⟩⟩ (s.trans sub) m eq
    have vy := up _ (s hu) v (h.supp u e) l
    exact d (mem_filter.mpr ⟨vy,fun t => (mem_filter.mp hu).2 ((j u v (s hu) vy e).trans t)⟩)
  exact fun u v hu hv => (same u hu).trans (same v hv).symm

end Solved

def high (X : Finset V) (f : V → ℚ) (t : ℚ) := X.filter (fun v => t ≤ f v)
def low (X : Finset V) (f : V → ℚ) (t : ℚ) := X.filter (fun v => f v < t)

structure Parts (G : V → Finset V) (X A B P Q : Finset V) : Prop where
  left : A ⊆ P
  right : B ⊆ Q
  cp : conn G P
  cq : conn G Q
  disj : Disjoint P Q
  union : P ∪ Q = X

lemma Parts.flip {P Q : Finset V} (d : Parts G X A B P Q) : Parts G X B A Q P :=
  ⟨d.right,d.left,d.cq,d.cp,d.disj.symm,(union_comm _ _).trans d.union⟩

lemma Solved.level (h : Solved G X A B f) {t : ℚ} (p : 0 < t) (l : t ≤ 1) :
    Parts G X A B (high X f t) (low X f t) := by
  have a : A ⊆ high X f t := fun _ i => mem_filter.mpr ⟨h.left i,by rwa [h.one _ i]⟩
  have b : B ⊆ low X f t := fun _ i => mem_filter.mpr ⟨h.right i,by rwa [h.zero _ i]⟩
  have d : Disjoint (high X f t) (low X f t) :=
    disjoint_left.mpr fun _ i j => (mem_filter.mp j).2.not_ge (mem_filter.mp i).2
  refine ⟨a,b,h.upper_closed (filter_subset _ _) a (d.symm.mono_left b) ?_,
    h.dual.upper_closed (filter_subset _ _) b (d.mono_left a) ?_,d,?_⟩
  · exact fun _ i _ j e => mem_filter.mpr ⟨j,(mem_filter.mp i).2.trans e⟩
  · intro u i v j e
    unfold flipV at e
    exact mem_filter.mpr ⟨j,lt_of_le_of_lt (by linarith : f v ≤ f u) (mem_filter.mp i).2⟩
  · ext v
    simp only [high,low,mem_union,mem_filter]
    grind

end Cover.Voltage.Slabs
end

