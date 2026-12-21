module
public import PlanarCover.Plane
@[expose] public section
namespace Cover.Voltage
open Finset
variable {V : Type} [Fintype V] (G : V → Finset V)

/-- Twice the Dirichlet energy, summing both orientations. -/
def E (f : V → ℚ) := ∑ u, ∑ v ∈ G u, (f u - f v)^2

def Budget (M : ℚ) := ∀ a b : V, a ≠ b →
  ∃ f : V → ℚ, f a = 1 ∧ f b = 0 ∧ E G f ≤ M

lemma nn (f : V → ℚ) : 0 ≤ E G f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma maxE (f g : V → ℚ) :
    E G (fun x => max (f x) (g x)) ≤ E G f + E G g := by
  unfold E
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have aux (a b c d : ℚ) (ha : c ≤ a) (hb : b ≤ d) :
      (a-d)^2 ≤ (a-b)^2 + (c-d)^2 := by
    rcases le_total a d with h|h
    · nlinarith [sq_nonneg (a-b)]
    · nlinarith [sq_nonneg (c-d)]
  rcases le_total (f u) (g u) with h|h <;> rcases le_total (f v) (g v) with i|i <;>
    simp only [max_eq_left h,max_eq_right h,max_eq_left i,max_eq_right i]
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [add_comm]; exact aux _ _ _ _ h i
  · exact aux _ _ _ _ h i
  · exact le_add_of_nonneg_right (sq_nonneg _)

lemma flip (f : V → ℚ) : E G (fun x => 1-f x) = E G f := by
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

lemma cap (f : V → ℚ) : E G (fun x => min 1 (f x)) ≤ E G f := by
  rw [← flip]
  have eq : (fun x => 1 - min 1 (f x)) = (fun x => max 0 (1-f x)) := by
    funext x
    rcases le_total (f x) 1 with h|h
    · rw [min_eq_right h, max_eq_right (by linarith)]
    · rw [min_eq_left h,max_eq_left (by linarith),sub_self]
  rw [eq]
  refine (maxE G (fun _ => 0) _).trans_eq ?_
  rw [flip G f]
  simp [E]

lemma combine (S T : Finset V) (M : ℚ)
    (h : ∀ a ∈ S, ∃ f, f a = 1 ∧ (∀ b ∈ T, f b = 0) ∧ E G f ≤ M) :
    ∃ f, (∀ a ∈ S, f a = 1) ∧ (∀ b ∈ T, f b = 0) ∧ E G f ≤ S.card*M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp,by simp [E]⟩
  | @insert a S ha ih =>
    obtain ⟨f,hf,hf',ef⟩ := h a (mem_insert_self ..)
    obtain ⟨g,hg,hg',eg⟩ := ih fun b hb => h b (mem_insert_of_mem hb)
    refine ⟨fun x => min 1 (max (f x) (g x)), ?_,?_,?_⟩
    · intro x hx
      apply min_eq_left
      rcases mem_insert.mp hx with rfl|he
      · rw [hf]; exact le_max_left _ _
      · rw [hg x he]; exact le_max_right _ _
    · intro x hx; simp [hf' x hx,hg' x hx]
    · refine (cap G _).trans ((maxE G f g).trans ?_)
      rw [card_insert_of_notMem ha,Nat.cast_succ]
      linarith

lemma terminals {M : ℚ} (hm : 0 ≤ M) (bd : Budget G M)
    (S T : Finset V) (dis : Disjoint S T) {k : ℕ} (hs : S.card ≤ k) (ht : T.card ≤ k) :
    ∃ f, (∀ a ∈ S, f a = 1) ∧ (∀ b ∈ T, f b = 0) ∧ E G f ≤ (k:ℚ)^2*M := by
  have h (a) (ha : a ∈ S) :
      ∃ f, f a = 1 ∧ (∀ b ∈ T, f b = 0) ∧ E G f ≤ T.card*M := by
    classical
    obtain ⟨g,hg,hg',eg⟩ := combine G T {a} M (by
      intro b hb
      obtain ⟨f,hf,hf',ef⟩ := bd b a (by rintro rfl; exact disjoint_left.mp dis ha hb)
      exact ⟨f,hf,by simpa using hf',ef⟩)
    refine ⟨fun x => 1 - g x,by simp [hg' a (by simp)],?_,by rwa [flip]⟩
    intro x hx; simp [hg x hx]
  obtain ⟨f,hf,hf',ef⟩ := combine G S T _ h
  refine ⟨f,hf,hf',ef.trans ?_⟩
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul hs ht) hm

variable [DecidableEq V]

def adj (A : Finset V) (x : V) := ∃ a ∈ A, x ∈ G a
def conn (A : Finset V) := Joined G (· ∈ A)

def Thin (k : ℕ) := ∀ A B T : Finset V, conn G A → conn G B →
  Disjoint A B → (∀ x ∈ T, x ∉ A ∧ x ∉ B ∧ adj G A x ∧ adj G B x) → T.card ≤ k

omit [Fintype V] [DecidableEq V] in
lemma one (x : V) : conn G {x} := by
  intro c _ u v hu hv
  simp at hu hv
  rw [hu,hv]

omit [Fintype V] in
lemma grow (A S : Finset V) (ha : conn G A) (hs : ∀ x ∈ S, adj G A x) :
    conn G (A ∪ S) := by
  intro c he x y hx hy
  have aux (x) (h : x ∈ A ∪ S) : ∃ a ∈ A, c a = c x := by
    rcases mem_union.mp h with h|h
    · exact ⟨x,h,rfl⟩
    obtain ⟨a,ha',hadj⟩ := hs x h
    exact ⟨a,ha',he a x (mem_union_left _ ha') (mem_union_right _ h) hadj⟩
  obtain ⟨u,hu,h1⟩ := aux _ hx
  obtain ⟨v,hv,h2⟩ := aux _ hy
  rw [← h1,← h2]
  exact ha c (fun a b h k => he a b (mem_union_left _ h) (mem_union_left _ k)) u v hu hv

/-- Maximal growth without touching a new vertex of the marked set. -/
lemma expand (A B : Finset V) (ha : conn G A) (hd : Disjoint A B) :
    ∃ C, A ⊆ C ∧ conn G C ∧ Disjoint C B ∧
      (∀ x ∈ C, adj G B x → x ∈ A) ∧
      ∀ x, adj G C x → x ∉ C → x ∉ B → adj G B x := by
  classical
  let good := fun C => A ⊆ C ∧ conn G C ∧ Disjoint C B ∧
      ∀ x ∈ C, adj G B x → x ∈ A
  let U := univ.filter good
  have hA : A ∈ U := mem_filter.mpr ⟨mem_univ _,Subset.rfl,ha,hd,fun _ h _ => h⟩
  obtain ⟨C,hC,maxC⟩ := exists_max_image U Finset.card ⟨A,hA⟩
  obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp hC
  refine ⟨C,h1,h2,h3,h4,?_⟩
  intro x hx hxc hxb
  by_contra hbad
  have he : C ∪ {x} ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,h1.trans subset_union_left,grow G C {x} h2
      (by simpa using hx),?_,?_⟩
    · simp [h3,hxb]
    · intro y hy
      rcases mem_union.mp hy with h|h
      · exact h4 y h
      · rw [mem_singleton.mp h]; exact fun he => (hbad he).elim
  have hlt := maxC _ he
  simp [card_insert_of_notMem hxc] at hlt
end Cover.Voltage
