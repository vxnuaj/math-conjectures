module
public import PlanarCover.Bridges
/-! Common external neighbours detect the excluded minor. -/
@[expose] public section
namespace Cover.Voltage
open Finset Sum Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B C Z : Finset V}

/-- A bridge contains a common neighbour once the first pole has expanded. -/
lemma crossing_vertex (sym : Sym G) (p : Bridge G A B Z)
    (ac : A ⊆ C) (safe : ∀ x ∈ C, adj G B x → x ∈ A)
    (stop : ∀ x, adj G C x → x ∉ C → x ∉ B → adj G B x) :
    ∃ x ∈ Z, x ∉ C ∧ x ∉ B ∧ adj G C x ∧ adj G B x := by
  obtain ⟨a,ha,x,hx,e⟩ := p.ta
  obtain ⟨b,hb,y,hy,f⟩ := p.tb
  have yc : y ∉ C := fun cy => disjoint_left.mp p.da hy (safe y cy ⟨b,hb,f⟩)
  have finish (v) (vz : v ∈ Z) (vc : v ∉ C) (av : adj G C v) :
      v ∉ C ∧ v ∉ B ∧ adj G C v ∧ adj G B v :=
    ⟨vc,disjoint_left.mp p.db vz,av,stop _ av vc (disjoint_left.mp p.db vz)⟩
  by_cases xc : x ∈ C
  · by_contra bad
    have step (u v) (hu : u ∈ C) (hv : v ∈ Z) (ev : v ∈ G u) : v ∈ C := by
      by_contra nv
      exact bad ⟨v,hv,finish v hv nv ⟨u,hu,ev⟩⟩
    have eq := p.con (fun v => decide (v ∈ C)) (fun u v hu hv ev =>
      decide_eq_decide.mpr ⟨fun h => step u v h hv ev,
        fun h => step v u h hu ((sym _ _).mp ev)⟩) x y hx hy
    simp [xc,yc] at eq
  · exact ⟨x,hx,finish _ hx xc ⟨a,ac ha,e⟩⟩

variable [Fintype V]
lemma bridge_count (sym : Sym G) {k : ℕ} (h : Thin G k)
    (ca : conn G A) (cb : conn G B) (d : Disjoint A B) {I : Type} [Fintype I]
    (Z : I → Finset V) (br : ∀ i, Bridge G A B (Z i))
    (dis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) : Fintype.card I ≤ k := by
  obtain ⟨C,ac,cc,db,safe,stop⟩ := expand G A B ca d
  choose v hv tv using fun i => crossing_vertex sym (br i) ac safe stop
  have inj : Function.Injective v := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (hv i) (e.symm ▸ hv j)
  have t := h C B (univ.image v) cc cb db (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact tv i)
  rwa [card_image_of_injective _ inj,card_univ] at t

theorem excludes_of_thin (sym : Sym G) {k : ℕ} (h : Thin G k) : Excludes G (k+1) := by
  classical
  rintro ⟨S,_,c,d,e⟩
  let U (i : Poles (k+1)) := univ.filter (S i)
  have mem (i x) : x ∈ U i ↔ S i x := by simp [U]
  have co (i) : conn G (U i) := by
    unfold conn
    simp only [mem]
    exact c i
  have di (i j) (ne : i ≠ j) : Disjoint (U i) (U j) :=
    disjoint_left.mpr fun x hx hy => ne (d i j x ((mem _ _).mp hx) ((mem _ _).mp hy))
  have ti (i : Bool) (j : Fin (k+1)) : Touch G (U (inl i)) (U (inr j)) := by
    obtain ⟨x,y,hx,hy,f⟩ := e _ _ (bip_adj _ i j)
    exact ⟨x,(mem _ _).mpr hx,y,(mem _ _).mpr hy,f⟩
  have le := bridge_count sym h (co (inl false)) (co (inl true)) (di _ _ (by simp))
    (fun i => U (inr i))
    (fun i => ⟨co _,di _ _ (by simp),di _ _ (by simp),ti _ i,ti _ i⟩)
    (fun _ _ ne => di _ _ (by simpa using ne))
  simp at le

theorem thin_iff (sym : Sym G) (k : ℕ) : Thin G k ↔ Excludes G (k+1) :=
  ⟨excludes_of_thin sym,thin_of_excludes sym⟩

end Cover.Voltage
