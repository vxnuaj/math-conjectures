module
public import PlanarCover.Dirichlet
public import PlanarCover.Criterion
/-! The sharp constant when the excluded minor is a four-cycle. -/
@[expose] public section
namespace Cover.Voltage
open Finset Five
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
variable {U A B C Z W : Finset V} {a b : V}

lemma no_two (sym : Sym G) (h : Thin G 1) (ca : conn G A) (cb : conn G B)
    (d : Disjoint A B) (p : Bridge G A B Z) (q : Bridge G A B W)
    (dw : Disjoint Z W) : False := by
  have t := bridge_count sym h ca cb d (fun i : Bool => if i then Z else W)
    (by intro i; cases i; exact q; exact p)
    (by intro i j ne; cases i <;> cases j <;> first | exact (ne rfl).elim | exact dw | exact dw.symm)
  simp at t

lemma one_blocked (sym : Sym G) (h : Thin G 1) (au : a ∉ U) (bu : b ∉ U)
    (ab : a ≠ b) (p : Bridge G {a} {b} Z) (zu : Disjoint Z U) : Trial G U {a} {b} 0 := by
  obtain ⟨C,r⟩ := reach G U a {b}
  have ub : Disjoint U {b} := by simpa
  have ab' : a ∉ ({b} : Finset V) := by simpa
  refine r.zero sym au ab' ub Subset.rfl fun x e => ?_
  exact no_two sym h r.con (one G b) (r.away ab' ub) (r.lift p zu)
    (r.exit ub e) (by simpa using disjoint_left.mp zu.symm e.1)

lemma one_free (sym : Sym G) (h : Thin G 1) (au : a ∉ U) (bu : b ∉ U)
    (ab : a ≠ b) (link : b ∈ G a) : Trial G U {a} {b} 1 := by
  obtain ⟨C,r⟩ := reach G U a {b}
  have ub : Disjoint U {b} := by simpa
  have ab' : a ∉ ({b} : Finset V) := by simpa
  by_cases hex : ∃ t, Exit G U C t
  · obtain ⟨t,e⟩ := hex
    have d := r.away ab' ub
    have at' : a ≠ t := by rintro rfl; exact au e.1
    have tb : t ≠ b := by rintro rfl; exact bu e.1
    have et : t ∈ G b := by simpa [adj] using r.endpt _ e.1 e.2.1 e.2.2
    have l : Trial G (U ∩ C) {a} {t} 0 := by
      refine one_blocked sym h (fun j => au (mem_inter.mp j).1)
        (fun j => e.2.1 (mem_inter.mp j).2) at'
        (Bridge.point (x := b) (by simpa using ab.symm)
          (by simpa using tb.symm) ⟨a,mem_singleton_self _,link⟩
          ⟨t,mem_singleton_self _,(sym _ _).mp et⟩) (ub.symm.mono_right inter_subset_left)
    have rr : Trial G (U \ insert t C) {t} {b} 0 := by
      obtain ⟨x,hx,ex⟩ := e.2.2
      refine one_blocked sym h (by simp) (fun j => bu (mem_sdiff.mp j).1) tb
        ⟨r.con,by simpa using e.2.1,d,
          ⟨t,mem_singleton_self _,x,hx,(sym _ _).mp ex⟩,
          ⟨b,mem_singleton_self _,a,r.start,(sym _ _).mp link⟩⟩ ?_
      exact disjoint_left.mpr fun x hx nx => (mem_sdiff.mp nx).2 (mem_insert_of_mem hx)
    have uniq (x) (hx : Exit G U C x) : x = t := by
      by_contra ne
      exact no_two sym h r.con (one G b) d (r.exit ub hx) (r.exit ub e)
        (by simpa using ne)
    have step (x y) (ey : y ∈ G x) (hy : active U {a} {b} x y) (cx : x ∈ C) :
        y ∈ C ∨ y = t := by
      by_cases cy : y ∈ C
      · exact .inl cy
      obtain ⟨yu,ya,_⟩ := r.cut sym au Subset.rfl ey hy cx cy
      exact .inr (uniq _ ⟨yu,cy,ya⟩)
    refine (Trial.splice_bound (U := U) l rr (by simpa using r.start) d
      (by simpa using tb) e.2.1 ?_ ?_ ?_).weaken ?_
    · intro z hz
      rcases r.inside z hz with g|g
      · exact .inr (mem_singleton.mpr g)
      · exact .inl (mem_inter.mpr ⟨g.1,hz⟩)
    · intro z hz nz
      rcases hz with g|g|g
      · by_cases he : z = t
        · exact .inr (.inl he)
        exact .inl (mem_sdiff.mpr ⟨g,by simp [he,nz]⟩)
      · exact (nz (by rw [mem_singleton.mp g]; exact r.start)).elim
      · exact .inr (.inr g)
    · rintro x y ey j (cx|cy)
      · exact ⟨.inl cx,step _ _ ey j cx⟩
      · exact ⟨step _ _ ((sym _ _).mp ey) ((symm_active ..).mp j) cy,.inl cy⟩
    · norm_num
  · exact (r.zero sym au ab' ub Subset.rfl (fun x g => hex ⟨x,g⟩)).weaken (by norm_num)


lemma three_layers (sc : SimpleConnected G) (h : Thin G 1) : PerLayer G 1 (2*(3/2)) := by
  intro A B F H ca cb nb d fr hr fk hk
  norm_num
  by_cases e : Touch G A B
  · obtain ⟨a,ha,b,hb,eb⟩ := e
    have nf := disjoint_left.mp d ha
    have ng := disjoint_left.mp d.symm hb
    have af := fr _ ha _ eb ng (notMem_empty _)
    have bh := hr _ hb _ ((sc.2.1 _ _).mp eb) nf (notMem_empty _)
    have i : Rim G A ∅ {a} := fun x hx y ey ny hy =>
      mem_singleton.mpr (card_le_one.mp fk x (fr x hx y ey ny hy) a af)
    have j : Rim G B ∅ {b} := fun x hx y ey ny hy =>
      mem_singleton.mpr (card_le_one.mp hk x (hr x hx y ey ny hy) b bh)
    have p : Trial G (A ∪ B)ᶜ {a} {b} 1 :=
      one_free sc.2.1 h (by simp [ha]) (by simp [hb]) (by rintro rfl; contradiction) eb
    have t := direct (A := A) (B := B) sc.2.1 {a} {b} ∅ ∅ (fun x hx y hy eg =>
      .inl ⟨i x hx y eg (disjoint_left.mp d.symm hy) (notMem_empty _),
        j y hy x ((sc.2.1 _ _).mp eg) (disjoint_left.mp d hx) (notMem_empty _)⟩)
    norm_num at t
    exact BudgetOn.ofTrial G sc.2.1 d i j p (by linarith)
  · obtain ⟨f,fa,fb,w⟩ := wired G sc h A B F H ca cb nb d
      (fun x hx y ey ny _ => fr x hx y ey ny (notMem_empty _))
      (fun x hx y ey ny _ => hr x hx y ey ny (notMem_empty _)) fk hk
    have t := direct (A := A) (B := B) sc.2.1 ∅ ∅ ∅ ∅ (fun x hx y hy eg =>
      (e ⟨x,hx,y,hy,eg⟩).elim)
    have eq : total G (free A B f) = E G f - total G (tag A B) := by
      simp only [total,E,free,sum_sub_distrib]
    norm_num at w t
    exact ⟨f,fa,fb,by linarith only [w,t,eq]⟩

def tri (u : Fin 3) := univ.erase u

lemma tri_sc : SimpleConnected tri := by
  refine ⟨by simp [tri], by simp [tri,ne_comm],?_⟩
  intro c k x y hx hy
  by_cases e : x = y
  · rw [e]
  · exact k _ _ hx hy (by simpa [tri] using Ne.symm e)

lemma tri_ex : Excludes tri 2 := by
  refine excludes_of_thin tri_sc.2.1 (k := 1) ?_
  intro A B T _ _ d l
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xa,xb,⟨a,ha,_⟩,⟨b,hb,_⟩⟩ := l x hx
  obtain ⟨ya,yb,_⟩ := l y hy
  have ne : a ≠ b := by rintro rfl; exact disjoint_left.mp d ha hb
  have nx : x ≠ a := by rintro rfl; contradiction
  have mx : x ≠ b := by rintro rfl; contradiction
  have ny : y ≠ a := by rintro rfl; contradiction
  have my : y ≠ b := by rintro rfl; contradiction
  omega

lemma tri_lower (f : Fin 3 → ℚ) (h : f 0 = 1) (p : f 1 = 0) : 3 ≤ E tri f := by
  have e : univ = ({0,1,2} : Finset (Fin 3)) := by decide
  have e₀ : tri 0 = {1,2} := by decide
  have e₁ : tri 1 = {0,2} := by decide
  have e₂ : tri 2 = {0,1} := by decide
  have t {a b : Fin 3} (g : Fin 3 → ℚ) (ne : a ≠ b) : ∑ i ∈ ({a,b} : Finset (Fin 3)), g i = g a + g b := by
    rw [sum_insert (by simpa using ne),sum_singleton]
  unfold E
  rw [e,sum_insert (by decide),t _ (by decide),e₀,e₁,e₂,t _ (by decide),t _ (by decide),t _ (by decide),h,p]
  nlinarith [sq_nonneg (2*f 2-1)]

theorem sharp_three_halves (C : ℚ) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
      SimpleConnected G → Excludes G 2 → Ratio G C) ↔ 3/2 ≤ C := by
  constructor
  · intro h
    obtain ⟨f,ha,hb,w⟩ := h tri tri_sc tri_ex 0 1 1 (by decide)
      (fun q => absurd (zero_ball q) (by decide))
    norm_num at w
    linarith [tri_lower f ha hb]
  · intro le V _ _ G sc ex a b n hn far
    have h : Thin G 1 := thin_of_excludes sc.2.1 ex
    obtain ⟨f,ha,hb,e⟩ := by_layers G sc h le_rfl (three_layers sc h) a b n hn far
    exact ⟨f,ha,hb,by linarith only [e,le]⟩

theorem three_halves_real (C : ℝ) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
      SimpleConnected G → Excludes G 2 →
      ∀ a b, a ≠ b → (distance G a b : ℝ) ≤ C * resistance G a b) ↔ 3/2 ≤ C := by
  simpa only [Compared,Rat.cast_div,Rat.cast_ofNat] using real_sharp sharp_three_halves C

end Cover.Voltage

