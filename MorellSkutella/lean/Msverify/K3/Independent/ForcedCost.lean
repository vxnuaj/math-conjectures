/- A single priced terminal arc can cost four times its fractional cost
   in every strictly feasible tuple. The weak comparison is a different test. -/
import Msverify.K3.Independent.ForcedWitness
import Msverify.EstablishedBounds.Separation

namespace Msverify.K3.Game.Back

open Network Network.Vertex EstablishedBounds

abbrev Events := List (Finset (Fin 11))

noncomputable def d (i : Fin 3) : ℝ := d443 i
noncomputable def x (L : Events) := mass L.get (fun _ => 1)
abbrev Routes (L : Events) (t : Fin 11 → Fin 3) :=
  Routing (tail L.get) (head L.get t) source sink
noncomputable def load {L : Events} {t : Fin 11 → Fin 3} (p : Routes L t) :=
  routingLoad (tail L.get) (head L.get t) d p
def Good {L : Events} {t : Fin 11 → Fin 3} (p : Routes L t) : Prop :=
  ∀ a, |load p a - x L a| < 4
abbrev firstWord := two.map (set 11)
abbrev secondWord := short.map (set 11)

theorem largest : C1.largest d = 4 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    fin_cases i <;> norm_num [d,d443]
  have h := Finset.le_sup' d (Finset.mem_univ (0:Fin 3))
  rw [show (4:ℝ) = d 0 by norm_num [d,d443]]
  exact h

theorem valid (L : Events) {t : Fin 11 → Fin 3} (h : Copies t d443) :
    C1.Acyclic (tail L.get) (head L.get t) ∧
    Function.Injective (sink (Ω := Fin 11) (n := L.length) (r := 3)) ∧
    (∀ i : Fin 3, sink (Ω := Fin 11) (n := L.length) i ≠ source) ∧
    (∀ i, 0 < d i) ∧
    C1.EquationOne (tail L.get) (head L.get t) source sink d (x L) := by
  refine ⟨(C1.ranked_iff_acyclic _ _).mp (ranked L.get t),
    fun _ _ he => Vertex.sink.inj he,fun _ => by simp,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [d,d443]
  apply equation L.get t _ _ (fun _ => by norm_num)
  intro i
  rw [d,← h i,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem some_good (L : Events) (t : Fin 11 → Fin 3) (g : Fin 3 → Fin 11)
    (ht : ∀ i, t (g i) = i) (h : Lines d443 4 L g) :
    ∃ p : Routes L t, Good p ∧ ∀ i j, (p i).flow (strand 0 j) = if j = g i then 1 else 0 := by
  obtain ⟨p,hp,he⟩ := realize ht h
  rw [show ((4:ℕ):ℝ) = 4 by norm_num] at hp
  exact ⟨p,hp,he⟩

theorem light_exists :
    ∃ p : Routes firstWord target, Good p ∧
      ∀ i j, (p i).flow (strand 0 j) = if j = slots 0x04a i then 1 else 0 :=
  some_good _ _ _ (by decide) lightLines

theorem pair_exists :
    ∀ k ∈ ([0x4a1,0x4a8] : List ℕ), ∃ p : Routes secondWord shifted, Good p ∧
      ∀ i j, (p i).flow (strand 0 j) = if j = slots k i then 1 else 0 := by
  intro k hk
  simp at hk
  rcases hk with rfl|rfl
  · exact some_good _ _ _ (by decide) pairOneLines
  · exact some_good _ _ _ (by decide) pairEightLines

theorem positions {L : Events} {t : Fin 11 → Fin 3} (p : Routes L t) (hp : Good p) :
    ∃ f, (∀ i, t (f i) = i) ∧ Run d443 4 L f ∧
      ∀ i j, (p i).flow (strand 0 j) = if j = f i then 1 else 0 :=
  read_last (d:=d443) (R:=4) L p (by rw [show ((4:ℕ):ℝ) = 4 by norm_num]; exact hp)

theorem light_only (p : Routes firstWord target) (h : Good p) :
    (p 2).flow (strand 0 10) = 1 := by
  obtain ⟨f,ht,hr,hf⟩ := positions p h
  rw [hf,fixed_light f ht hr,if_pos rfl]

theorem pair_only (p : Routes secondWord shifted) (h : Good p) :
    (p 0).flow (strand 0 4) = 1 ∧ (p 1).flow (strand 0 10) = 1 ∧
    ((p 2).flow (strand 0 1) = 1 ∨ (p 2).flow (strand 0 8) = 1) := by
  obtain ⟨f,ht,hr,hf⟩ := positions p h
  obtain ⟨a,b,c⟩ := fixed_pair f ht hr
  rcases c with c|c <;> simp [hf,a,b,c]

def price (a : Arc (Fin 11) secondWord.length) : ℝ :=
  if a = strand 0 4 then 1 else 0

theorem quoted (y) : cost price y = y (strand 0 4) := by simp [cost,price]

theorem strict_cost :
    cost price (x secondWord) = 1 ∧
    (∃ p : Routes secondWord shifted, Good p) ∧
    ∀ p : Routes secondWord shifted, Good p → cost price (load p) = 4 := by
  obtain ⟨p,hp,_⟩ := pair_exists 0x4a1 (by simp)
  refine ⟨quoted _,⟨p,hp⟩,fun q h => ?_⟩
  rw [quoted]
  obtain ⟨f,ht,hr,hf⟩ := positions q h
  obtain ⟨a,b,c⟩ := fixed_pair f ht hr
  rcases c with c|c <;> norm_num [load,routingLoad,Fin.sum_univ_three,hf,a,b,c,d,d443,
    show (4:Fin 11) ≠ 10 by decide,show (4:Fin 11) ≠ 1 by decide,
    show (4:Fin 11) ≠ 8 by decide]

theorem stationary : Lines d443 5 secondWord (slots 0x251) := by
  refine ⟨fun i _ => slots 0x251 i,fun _ => rfl,fun _ _ => Or.inl rfl,?_,?_⟩
  · have test : ∀ e ∈ short,
        |weight d443 (set 11 e) (slots 0x251) - ((set 11 e).card : ℤ)| < (5 : ℤ) := by
      decide +kernel
    intro m
    have eq : (secondWord.get m) = set 11 (short.get ⟨m.val,by simpa [secondWord] using m.isLt⟩) :=
      by simp [secondWord,List.get_eq_getElem]
    rw [eq]
    exact test _ (List.get_mem _ _)
  intro l j
  exact lt_trans (distinct_sound (f:=slots 0x251) (by decide) j) (by norm_num)

theorem weak_free : ∃ p : Routes secondWord shifted,
    (∀ a, |load p a - x secondWord a| ≤ 4) ∧ cost price (load p) = 0 := by
  obtain ⟨p,h,flow⟩ := realize (t:=shifted) (g:=slots 0x251) (by decide) stationary
  refine ⟨p,?_,?_⟩
  · intro a
    obtain ⟨v,hv⟩ : ∃ v : ℕ, x secondWord a = v := by
      rcases a with ⟨l,i⟩|m
      · exact ⟨1,by simp [x,mass]⟩
      exact ⟨(secondWord.get m).card,by simp [x,mass]⟩
    obtain ⟨u,hu⟩ : ∃ u : ℤ, load p a = u := by
      refine ⟨∑ i, (d443 i : ℤ) * (p i).flow a,?_⟩
      simp [load,d,routingLoad]
    specialize h a
    change |load p a - x secondWord a| < ((5 : ℕ) : ℝ) at h
    rw [hu,hv] at h ⊢
    have hz : |u - (v:ℤ)| < 5 := by exact_mod_cast h
    have hi : |u - (v:ℤ)| ≤ 4 := by omega
    exact_mod_cast hi
  rw [quoted]
  have hz : ∀ i : Fin 3, (4:Fin 11) ≠ slots 0x251 i := by decide
  simp [load,routingLoad,flow,hz]

end Msverify.K3.Game.Back
