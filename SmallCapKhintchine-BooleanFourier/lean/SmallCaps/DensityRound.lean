import SmallCaps.DensityGrowth

noncomputable section
namespace SmallCaps.Density
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Large Chow
variable {i j₀ : Fin n} {p q c L ρ σ : ℝ} {g : Cube n → ℝ}

def event (s : Finset (Cube n)) (x : Cube n) : ℝ := if x∈s then 1 else 0

theorem event_E (s : Finset (Cube n)) : E (event s)=s.card/(2:ℝ)^n := by
  simp [event,E]

theorem top_points (g : Cube n → ℝ) (S : Finset (Cube n)) (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card=k ∧ ∀ x∈T, ∀ y∈S, y∉T → g y ≤ g x := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hm⟩ := S.exists_max_image g (card_pos.mp (by omega))
    have h : k ≤ (S.erase x).card := by rw [card_erase_of_mem hx];omega
    obtain ⟨T,ht,hc,hg⟩ := ih _ h
    have hn : x∉T := fun hh => (mem_erase.mp (ht hh)).1 rfl
    refine ⟨insert x T,insert_subset hx (ht.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn,hc],?_⟩
    intro z hz y hy hny
    rcases mem_insert.mp hz with rfl|hz
    · exact hm y hy
    exact hg z hz y (mem_erase.mpr ⟨fun h => hny (mem_insert.mpr (Or.inl h)),hy⟩)
      fun h => hny (mem_insert.mpr (Or.inr h))

theorem top_cut (g : Cube n → ℝ) (hk : k ≤ 2^n) :
    ∃ T : Finset (Cube n), T.card=k ∧ ∃ c, ∀ x, (x ∈ T → c ≤ g x) ∧ (x ∉ T → g x ≤ c) := by
  obtain ⟨T,_,hc,hm⟩ := top_points g univ (k:=k) (by simpa [Cube] using hk)
  refine ⟨T,hc,?_⟩
  rcases eq_empty_or_nonempty T with rfl|hn
  · obtain ⟨x,_,hx⟩ := univ.exists_max_image g univ_nonempty
    exact ⟨g x,fun y => ⟨by simp,fun _ => hx _ (mem_univ _)⟩⟩
  obtain ⟨x,hx,h⟩ := T.exists_min_image g hn
  exact ⟨g x,fun y => ⟨h y,hm x hx y (mem_univ _)⟩⟩

theorem rounded (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ 2^n)
    (he : E f=k/(2:ℝ)^n) : ∃ T : Finset (Cube n), T.card=k ∧ W f ≤ W (event T) := by
  obtain ⟨T,hT,c,h⟩ := top_cut (lin (coeff f)) hk
  have hg : E (event T)=E f := by rw [event_E,he,hT]
  have hh : E (fun x => f x*(lin (coeff f) x-c)) ≤
      E (fun x => event T x*(lin (coeff f) x-c)) := by
    apply E_le
    intro x
    unfold event
    split
    · rename_i hx
      exact mul_le_mul_of_nonneg_right (hf x).2 (sub_nonneg.mpr ((h x).1 hx))
    rename_i hx
    rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hf x).1 (sub_nonpos.mpr ((h x).2 hx))
  simp only [mul_sub,E_sub,E_right,support_identity,hg,sub_le_sub_iff_right] at hh
  have hv : 2*∑ i, coeff f i*coeff (event T) i ≤ W f+W (event T) := by
    rw [W,W,normSq,normSq,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (coeff f i-coeff (event T) i)]
  have h' : W f ≤ ∑ i, coeff f i*coeff (event T) i := by simpa only [W,normSq,sq] using hh
  exact ⟨T,hT,by linarith only [h',hv]⟩

theorem pad_round (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ 2^m)
    (he : E f=k/(2:ℝ)^m) :
    ∃ T : Finset (Cube (n+m)), E (event T)=E f ∧ W f ≤ W (event T) := by
  let g := fill f (fun _ : Cube m => 0)
  have h (x : Cube n) (y : Cube m) : g (Fin.append x y)=f x := by simp [g,fill_split]
  have hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1 := by
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv n m).surjective z
    change g (Fin.append x y) ∈ _
    rw [h];exact hf x
  have hW : W g=W f := by
    rw [show g=fill f (fun _ : Cube m => 0) from rfl,fill_mass f (E_const m 0)]
    simp [W,normSq,coeff,E_const]
  have hE : E g=E f := by rw [split_cube];simp only [h,E_const]
  have hK : 2^n*k ≤ 2^(n+m) := by rw [pow_add];exact Nat.mul_le_mul_left _ hk
  have he' : E g=((2^n*k:ℕ):ℝ)/2^(n+m) := by rw [hE,he,pow_add];push_cast;field_simp
  obtain ⟨T,hT,hv⟩ := rounded hg hK he'
  exact ⟨T,by rw [event_E,hT,← he',hE],hW ▸ hv⟩

end SmallCaps.Density

