import SmallCaps.BoundaryAtoms

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

theorem reduce_all (β : Fin n → ℕ) (S : Finset (Fin n)) (h : ℝ) (hb : 0 ≤ B) :
    ((∑ i ∈ S, charge (β i))=0 ∧ (∑ i ∈ S, response (β i))=0) ∨
    reduces h B (∑ i ∈ S, charge (β i)) (∑ i ∈ S, response (β i)) := by
  induction S using Finset.induction_on generalizing B with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    rcases lt_or_ge (β i) 2 with hh|hh
    · have hc : charge (β i)=0 ∧ response (β i)=0 := by
        interval_cases β i <;> norm_num [charge,response,leverage]
      rw [hc.1,hc.2,zero_add,zero_add]
      exact ih hb
    right
    rcases ih (add_nonneg hb (response_pos hh).le) with he|he
    · rw [he.1,he.2]
      simpa using reduces.use (j:=1) le_rfl (n:=β i) ⟨hh,Or.inl le_rfl⟩ h B
    obtain ⟨j,k,hk,_,hq⟩ := he
    apply (atom_add hk hh h hb).mono
    unfold quoteOdd at *
    rw [add_comm ((j:ℝ)*response k),← add_assoc,← add_assoc B (response (β i))]
    linarith only [hq]

theorem Pattern.atom (hp : Pattern β w) (h : ℝ) :
    ∃ j k : ℕ, Atom j k ∧ 1 ≤ j ∧
      quoteOdd h 0 (j*charge k) (j*response k) ≤ tariff true β w h := by
  have hh := (reduce_all β univ h le_rfl).resolve_left (fun he => hp.pos.ne' he.1)
  obtain ⟨j,k,hk,hj,hc⟩ := hh
  refine ⟨j,k,hk,hj,hc.trans ?_⟩
  have hl : linearTerm β w^2 ≤ ∑ i, response (β i) := by
    apply (sum_mul_sq_le_sq_mul_sq univ (fun i => leverage (β i)) w).trans
    have hu := hp.unit
    unfold normSq at hu
    rw [hu,mul_one]
    exact le_rfl
  simp only [quoteOdd,zero_add,tariff,if_true]
  have ht := hp.nonzero
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hl (by norm_num)))

theorem copies_bound (hj : 1 ≤ j) (hk : 2 ≤ k) (h : ℝ) :
    boundary true h ≤ quoteOdd h 0 (j*charge k) (j*response k) := by
  let β : Fin j → ℕ := fun _ => k
  let w : Vec j := fun _ => 1/√j
  have ht : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hn : 0 < (j:ℝ) := zero_lt_one.trans_le ht
  have he : H β=j*charge k := by simp [β,H,excess]
  have hu : normSq w=1 := by
    simp [normSq,w,sq_sqrt,hn.ne']
  have hl : linearTerm β w^2=j*response k := by
    simp [linearTerm,w,β,response,leverage,mul_pow,sq_sqrt]
    field_simp
  obtain ⟨hc,hm⟩ := lever_bounds hk
  have hr : 1 ≤ response k := one_le_pow₀ (le_trans (by norm_num) hm)
  have hp : Pattern β w := by
    refine ⟨by rw [he]; exact mul_pos hn (by linarith only [hc]),hu,?_⟩
    apply (sq_le_sq₀ zero_le_one (abs_nonneg _)).mp
    rw [one_pow,sq_abs,hl]
    exact one_le_mul_of_one_le_of_one_le ht hr
  simpa only [tariff,if_true,he,hl,quoteOdd,zero_add] using hp.upper true h

/-- The variational definition reduces to single entries and the
three additional multisets [2,2], [2,2,2] and [3,3]. -/
theorem odd_prices (h z : ℝ) :
    z ≤ boundary true h ↔ ∀ j k : ℕ, Atom j k → 1 ≤ j →
      z ≤ quoteOdd h 0 (j*charge k) (j*response k) := by
  refine ⟨fun hz _ _ hk hj => hz.trans (copies_bound hj hk.1 h),?_⟩
  intro ha
  apply le_csInf (tariffs_nonempty _ _)
  rintro _ ⟨_,_,_,hp,rfl⟩
  obtain ⟨j,k,hk,hj,hc⟩ := hp.atom h
  exact (ha j k hk hj).trans hc

end SmallCaps.Grid

