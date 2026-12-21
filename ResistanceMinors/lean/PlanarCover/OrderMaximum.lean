module
public import PlanarCover.OrderLimit
/-! Finite labelled representatives and attainment at fixed order. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Five
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private def rename (e : V ≃ W) (G : V → Finset V) (w : W) :=
  (G (e.symm w)).map e.toEmbedding

private lemma rename_ball (e : V ≃ W) (G : V → Finset V) (b : V) (i : ℕ) (a : V) :
    e a ∈ ball (rename e G) (e b) i ↔ a ∈ ball G b i := by
  induction i generalizing a with
  | zero => simp [ball]
  | succ i ih =>
    simp only [ball.eq_2,mem_union,mem_filter,mem_univ,true_and,ih,adj]
    rw [← e.exists_congr_right]
    simp [ih,rename]

private lemma rename_dist (e : V ≃ W) (G : V → Finset V) (a b : V) :
    distance (rename e G) (e a) (e b) = distance G a b := by
  unfold distance
  split <;> rename_i l <;> split <;> rename_i r
  · exact Nat.le_antisymm (Nat.find_min' l ((rename_ball e G b _ a).mpr (Nat.find_spec r)))
      (Nat.find_min' r ((rename_ball e G b _ a).mp (Nat.find_spec l)))
  · exact False.elim (r ⟨_,(rename_ball e G b _ a).mp (Nat.find_spec l)⟩)
  · exact False.elim (l ⟨_,(rename_ball e G b _ a).mpr (Nat.find_spec r)⟩)
  · rfl

omit [DecidableEq V] [DecidableEq W] in
private lemma rename_cap (e : V ≃ W) (G : V → Finset V) (a b : V) :
    capacity (rename e G) (e a) (e b) = capacity G a b := by
  have eq (f : W → ℝ) : realE (rename e G) f = realE G (fun v => f (e v)) := by
    rw [realE,← Equiv.sum_comp e]
    simp [rename,realE]
  have h : unitCosts (rename e G) (e a) (e b) = unitCosts G a b := by
    ext t
    constructor
    · rintro ⟨f,l,r,m⟩
      exact ⟨_,l,r,(eq f).symm.trans m⟩
    rintro ⟨f,l,r,m⟩
    exact ⟨fun w => f (e.symm w),by simpa,by simpa,by rw [eq];simpa⟩
  rw [capacity,capacity,h]

lemma finite_at_order (n : ℕ) : (atOrder n).Finite := by
  let vals := fun z : (Fin n → Finset (Fin n)) × Fin n × Fin n =>
    (distance z.1 z.2.1 z.2.2:ℝ)*capacity z.1 z.2.1 z.2.2
  apply (Set.finite_range vals).subset
  rintro _ ⟨V,fv,dc,G,h,_,a,b,_,rfl⟩
  let e := Fintype.equivFinOfCardEq h
  exact ⟨⟨rename e G,e a,e b⟩,by simp [vals,rename_dist,rename_cap]⟩

theorem order_maximum {n : ℕ} (hn : 2 ≤ n) : IsGreatest (atOrder n) (orderOpt n) := by
  classical
  let G (x : Fin n) := univ.erase x
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ne : a ≠ b := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have sc : SimpleConnected G := by
    refine ⟨by simp [G],fun x y => by simp [G,ne_comm],?_⟩
    intro c h x y hx hy
    by_cases m : y = x
    · rw [m]
    exact h x y hx hy (by simp [G,m])
  have m : (distance G a b:ℝ)*capacity G a b ∈ atOrder n :=
    ⟨Fin n,_,_,G,Fintype.card_fin n,sc,a,b,ne,rfl⟩
  have f := finite_at_order n
  obtain ⟨r,i,g⟩ := f.toFinset.exists_max_image id ⟨_,f.mem_toFinset.mpr m⟩
  have j : IsGreatest (atOrder n) r := ⟨f.mem_toFinset.mp i,fun v hv => g v (f.mem_toFinset.mpr hv)⟩
  rw [orderOpt,j.csSup_eq]
  exact j
end Cover.Voltage
end
