import SmallCaps.WidthMetric
import SmallCaps.RowExamples
import SmallCaps.VoteSharp

/-! The least uniform coefficients, including the restriction to good
thresholds. The parameter m is two less than the width tested. -/

noncomputable section
namespace SmallCaps.Recovery
open Real Filter Topology RowSharp
variable {m k : ℕ} {ε : ℝ}

def rowSet (m : ℕ) : Set ℝ := {C | 0 ≤ C ∧
    ∀ b, Kinterval m b → ∀ (n : ℕ) (a : Vec n), unitCap a b →
      max (M (m+4)) (G m b) < moment a →
      ∃ s : Finset (Fin n), s.card = m+2 ∧
        M (m+2)*flatDistanceSq a s ≤ C*(M (m+2)-moment a)}

def voteSet (m : ℕ) (restricted : Bool) : Set ℝ := {C | 0 ≤ C ∧
    ∀ θ t, Finterval m θ → slope m θ t → ∀ (n : ℕ) (f : Cube n → ℝ),
      bounded f → (restricted = true → Good f) → cap (coeff f) θ →
      max (V (m+4)) (J m θ t) < W f →
      ∃ g : Cube n → ℝ, majority (m+2) g ∧
        u (m+2)*E (fun x => |f x-g x|) ≤ C*(V (m+2)-W f)}

def rowCoeff (m : ℕ) := sInf (rowSet m)
def voteCoeff (m : ℕ) (restricted : Bool) := sInf (voteSet m restricted)

theorem row_metric {C : ℝ} (ho : Odd m) :
    C ∈ rowSet m ↔ 0 ≤ C ∧ ∀ b, Kinterval m b → ∀ (n : ℕ) (a : Vec n), unitCap a b →
      max (M (m+4)) (G m b) < moment a → ∃ v, flat (m+2) v ∧
        M (m+2)*normSq (a-v) ≤ C*(M (m+2)-moment a) := by
  have hp := M_pos (odd_two ho).pos
  constructor
  · rintro ⟨hc,H⟩
    refine ⟨hc,fun b hb n a ha h => ?_⟩
    obtain ⟨s,hs,hD⟩ := H b hb n a ha h
    refine ⟨_,hs ▸ aligned_flat a s,?_⟩
    rw [aligned_metric ha.1 (by omega)]
    exact hD
  rintro ⟨hc,H⟩
  refine ⟨hc,fun b hb n a ha h => ?_⟩
  obtain ⟨v,⟨s,hs,he⟩,hd⟩ := H b hb n a ha h
  rw [← hs] at he
  exact ⟨s,hs,(mul_le_mul_of_nonneg_left (closest_metric ha.1 (by omega) he) hp.le).trans hd⟩

theorem finite_majorities (n k : ℕ) :
    {g : Cube n → ℝ | majority k g}.Finite := by
  let encode (h : Cube n → Bool) : Cube n → ℝ := fun x => if h x then 1 else -1
  refine (Set.finite_range encode).subset ?_
  intro g hg
  obtain ⟨a,_,h⟩ := hg
  refine ⟨fun x => decide (0 ≤ lin a x),funext fun x => ?_⟩
  simp [h,encode,sg]

theorem closed_test {ι : Type} {A : Set ι} (hA : A.Finite) (f : ι → ℝ) (z : ℝ) :
    IsClosed {C : ℝ | ∃ i ∈ A, f i ≤ C*z} := by
  rw [show {C : ℝ | ∃ i ∈ A, f i ≤ C*z} = ⋃ i ∈ A, {C : ℝ | f i ≤ C*z} by ext; simp]
  exact hA.isClosed_biUnion fun _ _ => isClosed_le continuous_const (by fun_prop)

theorem closed_rows (m : ℕ) : IsClosed (rowSet m) := by
  unfold rowSet
  rw [Set.setOf_and]
  refine isClosed_Ici.inter ?_
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact closed_test (Set.toFinite {s : Finset (Fin n) | s.card = m+2})
    (fun s => M (m+2)*flatDistanceSq a s) _

theorem closed_votes (m : ℕ) (r : Bool) : IsClosed (voteSet m r) := by
  unfold voteSet
  rw [Set.setOf_and]
  refine isClosed_Ici.inter ?_
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun θ => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun n => isClosed_iInter fun f =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => ?_
  exact closed_test (finite_majorities n (m+2))
    (fun g => u (m+2)*E (fun x => |f x-g x|)) _

theorem least_at (ho : Odd m) (hn : 56000 ≤ m) :
    (IsLeast (rowSet m) (rowCoeff m) ∧ rowCoeff m ≤ 4) ∧
    ∀ r : Bool, IsLeast (voteSet m r) (voteCoeff m r) ∧ voteCoeff m r ≤ 4 := by
  obtain ⟨K,F⟩ := explicit_recovery ho hn
  have h₁ : (4:ℝ) ∈ rowSet m := by
    refine ⟨by norm_num, fun b hb _ a ha h => ?_⟩
    obtain ⟨s,hs,hd⟩ := (K b hb).2.2.2 a ha h
    rw [le_div_iff₀ (M_pos (odd_two ho).pos),mul_comm (flatDistanceSq _ _)] at hd
    exact ⟨s,hs,hd⟩
  have hd : BddBelow (rowSet m) := ⟨0,fun _ h => h.1⟩
  refine ⟨⟨⟨(closed_rows m).csInf_mem ⟨_,h₁⟩ hd,fun _ h => csInf_le hd h⟩,csInf_le hd h₁⟩,?_⟩
  intro r
  have h₂ : (4:ℝ) ∈ voteSet m r := by
    refine ⟨by norm_num,fun θ t hb ht _ f hf _ ha h => ?_⟩
    obtain ⟨g,hg,hD⟩ := ((F θ hb).2 t ht).2.2.2 f hf ha h
    rw [le_div_iff₀ (u_pos (odd_two ho).pos),mul_comm (E _)] at hD
    exact ⟨g,hg,hD⟩
  have hv : BddBelow (voteSet m r) := ⟨0,fun _ h => h.1⟩
  exact ⟨⟨(closed_votes m r).csInf_mem ⟨_,h₂⟩ hv,fun _ h => csInf_le hv h⟩,csInf_le hv h₂⟩

theorem rows (he : 0 < ε) : ∀ᶠ m : ℕ in atTop, Odd m →
    IsLeast (rowSet m) (rowCoeff m) ∧
    rowRate (m+2) (-ε) < rowCoeff m ∧ rowCoeff m ≤ rowRate (m+2) ε := by
  filter_upwards [sharp_width_K_exact he, sharp_width_K_lower he] with m hu hl ho
  have hp : rowRate (m+2) ε ∈ rowSet m := by
    refine ⟨?_,fun _ hb _ a ha h => hu ho hb a ha h⟩
    unfold rowRate
    have := rate_pos (m+2)
    positivity
  have hd : BddBelow (rowSet m) := ⟨0,fun _ h => h.1⟩
  have hc : IsLeast (rowSet m) (rowCoeff m) :=
    ⟨(closed_rows m).csInf_mem ⟨_,hp⟩ hd,fun _ h => csInf_le hd h⟩
  refine ⟨hc,?_,hc.2 hp⟩
  obtain ⟨hb,n,a,ha,h₁,h₂,h₃⟩ := hl ho
  obtain ⟨s,hs,hs'⟩ := hc.1.2 _ hb n a ha h₁
  exact lt_of_mul_lt_mul_right ((h₃ s hs).trans_le hs') (sub_pos.mpr h₂).le

theorem voteRate_pos (hk : 1 ≤ k) (he : 0 < ε) : 0 < voteRate k ε := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl := log_nonneg hk'
  have hl' := log_le_self hl
  have hp := log_nonneg (show 1 ≤ 16/π by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four])
  have hh : 0 < 2*log k-log (log k)+2+log (16/π)+ε := by linarith only [hl,hl',hp,he]
  unfold voteRate
  positivity

theorem votes (he : 0 < ε) : ∀ᶠ m : ℕ in atTop, Odd m → ∀ r : Bool,
    IsLeast (voteSet m r) (voteCoeff m r) ∧
    voteRate (m+2) (-ε) < voteCoeff m r ∧ voteCoeff m r ≤ voteRate (m+2) ε := by
  filter_upwards [Slice.sharp_width_F_exact he, sharp_width_F_lower he] with m hu hl ho r
  have hp : voteRate (m+2) ε ∈ voteSet m r :=
    ⟨(voteRate_pos (by omega) he).le,fun _ _ hb ht _ f hf _ ha h => hu ho hb ht f hf ha h⟩
  have hd : BddBelow (voteSet m r) := ⟨0,fun _ h => h.1⟩
  have hc : IsLeast (voteSet m r) (voteCoeff m r) :=
    ⟨(closed_votes m r).csInf_mem ⟨_,hp⟩ hd,fun _ h => csInf_le hd h⟩
  refine ⟨hc,?_,hc.2 hp⟩
  obtain ⟨hb,hex⟩ := hl ho
  obtain ⟨t,ht,_⟩ := solve_slope ho (u_pos (odd_two ho).pos) hb.2
  obtain ⟨n,f,hf,ha,h₁,h₂,h₃⟩ := hex t ht
  obtain ⟨g,hg,hg'⟩ :=
    hc.1.2 _ _ hb ht n f (fun x => (hf.1 x).le) (fun _ => hf) ha h₁
  exact lt_of_mul_lt_mul_right ((h₃ g hg).trans_le hg') (sub_pos.mpr h₂).le

variable {ι : Type*} {F : Filter ι} {mₙ : ι → ℕ}

theorem row_limit (hm : Tendsto mₙ F atTop) (ho : ∀ᶠ i in F, Odd (mₙ i)) :
    Tendsto (fun i => (rowCoeff (mₙ i)-2)/rate (mₙ i+2)) F (𝓝 16) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [hm.eventually (rows (half_pos hη)),ho] with i hi h
  obtain ⟨_,hl,hu⟩ := hi h
  unfold rowRate at hl hu
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (rate_pos _),div_lt_iff₀ (rate_pos _)]
  constructor <;> linarith only [hl,hu,mul_pos hη (rate_pos (mₙ i+2))]

theorem vote_limit (hm : Tendsto mₙ F atTop) (ho : ∀ᶠ i in F, Odd (mₙ i)) (r : Bool) :
    Tendsto (fun i => let k : ℝ := ↑(mₙ i+2 : ℕ); 8*k*(voteCoeff (mₙ i) r-1/2) - (2*log k-log (log k)+2+log (16/π)))
      F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [hm.eventually (votes (half_pos hη)),ho] with i hi h
  obtain ⟨_,hl,hu⟩ := hi h r
  have hq : (0:ℝ) < 8*↑(mₙ i+2 : ℕ) := by positivity
  unfold voteRate at hl hu
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hq] at hl
  rw [← sub_le_iff_le_add',le_div_iff₀ hq] at hu
  dsimp only
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [hl,hu,hη]

end SmallCaps.Recovery
