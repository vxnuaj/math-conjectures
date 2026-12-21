import SmallCaps.Crossing

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {g g₁ g₂ : Cube n → ℝ}

theorem coeff_lipschitz (f g : Cube n → ℝ) (i : Fin n) :
    |coeff f i - coeff g i| ≤ E (fun x => |f x - g x|) := by
  unfold coeff E
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro x _
  rw [← sub_mul,abs_mul]
  cases h : x i <;> simp [X,h]

theorem vote_options (s : Finset (Fin n)) (d : Vec n) (i : Fin n) :
    voteRow s d i = 1 ∨ voteRow s d i = -1 ∨ voteRow s d i = 0 := by
  unfold voteRow sg
  split_ifs <;> simp

theorem majority_separation (ho : Odd k) (hg₁ : majority k g₁) (hg₂ : majority k g₂)
    (hne : g₁ ≠ g₂) : ∃ i, u k ≤ |coeff g₁ i - coeff g₂ i| := by
  obtain ⟨a,⟨s,hk,ha⟩,hx⟩ := hg₁
  obtain ⟨b,⟨s',hk',hb⟩,hy⟩ := hg₂
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr ho.pos
  have hg : g₁ = fun x => sg (block s a x) :=
    funext fun x => (hx x).trans (lin_flat hp ha x)
  have hg' : g₂ = fun x => sg (block s' b x) :=
    funext fun x => (hy x).trans (lin_flat hp hb x)
  have he : voteRow s a ≠ voteRow s' b := by
    intro h
    apply hne
    rw [hg,hg']
    simp only [← vote_lin,h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  refine ⟨i,?_⟩
  rw [hg,hg',vote_coeff (hk ▸ ho : Odd s.card),vote_coeff (hk' ▸ ho : Odd s'.card),
    hk,hk',← mul_sub,abs_mul,abs_of_pos (u_pos ho.pos)]
  apply le_mul_of_one_le_right (u_pos ho.pos).le
  rcases vote_options s a i with h|h|h <;>
    rcases vote_options s' b i with e|e|e <;> rw [h,e] at hi ⊢ <;> first | contradiction | norm_num

theorem nearest_vote (ho : Odd k) (hg : majority k g)
    (hd : E (fun x => |f x-g x|) ≤ u k/2) (hg₁ : majority k g₁) :
    E (fun x => |f x-g x|) ≤ E (fun x => |f x-g₁ x|) := by
  by_cases he : g = g₁
  · rw [he]
  obtain ⟨i,hi⟩ := majority_separation ho hg hg₁ he
  have h := hi.trans (abs_sub_le (coeff g i) (coeff f i) (coeff g₁ i))
  rw [abs_sub_comm (coeff g i)] at h
  linarith only [hd,h,coeff_lipschitz f g i,coeff_lipschitz f g₁ i]

theorem head_majority (ho : Odd k) (n : ℕ) : majority k (headVote k n) := by
  have hg := block_majority (headSet k n) (fun _ => 1) (by rwa [head_card])
  rw [head_card] at hg
  exact hg

theorem head_closest (ho : Odd k) {g : Cube (k+n) → ℝ} (hg : majority k g)
    (ht : 0 < t) (hd : k*u k-active k n t ≤ u k/2) :
    k*u k - active k n t - 4*k*exp (-4*t^2) ≤ E (fun x => |threshold k n t x-g x|) := by
  apply le_trans _ (nearest_vote ho (head_majority ho n) _ hg)
  · linarith only [head_wrong ho n ht]
  apply le_trans _ ((head_cost ho n t).le.trans hd)
  exact voteCost_l1 (by rwa [head_card]) _ _

end SmallCaps

