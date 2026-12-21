import SmallCaps.RoundInterior

noncomputable section
namespace SmallCaps.Large
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Switch
variable {i : Fin n} {p q c L ρ : ℝ} {w : Vec n}

def switchVote (i : Fin n) (s : Finset (Fin n)) (w : Vec n) (a : ℝ) (x : Cube n) :=
  a*(sg (w i)*X x i) + block s w x

def Override (k : ℕ) (f : Cube n → ℝ) :=
  ∃ (i : Fin n) (s : Finset (Fin n)) (w : Vec n), i ∉ s ∧ s.card=k ∧
    ∀ x, f x=sg (switchVote i s w (k-1) x)

def bits (k : ℕ) (p : ℝ) := (k=3 ∧ p=1/4) ∨ (k=4 ∧ p=1/8)

theorem vote_expectation (hi : i ∉ s) (w : Vec n) (ha : 0 ≤ a) :
    E (fun x => |switchVote i s w a x|) = bin s.card (fun z => max a |z|)/2^s.card := by
  rw [← block_law s w]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
  rw [E_pair i,← E_mul]
  congr 1
  funext x
  rw [switchVote,switchVote,block_flip hi,X_flip,mul_neg]
  have hx : sg (w i)*X x i = 1 ∨ sg (w i)*X x i = -1 := by
    unfold sg X
    split <;> split <;> norm_num
  rcases hx with hx|hx <;> rw [hx] <;> simp only [abs_eq_max_neg,max_def] <;>
    split_ifs <;> linarith

theorem vote_moments (hi : i ∉ s) (w : Vec n) (hs : s.card=k) (h : bits k p) :
    E (fun x => |switchVote i s w (k-1) x|) = k-1+p ∧
    E (fun x => |switchVote i s w k x|) = k := by
  have ha : (1:ℝ) ≤ k := by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  rw [vote_expectation hi w (sub_nonneg.mpr ha),vote_expectation hi w (by positivity),hs]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [bin,sum_range_succ,Nat.choose]

theorem vote_separated (hs : s.card=k) (w : Vec n) (i : Fin n) (x : Cube n) :
    1 ≤ |switchVote i s w (k-1) x| := by
  obtain ⟨l,hl⟩ := block_parity s w x
  have hx : sg (w i)*X x i = 1 ∨ sg (w i)*X x i = -1 := by
    unfold sg X
    split <;> split <;> norm_num
  rw [switchVote,hl,hs]
  rcases hx with hx|hx <;> rw [hx]
  · rcases Nat.eq_zero_or_pos l with hl|hl
    · rw [hl,Nat.cast_zero];exact le_trans (by linarith) (neg_le_abs _)
    have hh : (1:ℝ) ≤ l := by exact_mod_cast hl
    exact le_trans (by linarith) (le_abs_self _)
  · rcases lt_or_ge l k with h|h
    · have hh : (l:ℝ)+1 ≤ k := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    have hh : (k:ℝ) ≤ l := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)

theorem vote_pair (hs : s.card=k) (w : Vec n) (i : Fin n) (x : Cube n) :
    sg (switchVote i s w (k-1) x)*switchVote i s w k x = |switchVote i s w k x| := by
  have hh := vote_separated hs w i x
  have hx : |sg (w i)*X x i| = 1 := by
    unfold sg X
    split <;> split <;> norm_num
  have hz : switchVote i s w k x = switchVote i s w (k-1) x+sg (w i)*X x i := by
    unfold switchVote;ring
  obtain ⟨hu,hv⟩ := abs_le.mp hx.le
  rw [hz,sg]
  split
  · rename_i he
    rw [abs_of_nonneg he] at hh
    rw [one_mul,abs_of_nonneg (by linarith only [hh,hu])]
  rename_i he
  rw [abs_of_neg (lt_of_not_ge he)] at hh
  rw [neg_one_mul,abs_of_nonpos (by linarith only [hh,hv])]

theorem vote_contact (hf : bounded f) (hi : i ∉ s) (w : Vec n) (hs : s.card=k)
    (h : bits k p)
    (hv : E (fun x => f x*switchVote i s w (k-1) x)=k-1+p) :
    Override k f := by
  have hn (x : Cube n) : 0 ≤ |switchVote i s w (k-1) x| - f x*switchVote i s w (k-1) x := by
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf x)
  have he := E_zero hn (by rw [E_sub,hv,(vote_moments hi w hs h).1,sub_self])
  refine ⟨i,s,w,hi,hs,fun x => ?_⟩
  apply mul_right_cancel₀ (abs_pos.mp (zero_lt_one.trans_le (vote_separated hs w i x)))
  exact (sub_eq_zero.mp (he x)).symm.trans (sg_mul _).symm


theorem vote_linear (f : Cube n → ℝ) (i : Fin n) (s : Finset (Fin n)) (w : Vec n) (a : ℝ) :
    E (fun x => f x*switchVote i s w a x) =
      a*(sg (w i)*coeff f i)+∑ j ∈ s, sg (w j)*coeff f j := by
  have h (x : Cube n) : f x*switchVote i s w a x =
      a*(sg (w i)*(f x*X x i)) + f x*lin (part s (fun j => sg (w j))) x := by
    rw [lin_part,switchVote,block];ring
  simp only [h,E_add,E_mul,support_identity,part,ite_mul,zero_mul,sum_ite_mem,univ_inter]
  rfl

theorem Override.score (hf : Override k f) (h : bits k p) :
    (1-p)^2+k*p^2 ≤ W f := by
  obtain ⟨i,s,w,hi,hs,hw⟩ := hf
  obtain ⟨hm,hk⟩ := vote_moments hi w hs h
  have hz := vote_linear f i s w (k-1)
  have hz' := vote_linear f i s w k
  conv_lhs at hz => arg 1; ext x;rw [hw,sg_mul]
  conv_lhs at hz' => arg 1; ext x;rw [hw,vote_pair hs]
  rw [hm] at hz
  rw [hk] at hz'
  have he : sg (w i)*coeff f i=1-p := by linarith only [hz,hz']
  have hx : (∑ j ∈ s, sg (w j)*coeff f j)=k*p := by
    rw [he] at hz'
    linarith only [hz']
  have hσ (j : Fin n) : sg (w j)^2=1 := by unfold sg;split <;> norm_num
  have hh := sum_nonneg (s:=s) (fun j _ => sq_nonneg (coeff f j-p*sg (w j)))
  simp_rw [sub_sq,mul_pow,hσ,mul_one,show ∀ j, 2*coeff f j*(p*sg (w j))=
    2*p*(sg (w j)*coeff f j) by intros;ring] at hh
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hx,sum_const,nsmul_eq_mul,hs] at hh
  have hu := congrArg (fun z : ℝ => z^2) he
  rw [mul_pow,hσ,one_mul] at hu
  rw [W,normSq,← s.sum_add_sum_compl]
  linarith only [hh,hu,single_le_sum (f:=fun j => coeff f j^2)
    (fun j _ => sq_nonneg _) (mem_compl.mpr hi)]

theorem identify_override (hf : bounded f) (h : bits k p)
    (he : |coeff f i| =1-p) (hw : normSq (rem f i) = k*p^2)
    (hh : ∀ j, |rem f i j| =0 ∨ |rem f i j| =p) : Override k f := by
  let s := univ.filter (fun j => |rem f i j| ≠ 0)
  have hp : 0 < p := by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have hi : i ∉ s := by simp [s,rem,part]
  have hs : s.card=k := by
    have ht (j : Fin n) : |rem f i j| = if j ∈ s then p else 0 := by
      simp only [s,mem_filter,mem_univ,true_and]
      split
      · exact (hh j).resolve_left (by assumption)
      rename_i hn
      exact not_not.mp hn
    have hv : normSq (rem f i)=s.card*p^2 := by
      unfold normSq
      simp_rw [← sq_abs (rem f i _),ht]
      simp [ite_pow,sum_ite_mem]
    exact_mod_cast (mul_right_cancel₀ (sq_pos_of_pos hp).ne' (hv.symm.trans hw))
  refine vote_contact hf hi (coeff f) hs h ?_
  rw [vote_linear,sg_mul,he]
  have hv (j : Fin n) (hj : j ∈ s) : sg (coeff f j)*coeff f j=p := by
    have hh' := (hh j).resolve_left (mem_filter.mp hj).2
    have he' : j ≠ i := by rintro rfl;exact hi hj
    rw [sg_mul]
    simpa [rem,part,he'] using hh'
  rw [sum_congr rfl hv,sum_const,nsmul_eq_mul,hs]
  ring


theorem three_classification (hf : bounded f) (hc : cap (coeff f) (3/4)) :
    W f=3/4 ↔ majority 3 f ∨ Override 3 f := by
  constructor
  · intro hw
    by_cases hh : cap (coeff f) (1/2)
    · left
      rw [← threeU] at hh
      exact (odd_weight (by decide : Odd 3) hf hh).2.mp (hw.trans threeV.symm)
    right
    unfold cap at hh
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have he := (hc i).eq_of_not_lt fun h => (vote_interior hf hi h).ne hw
    have he' := cost_bound hf i
    rw [he] at he'
    have hv : normSq (rem f i) = 3/16 := by
      have hl := rem_mass f i
      rw [he] at hl
      linarith
    have hcap := rem_cap hf i (by linarith only [he])
    rw [he] at hcap
    have ht : Tight (rem f i) (1/4) :=
      ⟨by norm_num,by norm_num at hcap;exact hcap,by linarith,by linarith,by linarith⟩
    exact identify_override hf (Or.inl ⟨rfl,rfl⟩ : bits 3 (1/4))
      (i:=i) (by linarith) (by norm_num;linarith) ht.entries
  rintro (h|h)
  · exact (majorValue (by decide) f h).trans threeV
  have hh := h.score (Or.inl ⟨rfl,rfl⟩ : bits 3 (1/4))
  norm_num at hh
  exact (three_quarter hf hc).antisymm (by linarith)

end SmallCaps.Large

