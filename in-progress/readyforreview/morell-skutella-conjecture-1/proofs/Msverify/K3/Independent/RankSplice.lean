/- The last event larger than D+b. No reachability qualifier is required. -/
import Msverify.K3.Independent.FiniteRatio

namespace Msverify.K3.LastEvent
open Game Ratio Finset

abbrev Pos (n : ℕ) := Fin 3 → Fin n
abbrev Events (n : ℕ) := List (Finset (Fin n))
variable {D b n : ℕ} {S P : Events n} {H L : Finset (Fin n)} {T : Pos n → Prop}

def pair (L : Finset (Fin n)) (f : Pos n) : Prop :=
  f 0 ∈ L ∧ f 1 ∈ L ∧ f 2 ∉ L

inductive Target (D b : ℕ) : (Pos n → Prop) → Prop where
  | distinct (t : Fin n → Fin 3) (copies : Copies t (vector D b)) :
      Target D b (fun f => ∀ i, t (f i) = i)
  | pooled (L : Finset (Fin n)) (lo : D+b < L.card) (hi : L.card ≤ 2*D) :
      Target D b (pair L)

def Solves (D b : ℕ) (T : Pos n → Prop) (P : Events n) : Prop :=
  ∃ f, T f ∧ Run (vector D b) (D+1) P f

def Fit (D b : ℕ) (E : Finset (Fin n)) (f : Pos n) : Prop :=
  |weight (vector D b) E f - (E.card : ℤ)| < ((D+1:ℕ) : ℤ)

def Finish (D b : ℕ) (T : Pos n → Prop) : Events n → Pos n → Prop
  | [], f => T f
  | E::R, f => Fit D b E f ∧ ∃ g, (∀ i, Forward.Exchange E (f i) (g i)) ∧ Finish D b T R g

/-- Suffix S is newest first, as in Run. -/
def Ends (D b : ℕ) (T : Pos n → Prop) (S : Events n) : Pos n → Prop :=
  Finish D b T S.reverse

theorem attach {f : Pos n} (pre : Run (vector D b) (D+1) P f)
    (post : Ends D b T S f) : Solves D b T (S ++ P) := by
  unfold Ends at post
  suffices ∀ R : Events n, ∀ P f, Run (vector D b) (D+1) P f →
      Finish D b T R f → Solves D b T (R.reverse ++ P) by
    simpa using this S.reverse P f pre post
  intro R
  induction R with
  | nil => exact fun _ f hf h => ⟨f,h,hf⟩
  | cons E R ih =>
    intro P f hf h
    rw [Finish] at h
    obtain ⟨fit,g,hg,next⟩ := h
    simpa using ih _ g (.step hf fit hg) next

variable {x y z : Fin n}

def Available (D b : ℕ) (P : Events n) (x y z : Fin n) : Prop :=
  Run (vector D b) (D+1) P ![x,y,z]

def Hit (D b : ℕ) (T : Pos n → Prop) (S : Events n) (x y z : Fin n) : Prop :=
  Ends D b T S ![x,y,z] ∨ Ends D b T S ![y,x,z]

theorem Hit.symm (h : Hit D b T S x y z) : Hit D b T S y x z := Or.symm h

/-- At a failed last large event, the putative suffix property. -/
def Link (D b : ℕ) (T : Pos n → Prop) (S : Events n) (H L : Finset (Fin n)) : Prop :=
  ∀ z ∈ L, ∀ w ∉ L, ∃ h ∈ H,
    Hit D b T S h z w

def Local (D b n : ℕ) : Prop :=
  ∀ (T : Pos n → Prop), Target D b T → ∀ (S P : Events n) (H : Finset (Fin n)),
    (∀ E ∈ S, E.card ≤ D+b) → D+b < H.card → ¬ Solves D b T (S ++ H::P) →
    ∃ L, H ⊆ L ∧ L.card ≤ 2*D ∧ Link D b T S H L

theorem fit_iff {E : Finset (Fin n)} {f : Pos n} :
    Fit D b E f ↔
    |((if f 0 ∈ E then (D:ℤ) else 0) + (if f 1 ∈ E then (D:ℤ) else 0) +
        (if f 2 ∈ E then (b:ℤ) else 0)) - (E.card:ℤ)| ≤ (D:ℤ) := by
  unfold Fit weight
  rw [Fin.sum_univ_three, Nat.cast_add, Nat.cast_one, Int.lt_add_one_iff]
  rfl

theorem Available.symm (h : Available D b P x y z) : Available D b P y x z := by
  let swap (f : Pos n) := ![f 1,f 0,f 2]
  suffices ∀ f, Run (vector D b) (D+1) P f → Run (vector D b) (D+1) P (swap f) from
    this _ h
  clear h
  intro f r
  induction r with
  | free => exact .free _
  | @step L H f g pre fit mv ih =>
    refine .step ih ?_ ?_
    · apply (fit_iff (D:=D) (b:=b)).mpr
      have := (fit_iff (D:=D) (b:=b) (E:=H) (f:=f)).mp fit
      rw [add_comm (if f 0 ∈ H then (D:ℤ) else 0)] at this
      exact this
    intro i
    fin_cases i
    · exact mv 1
    · exact mv 0
    exact mv 2

theorem Available.contra (h : Available D b P x y z) (bad : ¬ Solves D b T (S ++ P))
    (a : Hit D b T S x y z) : False :=
  a.elim (fun e => bad (attach h e)) (fun e => bad (attach h.symm e))

theorem splice (sub : H ⊆ L) (lo : D+b < H.card) (hi : L.card ≤ 2*D)
    (link : Link D b T S H L) (pre : Solves D b (pair L) ((L \ H)::P)) :
    Solves D b T (S ++ H::P) := by
  obtain ⟨g,⟨g0,g1,g2⟩,run⟩ := pre
  cases run with
  | @step _ _ f _ hf fit mv =>
    have stay (i : Fin 3) : f i ∈ L ↔ g i ∈ L := by
      rcases mv i with he|⟨ha,hb⟩
      · rw [he]
      exact iff_of_true (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
    have f0 := (stay 0).mpr g0
    have f1 := (stay 1).mpr g1
    have f2 := mt (stay 2).mp g2
    have fh : f 2 ∉ H := fun h => f2 (sub h)
    have hh := card_le_card sub
    have hit : f 0 ∈ H ∨ f 1 ∈ H := by
      by_contra! hn
      have test := (fit_iff (D:=D) (b:=b) (E:=L \ H) (f:=f)).mp fit
      rw [if_pos (mem_sdiff.mpr ⟨f0,hn.1⟩),if_pos (mem_sdiff.mpr ⟨f1,hn.2⟩),
        if_neg (fun h => f2 (mem_sdiff.mp h).1),card_sdiff_of_subset sub,abs_le] at test
      omega
    have hfit : Fit D b H f := by
      rw [fit_iff,if_neg fh,abs_le]
      split_ifs <;> first | omega | grind
    rcases hit with a|a
    · obtain ⟨h,hh,ok⟩ := link (f 1) f1 (f 2) f2
      by_contra bad
      refine Available.contra (Run.step hf hfit ?_) bad ok
      intro i
      fin_cases i
      · exact Or.inr ⟨a,hh⟩
      · exact Or.inl rfl
      exact Or.inl rfl
    obtain ⟨h,hh,ok⟩ := link (f 0) f0 (f 2) f2
    by_contra bad
    refine Available.contra (Run.step hf hfit ?_) bad ok.symm
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨a,hh⟩
    exact Or.inl rfl

theorem eraseFirst {f : Pos n} (h : Run (vector D b) (D+1) (P ++ [H]) f) :
    Run (vector D b) (D+1) P f := by
  induction P generalizing f with
  | nil => exact .free _
  | cons E P ih =>
    rw [List.cons_append] at h
    cases h with
    | step pre fit move => exact .step (ih pre) fit move

def num (D b : ℕ) (P : Events n) := (P.filter fun E => D+b < E.card).length

theorem split_last (D b : ℕ) (R : Events n) :
    (∀ E ∈ R, E.card ≤ D+b) ∨
    ∃ S P H, R = S ++ H::P ∧ (∀ E ∈ S, E.card ≤ D+b) ∧ D+b < H.card ∧
      num D b R = num D b P + 1 := by
  induction R with
  | nil => exact Or.inl (by simp)
  | cons E R ih =>
    by_cases big : D+b < E.card
    · exact Or.inr ⟨[],R,E,rfl,by simp,big,by simp [num,big]⟩
    rcases ih with all|⟨S,P,H,h,ok,large,c⟩
    · exact Or.inl (by simpa [Nat.le_of_not_lt big] using all)
    refine Or.inr ⟨E::S,P,H,by rw [h,List.cons_append],?_,large,?_⟩
    · simpa [Nat.le_of_not_lt big] using ok
    simpa [num,big] using c

theorem solve (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D) (key : Local D b n)
    {T : Pos n → Prop} (R : Events n) (ht : Target D b T) : Solves D b T R := by
  by_contra bad
  rcases split_last D b R with small|⟨S,P,H,rfl,small,big,c⟩
  · have fail : ¬ Solves D b T (R ++ univ::[]) := by
      rintro ⟨f,hf,h⟩
      exact bad ⟨f,hf,eraseFirst h⟩
    have big : D+b < (univ : Finset (Fin n)).card := by rw [card_univ,Fintype.card_fin]; omega
    obtain ⟨L,sub,hi,_⟩ := key T ht R [] univ small big fail
    have := card_le_card sub
    rw [card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨L,sub,hi,link⟩ := key T ht S P H small big bad
  have lo := big.trans_le (card_le_card sub)
  have cap : ¬ D+b < (L \ H).card := by
    rw [card_sdiff_of_subset sub]
    omega
  exact bad (splice sub big hi link (solve hn hb hd key ((L \ H)::P) (.pooled L lo hi)))
termination_by num D b R
decreasing_by
  rw [show R = S ++ H::P by assumption,c]
  simp [num,cap]

theorem graph (key : ∀ D b n, n = 2*D+b → 1 < b → b < D → Local D b n) :
    C1.ThreeDemands := by
  by_contra bad
  obtain ⟨l,u,hl,hlu,hu,M,hM,fail⟩ := Ratio.interval bad
  obtain ⟨D,hD⟩ := exists_nat_gt (max (M : ℝ) (max (1/l) (1/(u-l))))
  have dm := (le_max_left ..).trans_lt hD
  have hn : M < D := by exact_mod_cast dm
  have pos : (0:ℝ) < D := by exact_mod_cast (hM.trans hn)
  have h₁ := (div_lt_iff₀ hl).mp ((le_max_left ..).trans_lt ((le_max_right ..).trans_lt hD))
  have h₂ := (div_lt_iff₀ (sub_pos.mpr hlu)).mp
    ((le_max_right ..).trans_lt ((le_max_right ..).trans_lt hD))
  let b := ⌊l*D⌋₊+1
  have low : l*D < (b:ℝ) := by
    unfold b
    push_cast
    exact Nat.lt_floor_add_one _
  have high : (b:ℝ) < u*D := by
    unfold b
    push_cast
    linarith [Nat.floor_le (mul_pos hl pos).le]
  have hb : 1 < b := by exact_mod_cast (show (1:ℝ) < b by linarith)
  have hd : b < D := by exact_mod_cast high.trans (by simpa using mul_lt_mul_of_pos_right hu pos :
    u*(D:ℝ) < D)
  have fail' := fail D b hn.le ((lt_div_iff₀ pos).mpr low) ((div_lt_iff₀ pos).mpr high)
  apply Bool.eq_false_iff.mp fail'
  rw [vector_iff]
  obtain ⟨t,hc⟩ := labeling (vector D b)
  have size : ∑ i, vector D b i = 2*D+b := by simp [Fin.sum_univ_three,vector,two_mul]
  exact ⟨t,hc,fun R => solve size hb hd (key _ _ _ size hb hd) R (.distinct t hc)⟩

end Msverify.K3.LastEvent
