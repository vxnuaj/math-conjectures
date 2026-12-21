/- If the largest weight is unique, restore its excess with a uniform strict margin. -/
import Msverify.K3.Independent.FiniteStrict

namespace Msverify.K3.Lead

open Finset C1 Omit
variable {k : ℕ} [NeZero k] {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {u v : A → V} {s : V} {t : Fin k → V}
    {x : A → ℝ} {d : Fin k → ℝ} {i : Fin k} {δ : ℝ}

omit [Fintype V] [Fintype A] [DecidableEq V] [NeZero k] in
theorem cover (p : DirectedPath u v s (t i)) (hp : Supported x p) :
    ∃ q : Option A → DirectedPath u v s (t i), (∀ j, Supported x (q j)) ∧
      ∀ r : DirectedPath u v s (t i), Supported x r → ∀ a, ∃ j, (q j).flow a = r.flow a := by
  classical
  have h (a) : ∃ w : DirectedPath u v s (t i), Supported x w ∧
      ∀ r : DirectedPath u v s (t i), Supported x r → r.flow a ≠ p.flow a →
        w.flow a = r.flow a := by
    by_cases h : ∃ w : DirectedPath u v s (t i), Supported x w ∧ w.flow a ≠ p.flow a
    · obtain ⟨w,hw,diff⟩ := h
      refine ⟨w,hw,fun r _ ne => ?_⟩
      have := p.flow_eq_zero_or_one a
      have := w.flow_eq_zero_or_one a
      have := r.flow_eq_zero_or_one a
      omega
    exact ⟨p,hp,fun r hr ne => (h ⟨r,hr,ne⟩).elim⟩
  choose w hw he using h
  refine ⟨fun j => j.elim p w,?_,fun r hr a => ?_⟩
  · rintro (_|a)
    · exact hp
    exact hw a
  by_cases same : r.flow a = p.flow a
  · exact ⟨none,same.symm⟩
  exact ⟨some a,he a r hr same⟩

noncomputable def lower (d : Fin k → ℝ) (i : Fin k) (y : ℝ) :
    Fin k → ℝ := fun j => d j - if j = i then y else 0

noncomputable def portion {I : Type} [Fintype I] {w : V}
    (q : I → DirectedPath u v s w) (δ : ℝ) (a : A) :=
  ∑ j, δ * ((q j).flow a : ℝ)

variable {I : Type} [Fintype I] {q : I → DirectedPath u v s (t i)}

omit [Fintype V] [DecidableEq V] [Fintype A] [NeZero k] in
theorem bounds (pos : 0 < δ) (hq : ∀ j, Supported x (q j)) (a : A) :
    0 ≤ portion q δ a ∧ portion q δ a ≤ Fintype.card I * δ ∧
      (x a ≤ 0 → portion q δ a = 0) := by
  refine ⟨sum_nonneg (fun j _ => mul_nonneg pos.le (by exact_mod_cast (q j).flow_nonneg a)),?_,?_⟩
  · calc
      _ ≤ ∑ _j : I, δ := sum_le_sum fun j _ => by
        rcases (q j).flow_eq_zero_or_one a with h|h <;> simp [h,pos.le]
      _ = _ := by simp
  intro hx
  exact sum_eq_zero fun j _ => by
    have zero := ((q j).flow_eq_zero_or_one a).resolve_right (fun h => (hq j a h).not_ge hx)
    simp [zero]

omit [Fintype V] [NeZero k] in
theorem remove (pos : 0 < δ) (hx : FractionalMultiflow u v s t d x)
    (hq : ∀ j, Supported x (q j))
    (room : ∀ a, 0 < x a → Fintype.card I * δ ≤ x a) :
    FractionalMultiflow u v s t (lower d i (Fintype.card I * δ)) (fun a => x a - portion q δ a) := by
  refine ⟨fun a => sub_nonneg.mpr ?_,fun w => ?_⟩
  · by_cases h : 0 < x a
    · exact (bounds pos hq a).2.1.trans (room _ h)
    rw [(bounds pos hq a).2.2 (le_of_not_gt h)]
    exact hx.1 a
  have divq : div u v (portion q δ) w = realEndpointBalance s (t i) (Fintype.card I * δ) w := by
    have eq : div u v (portion q δ) w =
        ∑ j, div u v (fun a => δ * ((q j).flow a : ℝ)) w := by
      unfold div portion
      rw [sum_comm,sum_comm (s := univ.filter fun a => v a = w) (t := univ),sum_sub_distrib]
    rw [eq]
    simp_rw [DirectedPath.real_div_smul]
    simp only [sum_const,card_univ,nsmul_eq_mul,realEndpointBalance]
    split_ifs <;> ring
  have diff : div u v (fun a => x a - portion q δ a) w = div u v x w - div u v (portion q δ) w := by
    unfold div; simp_rw [sum_sub_distrib]; ring
  rw [diff,hx.2,divq]
  unfold multiflowBalance
  calc
    _ = ∑ j, (realEndpointBalance s (t j) (d j) w -
            if j=i then realEndpointBalance s (t i) (Fintype.card I * δ) w else 0) := by
      simp [sum_sub_distrib]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      by_cases eq : j = i
      · subst j; simp [lower,realEndpointBalance]; split_ifs <;> ring
      simp [lower,eq]

omit [Fintype V] [Fintype A] [DecidableEq V] [NeZero k] in
theorem error (pos : 0 < δ) (r : Routing u v s t) (a : A)
    (matchArc : ∃ j, (q j).flow a = (r i).flow a) :
    |routingLoad u v d r a - routingLoad u v (lower d i (Fintype.card I * δ)) r a -
       portion q δ a| ≤ Fintype.card I * δ - δ := by
  classical
  obtain ⟨j,hj⟩ := matchArc
  have eq : routingLoad u v d r a - routingLoad u v (lower d i (Fintype.card I * δ)) r a =
      Fintype.card I * δ * ((r i).flow a : ℝ) := by
    unfold routingLoad lower
    simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
    ring
  rw [eq]
  let f (l : I) := δ * ((r i).flow a : ℝ) - δ * ((q l).flow a : ℝ)
  have sum : ∑ l, f l = Fintype.card I * δ * ((r i).flow a : ℝ) - portion q δ a := by
    simp [portion,f,sum_sub_distrib,mul_assoc]
  rw [← sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ l : I, (δ - if l=j then δ else 0) := by
      refine sum_le_sum fun l _ => ?_
      by_cases h : l = j
      · subst l; simp [f,hj]
      rcases (q l).flow_eq_zero_or_one a with ha|ha <;>
        rcases (r i).flow_eq_zero_or_one a with hb|hb <;> simp [f,h,ha,hb,abs_of_pos pos,pos.le]
    _ = _ := by simp [sum_sub_distrib]

theorem margin (solve : C1.At k) (ac : Acyclic u v) (sep : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (hx : FractionalMultiflow u v s t d x)
    (pos : 0 < δ) (cap : ((Fintype.card A : ℝ)+1)*δ < d i)
    (gap : ∀ j, j ≠ i → d j + ((Fintype.card A : ℝ)+1)*δ ≤ d i)
    (room : ∀ a, 0 < x a → ((Fintype.card A : ℝ)+1)*δ ≤ x a) :
    ∃ r : Routing u v s t, (∀ j, Supported x (r j)) ∧
      ∀ a, |routingLoad u v d r a - x a| ≤ d i - δ := by
  obtain ⟨p,hp⟩ := RealDecomposition.supported_path u v hx (fun j => (hd j).le) i (hd i) (sep i)
  obtain ⟨f,hf,c⟩ := cover (t:=t) (i:=i) p (x:=x)
    (fun a h => hp a ((p.flow_eq_one_iff_mem a).mp h))
  let w := (Fintype.card (Option A) : ℝ)*δ
  have hw : w = ((Fintype.card A : ℝ)+1)*δ := by simp [w]
  have h := remove pos hx hf (by intro a ha; simpa [w] using room a ha)
  have valid (j) : 0 < lower d i w j := by
    by_cases he : j = i
    · subst j; simpa [lower,hw] using sub_pos.mpr cap
    simpa [lower,he] using hd j
  have top : largest (lower d i w) ≤ d i - w := by
    apply Finset.sup'_le
    intro j _
    by_cases he : j = i
    · simp [lower,he]
    simpa [lower,he,hw] using (le_sub_iff_add_le.mpr (gap j he))
  obtain ⟨r,supp,hr⟩ := Game.weak_supported solve ac sep valid h
  have keep (j) : Supported x (r j) := by
    intro a ha
    exact (bounds pos hf a).1.trans_lt (sub_pos.mp (supp j a ha))
  refine ⟨r,keep,fun a => ?_⟩
  have h1 := (hr a).trans top
  have h2 := error (d:=d) pos r a (c _ (keep i) a)
  change |routingLoad u v (lower d i w) r a - (x a - portion f δ a)| ≤ d i - w at h1
  change |routingLoad u v d r a - routingLoad u v (lower d i w) r a - portion f δ a| ≤ w - δ at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem strict (solve : C1.At k) (ac : Acyclic u v) (sep : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (hx : FractionalMultiflow u v s t d x)
    (unique : ∀ j, j ≠ i → d j < d i) :
    ∃ r : Routing u v s t, (∀ j, Supported x (r j)) ∧
      ∀ a, |routingLoad u v d r a - x a| < d i := by
  let f : Option (Fin k ⊕ A) → ℝ
    | none => d i / 2
    | some (.inl j) => if j = i then d i else d i - d j
    | some (.inr a) => if 0 < x a then x a else d i
  have pos (j) : 0 < f j := by
    rcases j with _|j
    · exact half_pos (hd i)
    rcases j with j|a
    · by_cases h : j = i
      · simpa [f,h] using hd i
      simpa [f,h] using sub_pos.mpr (unique _ h)
    simp only [f]; split <;> first | assumption | exact hd i
  obtain ⟨a,_,ha⟩ := exists_min_image univ f univ_nonempty
  let N := (Fintype.card A : ℝ)+1
  have big : 0 < N := by unfold N; positivity
  have u : 0 < f a / N := div_pos (pos _) big
  have h (j) : N * (f a / N) ≤ f j := by
    rw [mul_div_cancel₀ _ big.ne']
    exact ha j (mem_univ _)
  obtain ⟨r,supp,hr⟩ := margin (i:=i) solve ac sep hd hx u
    (lt_of_le_of_lt (h none) (half_lt_self (hd i))) (by
      intro j hj
      have := h (some (.inl j))
      simp [f,hj] at this
      unfold N at this
      linarith) (by
      intro e he
      simpa [f,he] using h (some (.inr e)))
  exact ⟨r,supp,fun x => (hr x).trans_lt (sub_lt_self _ u)⟩

end Msverify.K3.Lead

namespace Msverify.K3.Lead

open Finset C1

/-- Only the original distinct-destination convention is needed for the converse. -/
def UniqueStrict (k : ℕ) [NeZero k] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ),
    Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) →
    (∀ i, 0 < d i) → EquationOne u v s t d x →
    ∀ i, (∀ j, j ≠ i → d j < d i) →
      ∃ p : Routing u v s t, ∀ a, |routingLoad u v d p a - x a| < d i

theorem equivalence (k : ℕ) [NeZero k] : UniqueStrict k ↔ C1.At k := by
  constructor
  · intro h V A _ _ _ _ u v s t d x ha ht hs hd hx
    have hf := (equationOne_iff ht hs).mp hx
    obtain ⟨q⟩ := Game.Limit.seed ha hs hd hf
    by_contra bad
    obtain ⟨ε,hε,gap⟩ := Game.Limit.gap q bad
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty d
    change largest d = d i at hi
    let b (j : Fin k) := if j = i then ε/3 else 0
    let z (j : Fin k) := 1*d j + b j
    have hb (j) : 0 ≤ b j := by unfold b; split <;> linarith
    have hz (j) : 0 < z j := by simpa [z] using add_pos_of_pos_of_nonneg (hd j) (hb j)
    have hy := Game.Limit.added (z:=z) (r:=1) zero_lt_one hf q hb (fun _ => rfl)
    have hu (j) (ne : j ≠ i) : z j < z i := by
      have hji : d j ≤ largest d := le_sup' d (mem_univ _)
      simp [z,b,ne]
      linarith
    obtain ⟨p,hp⟩ := h V A u v s t z _ ha ht hs hz ((equationOne_iff ht hs).mpr hy) i hu
    obtain ⟨a,ga⟩ := gap p
    have hh := Game.Limit.perturbation (d:=d) (z:=z) (r:=1) (x:=x) p q hb (fun _ => rfl) a
    have sm : ∑ j, b j = ε / 3 := by simp [b]
    have zi : z i = d i + ε / 3 := by simp [z,b]
    rw [one_mul,sm] at hh
    linarith [hp a]
  · intro h V A _ _ _ _ u v s t d x ha ht hs hd hx i hi
    obtain ⟨p,_,hp⟩ := strict h ha hs hd ((equationOne_iff ht hs).mp hx) hi
    exact ⟨p,hp⟩

end Msverify.K3.Lead
