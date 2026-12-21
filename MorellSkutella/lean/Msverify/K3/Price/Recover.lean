/- Recover a reduced receipt by scaling the largest commodity and
   solving a tied instance. See Recover.md. -/
import Msverify.K3.Price.Gate
import Msverify.K3.Price.Counts
import Msverify.K3.Independent.StrictLead

namespace Msverify.K3.Price
open Finset C1 Lead

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ}
  {D b w r δ : ℝ} {d : Fin 3 → ℝ} {i : Fin 3}

def Recover (u v : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (D : ℝ) : Prop :=
  ∃ p : Routing u v s t, (∀ j, Omit.Supported x (p j)) ∧
    ∀ e, |routingLoad u v d p e - x e| ≤ D

/-- Sufficient open part for a loss strictly below a fraction r.
    For r = 1/2 there are no such instances. -/
def Corner (r : ℝ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin 3 → V) (x : A → ℝ) (D b w : ℝ),
    IsRankedDAG u v → Function.Injective t → (∀ j, t j ≠ s) →
    0 < w → D < 2*b → w+b < D → D-w < r*D →
    FractionalMultiflow u v s t ![D,w,b] x → Recover u v s t ![D,D,b] x D

theorem half_corner : Corner (1/2) := by
  intro V A fv fa ev ea u v s t x D b w _ _ _ _ a c l
  linarith

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem Recover.back (σ : Equiv.Perm (Fin 3))
    (h : Recover u v s (t ∘ σ) (d ∘ σ) x D) : Recover u v s t d x D := by
  obtain ⟨q,supp,err⟩ := h
  let P := fun j => DirectedPath u v s (t j)
  let p : Routing u v s t := Equiv.piCongrLeft P σ q
  have ep (j) : p (σ j) = q j := Equiv.piCongrLeft_apply_apply P σ q j
  refine ⟨p,fun j => ?_,fun e => ?_⟩
  · obtain ⟨j,rfl⟩ := σ.surjective j
    rw [ep]
    exact supp j
  have eq : routingLoad u v d p e = routingLoad u v (d ∘ σ) q e := by
    unfold routingLoad
    rw [← Equiv.sum_comp σ (fun j => d j * ((p j).flow e : ℝ))]
    exact sum_congr rfl fun j _ => by rw [ep]; rfl
  rw [eq]
  exact err e

omit [Fintype V] [DecidableEq A] in
theorem perm (σ : Equiv.Perm (Fin 3)) (hx : FractionalMultiflow u v s t d x) :
    FractionalMultiflow u v s (t ∘ σ) (d ∘ σ) x :=
  ⟨hx.1,fun z => by rw [hx.2,permute_balance]⟩

theorem heavy (extra : Corner r) (dag : IsRankedDAG u v)
    (inj : Function.Injective t) (nt : ∀ j, t j ≠ s)
    (hb : 0 < b) (hd : b ≤ D) (hw : 0 < w) (le : w ≤ D) (loss : D-w < r*D)
    (hx : FractionalMultiflow u v s t ![D,w,b] x) : Recover u v s t ![D,D,b] x D := by
  by_cases h : D ≤ w+b
  · exact gate dag nt hb hd hw le h hx
  by_cases k : 2*b ≤ D
  · obtain ⟨p,hp,err⟩ := small dag nt hb hw k (le_of_not_ge h) hx
    exact ⟨p,hp,fun e => (err e).le⟩
  exact extra V A u v s t x D b w dag inj nt hw (lt_of_not_ge k) (lt_of_not_ge h) loss hx

theorem tied (extra : Corner r) (dag : IsRankedDAG u v)
    (inj : Function.Injective t) (nt : ∀ j, t j ≠ s)
    (hb : 0 < b) (hd : b ≤ D) (nn : 0 ≤ δ) (lt : δ < (![D,D,b] : Fin 3 → ℝ) i)
    (loss : δ < r * (![D,D,b] : Fin 3 → ℝ) i)
    (hx : FractionalMultiflow u v s t (lower ![D,D,b] i δ) x) :
    Recover u v s t ![D,D,b] x D := by
  fin_cases i
  · change δ < D at lt
    change δ < r*D at loss
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have e : (![D,D,b] : Fin 3 → ℝ) ∘ σ = ![D,D,b] := by
      ext j; fin_cases j <;> rfl
    have e' : lower ![D,D,b] 0 δ ∘ σ = ![D,D-δ,b] := by
      ext j; fin_cases j <;> simp +decide [σ,lower,Equiv.swap_apply_def]
    change FractionalMultiflow u v s t (lower ![D,D,b] 0 δ) x at hx
    have h := perm σ hx
    rw [e'] at h
    apply Recover.back σ
    rw [e]
    exact heavy extra dag (inj.comp σ.injective) (fun j => nt (σ j)) hb hd
      (sub_pos.mpr lt) (sub_le_self _ nn) (by linarith) h
  · change δ < D at lt
    change δ < r*D at loss
    have e : lower ![D,D,b] 1 δ = ![D,D-δ,b] := by
      ext j; fin_cases j <;> simp +decide [lower]
    change FractionalMultiflow u v s t (lower ![D,D,b] 1 δ) x at hx
    rw [e] at hx
    exact heavy extra dag inj nt hb hd (sub_pos.mpr lt) (sub_le_self _ nn) (by linarith) hx
  change δ < b at lt
  have e : lower ![D,D,b] 2 δ = Amplify.weights D (b-δ) := by
    ext j; fin_cases j <;> simp +decide [lower,Amplify.weights]
  change FractionalMultiflow u v s t (lower ![D,D,b] 2 δ) x at hx
  rw [e] at hx
  obtain ⟨p,hp⟩ := Amplify.downward (hb.trans_le hd) (sub_pos.mpr lt) (sub_le_self b nn)
    (LightPrice.supported LastEvent.three hb hd) V A u v s t x dag inj nt hx
  refine ⟨p,fun j a ha => ?_,fun a => (hp a).1⟩
  apply lt_of_le_of_ne (hx.1 a)
  intro hz
  have pos (k : Fin 3) : 0 < Amplify.weights D b k := by
    fin_cases k <;> simp [Amplify.weights] <;> linarith
  have bound : Amplify.weights D b j * ((p j).flow a : ℝ) ≤
      routingLoad u v (Amplify.weights D b) p a := by
    apply single_le_sum (s := univ) _ (mem_univ j)
    intro k _
    exact mul_nonneg (pos k).le (by exact_mod_cast (p k).flow_nonneg a)
  rw [ha,Int.cast_one,mul_one,(hp a).2.2 rfl hz.symm] at bound
  exact (pos j).not_ge bound

theorem scaled (extra : Corner r) (dag : IsRankedDAG u v)
    (inj : Function.Injective t) (nt : ∀ j, t j ≠ s)
    (hb : 0 < b) (hd : b ≤ D) (hw : D ≤ w)
    (nn : 0 ≤ δ) (lt : δ < (![w,D,b] : Fin 3 → ℝ) i)
    (loss : δ < r * (![w,D,b] : Fin 3 → ℝ) i)
    (hx : FractionalMultiflow u v s t (lower ![w,D,b] i δ) x) :
    Recover u v s t ![w,D,b] x w := by
  have hD := hb.trans_le hd
  have hW := hD.trans_le hw
  let a := D/w
  have ha : 0 < a := by unfold a; positivity
  have he : a*w = D := div_mul_cancel₀ D hW.ne'
  have le : a ≤ 1 := (div_le_one hW).mpr hw
  let ε := if i = 0 then a*δ else δ
  have low : 0 ≤ ε := by unfold ε; split <;> positivity
  have up : ε < (![D,D,b] : Fin 3 → ℝ) i ∧ ε < r * (![D,D,b] : Fin 3 → ℝ) i := by
    by_cases hi : i = 0
    · subst i
      simp only [ε,ite_true,Matrix.cons_val_zero] at *
      constructor <;> nlinarith [mul_lt_mul_of_pos_left lt ha,mul_lt_mul_of_pos_left loss ha,
        congrArg (r * ·) he]
    have same : (![w,D,b] : Fin 3 → ℝ) i = ![D,D,b] i := by
      fin_cases i <;> simp +decide at hi ⊢
    rw [same] at lt loss
    simpa [ε,hi] using And.intro lt loss
  let f := lower ![w,D,b] i δ
  have ok (j : Fin 3) : 0 ≤ f j := by
    by_cases eq : j=i
    · subst j
      simpa [f,lower] using sub_nonneg.mpr lt.le
    have good : 0 < (![w,D,b] : Fin 3 → ℝ) j := by
      fin_cases j <;> simp <;> positivity
    simpa [f,lower,eq] using good.le
  obtain ⟨g,hg,hg'⟩ := hx.exists_pathDecomposition u v dag nt ok
  have base j : RealSTFlow u v s (t j) (f j) (g j) := (hg j).realSTFlow u v
  have bound (e : A) : g 0 e ≤ w := by
    refine max_entry (s:=s) hW.le (base 0).1 (fun z => ?_) dag e
    have top : f 0 ≤ w := by simp [f,lower]; split <;> linarith
    have h0 := ok 0
    rw [(base 0).2]
    unfold realEndpointBalance
    simp only [@eq_comm V s z]
    split_ifs <;> linarith
  let q (j : Fin 3) := if j = 0 then a else 1
  let y (e) := ∑ j, q j * g j e
  have red : FractionalMultiflow u v s t (lower ![D,D,b] i ε) y := by
    apply realSTFlow_sum u v (flow := fun j e => q j * g j e)
    intro j
    have eq : q j * f j = lower ![D,D,b] i ε j := by
      by_cases h : i=0
      · subst i
        fin_cases j <;> simp +decide [q,f,lower,ε,mul_sub,he]
      have eq : 0 ≠ i := Ne.symm h
      fin_cases j <;> simp [q,f,lower,ε,h,eq,he]
    rw [← eq]
    exact (base j).scale u v (show 0 ≤ q j by unfold q; split <;> positivity)
  have dif (e) : 0 ≤ x e - y e ∧ x e - y e ≤ w-D := by
    have eq : x e - y e = (1-a)*g 0 e := by
      rw [← hg' e]
      simp +decide [y,q,Fin.sum_univ_three]; ring
    rw [eq]
    exact ⟨mul_nonneg (sub_nonneg.mpr le) ((base 0).1 e),
      (mul_le_mul_of_nonneg_left (bound e) (sub_nonneg.mpr le)).trans_eq (by rw [sub_mul,one_mul,he])⟩
  obtain ⟨p,supp,err⟩ := tied extra dag inj nt hb hd low up.1 up.2 red
  refine ⟨p,fun j e h => (supp j e h).trans_le (sub_nonneg.mp (dif e).1),fun e => ?_⟩
  have delta : routingLoad u v ![w,D,b] p e - routingLoad u v ![D,D,b] p e =
      (w-D) * ((p 0).flow e : ℝ) := by simp [routingLoad,Fin.sum_univ_three]; ring
  have h₁ := abs_le.mp (err e)
  have h₂ := dif e
  rw [abs_le]
  rcases (p 0).flow_eq_zero_or_one e with h|h <;> simp [h] at delta <;>
    constructor <;> linarith

theorem recover (extra : Corner r) (dag : IsRankedDAG u v)
    (inj : Function.Injective t) (nt : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (nn : 0 ≤ δ) (lt : δ < d i) (loss : δ < r*d i)
    (hx : FractionalMultiflow u v s t (lower d i δ) x) : Recover u v s t d x (largest d) := by
  obtain ⟨σ,hs⟩ := exists_sort d
  have eq : d ∘ σ = ![d (σ 0),d (σ 1),d (σ 2)] := by ext j; fin_cases j <;> rfl
  have split : lower d i δ ∘ σ = lower (d ∘ σ) (σ.symm i) δ := by
    ext j
    simp [lower,σ.apply_eq_iff_eq_symm_apply]
  have h := perm σ hx
  rw [split,eq] at h
  apply Recover.back σ
  rw [sorted_maximum hs,eq]
  apply scaled extra dag (inj.comp σ.injective) (fun j => nt (σ j))
    (hd (σ 2)) (hs (by decide : (1 : Fin 3) ≤ 2)) (hs (by decide : (0 : Fin 3) ≤ 1)) nn _ _ h
  · simpa [← eq] using lt
  simpa [← eq] using loss

end Msverify.K3.Price
