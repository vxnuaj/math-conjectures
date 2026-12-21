import Covering.Single
import Covering.PowerBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The one-hit specialization. First identify L(1) as a product of homomorphic
edge numbers. For unequal vertex sets we also give the numerical coefficient
in the original question, counting only the actual vertices of the union.
-/
open Finset Filter Real Topology
namespace Covers
noncomputable section
open Classical Lower

namespace Product
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

lemma score_one {J X : Type} [Fintype J] [DecidableEq X] (f : J → X) :
    Cap.score 1 f = (univ.image f).card := by
  have h (x) (hx : x ∈ univ.image f) : Cap.term 1 f x = 1 := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    have p : 1 ≤ (Cap.fiber f (f e)).card := card_pos.mpr ⟨e,Cap.mem_fiber.mpr rfl⟩
    rw [Cap.term,one_mul,min_eq_right (by exact_mod_cast p)]
  rw [Cap.score,sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one]

omit [∀ i, Nonempty (E i)] in
theorem L_one (A : ∀ i, E i → Finset W) :
    L A 1 = ∏ i, (homNumber (A i) : ℝ) := by
  have eq (g : I → W → W) :
      tensor A 1 g = ∏ i, ((univ.image (colors A g i)).card:ℝ) := by
    rw [tensor, score_one,tuple_image,Fintype.card_piFinset,Nat.cast_prod]
  apply le_antisymm
  · choose g prop sz using fun i => realizedOnVertices (A i)
    apply ((optimizer A 1).2 g prop).trans
    rw [eq]
    exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ =>
      Nat.cast_le.mpr (sz i)
  rw [L,eq]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ =>
    Nat.cast_le.mpr (hom_bound (A i) W (minimizer A 1 i) ((optimizer A 1).1 i))

theorem one_power {J : Type} [Fintype J] [Nonempty J]
    (G : J → Finset W) (inj : Function.Injective G) {r : ℕ}
    (h : ∀ j, (G j).card = r) (d : ℕ) (hd : 1 ≤ d) :
    let b := Fintype.card J
    let v := Fintype.card W
    let hG := (homNumber G:ℝ)
    let δ := delta (factors G d) (d*r) 1
    1/hG^d ≤ δ ∧ δ ≤ (price b * overhead b r v) * d * log (d+1) / hG^d := by
  intro b v hG δ
  obtain ⟨_,lo,up,up'⟩ :=
    power_bounds G inj h d 1 hd (Nat.le_refl _) (Nat.pow_pos Fintype.card_pos)
  have he : L (factors G d) 1 = hG^d := by simp [L_one,factors,hG]
  have u := up.trans up'
  norm_num only [Nat.cast_one,div_one] at lo u
  rw [he] at lo u
  refine ⟨lo, u.trans_eq ?_⟩
  simp only [b,v,scale,mul_assoc]
end Product

namespace Direct
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
variable (A : ∀ i, E i → Finset W)

def parts (a : W → I) : Prop := ∀ i j, ∀ x ∈ A i j, a x = i

def raw (e : ∀ i, E i) := ∑ i, (A i (e i)).val

def unions := univ.image fun e => (raw A e).toFinset

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] in
lemma raw_valid {a : W → I} (ha : parts A a) (e : ∀ i, E i) :
    (raw A e).Nodup := by
  suffices ∀ S : Finset I, (∑ i ∈ S, (A i (e i)).val).Nodup from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,Multiset.nodup_add]
    refine ⟨(A i _).nodup,ih,Multiset.disjoint_left.mpr ?_⟩
    intro x hx ht
    obtain ⟨j,hj,hx'⟩ := Multiset.mem_sum.mp ht
    have eq := (ha j _ x hx').symm.trans (ha i _ x hx)
    exact hi (eq ▸ hj)

omit [Fintype W] [DecidableEq W] [DecidableEq I] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] in
lemma raw_card {r : I → ℕ} (hr : ∀ i j, (A i j).card = r i) (e : ∀ i, E i) :
    (raw A e).card = ∑ i, r i := by
  rw [raw,Multiset.card_sum]
  exact sum_congr rfl fun i _ => hr i _

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma unions_uniform {r : I → ℕ} (hr : ∀ i j, (A i j).card = r i)
    {a : W → I} (ha : parts A a) :
    ∀ x ∈ unions A, x.card = ∑ i, r i := by
  intro x hx
  obtain ⟨e,_,rfl⟩ := mem_image.mp hx
  exact (Multiset.toFinset_card_of_nodup (raw_valid A ha e)).trans (raw_card A hr e)

omit [Fintype W] in
lemma unions_nonempty : (unions A).Nonempty := univ_nonempty.image _

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma proper_image {a : W → I} (ha : parts A a) :
    ∃ f : W → W, (∀ x ∈ unions A, (x.val.map f).Nodup) ∧
      numerator (unions A) f 1 ≤ ∏ i, homNumber (A i) := by
  choose g hg hsz using fun i => realizedOnVertices (A i)
  let F := fun w => (a w,g (a w) w)
  let f (w) := Classical.choose (show ∃ y, F y = F w from ⟨w,rfl⟩)
  have lift (w) : F (f w) = F w :=
    Classical.choose_spec (show ∃ y, F y = F w from ⟨w,rfl⟩)
  have hv : Product.valid A g := hg
  have eq (e) : (raw A e).map F = Product.lab A (Product.join g) e := by
    change Multiset.mapAddMonoidHom F (∑ i, (A i (e i)).val) = _
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    apply Multiset.map_congr rfl
    intro w hw
    simp [F,Product.join,ha i _ _ hw]
  have vv (e) : (raw A e).toFinset.val = raw A e :=
    Multiset.dedup_eq_self.mpr (raw_valid A ha e)
  refine ⟨f,?_,?_⟩
  · intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    have eF : F ∘ f = F := funext lift
    apply Multiset.Nodup.of_map F
    rw [Multiset.map_map,eF,vv,eq]
    exact Product.joined A g hv e
  let decode (c : I × W) := if h : ∃ y, F y = c then some (Classical.choose h) else none
  have decode_eq (w) : decode (F w) = some (f w) := by
    unfold decode
    rw [dif_pos (show ∃ y, F y = F w from ⟨w,rfl⟩)]
  have size : (labels (unions A) f).card ≤ ∏ i, homNumber (A i) := by
    rw [← card_image_of_injective _ (Multiset.map_injective (Option.some_injective W))]
    let D := univ.image (Product.lab A (Product.join g))
    have sub : (labels (unions A) f).image (Multiset.map some) ⊆
        D.image (Multiset.map decode) := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      obtain ⟨e,_,rfl⟩ := mem_image.mp hc
      refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ e),?_⟩
      rw [← eq,Multiset.map_map,Multiset.map_map,vv]
      exact Multiset.map_congr rfl fun w _ => decode_eq w
    apply ((card_le_card sub).trans card_image_le).trans
    have ht : (D.card:ℝ) = ((univ.image (Product.tuple A g)).card:ℝ) := by
      simp only [D,← Product.score_one]
      exact Cap.score_congr _ (Product.join_eq_iff A g hv)
    rw [Product.tuple_image,Fintype.card_piFinset] at ht
    exact (Nat.cast_injective (R := ℝ) ht).le.trans (prod_le_prod (fun _ _ => Nat.zero_le _)
      fun i _ => hsz i)
  apply le_trans _ size
  simpa [numerator] using sum_le_sum (s := labels (unions A) f)
    (fun e _ => show cap (unions A) f 1 e ≤ 1 from min_le_left _ _)

lemma log_coefficient : 10/9 ≤ exp (1/2)* log 2 := by
  have eq : exp (1/2) ^ 2 = exp 1 := by rw [sq,← exp_add]; norm_num
  have e : (1.64:ℝ) ≤ exp (1/2) := by
    nlinarith [exp_one_gt_d9,exp_pos (1/2)]
  nlinarith [log_two_gt_d9]

def coeff (v m : ℕ) : ℝ := 2*exp (1/2)*(v*log m+log 2)

lemma coeff_ge {m : ℕ} (v : ℕ) (hm : 2 ≤ m) : 1 ≤ coeff v m := by
  have h : (0:ℝ) ≤ log m := log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  unfold coeff
  linarith [log_coefficient, mul_nonneg (exp_pos (1/2)).le (mul_nonneg (Nat.cast_nonneg v) h)]

lemma coeff_log {m v : ℕ} (hm : 16 ≤ m) (hv : 2 ≤ v) :
    (((m^v).log2 + 2 : ℕ):ℝ) * 2 ≤ coeff v m := by
  have hpos : 0 < m := by omega
  have hP : 0 < m^v := Nat.pow_pos hpos
  have hLL : 8 ≤ (m^v).log2 := (Nat.le_log2 hP.ne').mpr
    ((Nat.pow_le_pow_left hm 2).trans (Nat.pow_le_pow_right hpos hv))
  have logle := log_le_log (by positivity : (0:ℝ)<2^(m^v).log2)
    (show (2:ℝ)^(m^v).log2 ≤ (m:ℝ)^v by exact_mod_cast Nat.log2_self_le hP.ne')
  rw [log_pow, log_pow] at logle
  have hL : (8:ℝ) ≤ (m^v).log2 := by exact_mod_cast hLL
  have h1 := mul_le_mul_of_nonneg_left logle (exp_pos (1/2)).le
  have h2 := mul_le_mul_of_nonneg_left log_coefficient (Nat.cast_nonneg (α := ℝ) (m^v).log2)
  unfold coeff
  push_cast
  linarith [log_coefficient]

omit [Fintype W] in
lemma hom_single {J : Type} [Fintype J] [Nonempty J] (G : J → Finset W)
    (h : ∀ j, (G j).card = 1) : homNumber G = 1 := by
  have e (j) : (G j).val.map (fun _ => ()) = {()} := by
    obtain ⟨x,hx⟩ := card_eq_one.mp (h j)
    simp [hx]
  apply Nat.le_antisymm _ (hom_pos G)
  have u := hom_bound G Unit (fun _ => ()) (fun j => by rw [e]; simp)
  apply u.trans
  exact card_le_one.mpr fun _ h1 _ h2 => by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h1
    obtain ⟨k,_,rfl⟩ := mem_image.mp h2
    rw [e,e]

omit [Fintype W] [DecidableEq I] in
lemma total_rank {r : I → ℕ} (hr : ∀ i j, (A i j).card = r i) (hr' : ∀ i, 0 < r i)
    (h : (∏ i, homNumber (A i)) ≠ 1) :
    2 ≤ ∑ i, r i := by
  by_contra! small
  exact h (prod_eq_one fun i hi => hom_single (A i) (fun j => by
    rw [hr]
    have := single_le_sum (f := r) (fun i _ => Nat.zero_le _) hi
    have := hr' i
    omega))

theorem mixed_bound {r : I → ℕ} (hr : ∀ i j, (A i j).card = r i) (hr' : ∀ i, 0 < r i)
    {a : W → I} (ha : parts A a) {b : ℕ} (hb : ∀ i, homNumber (A i) ≤ b) :
    let H := ((∏ i, homNumber (A i) : ℕ):ℝ)
    let R := ∑ i, r i
    let m := max 2 (b^2*R^2)
    let δ := density (unions A) R 1
    Tendsto (ratio (unions A) R 1) atTop (𝓝 δ) ∧
    1/H ≤ δ ∧ δ ≤ coeff (Fintype.card W) m / H := by
  intro H R m δ
  have nonempty : 1 ≤ (unions A).card := card_pos.mpr (unions_nonempty A)
  have uni := unions_uniform A hr ha
  have hH : 0 < H := by
    exact Nat.cast_pos.mpr (prod_pos fun i _ => hom_pos (A i))
  refine ⟨density_limit _ _ _ uni nonempty,?_,?_⟩
  · obtain ⟨f,hf,le⟩ := proper_image A ha
    rw [div_le_iff₀ hH,mul_comm]
    have lower := density_capped _ _ _ uni nonempty f hf
    rw [Nat.cast_one] at lower
    exact lower.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (density_nonneg _ _ _))
  by_cases h : (∏ i, homNumber (A i)) = 1
  · have one : H = 1 := by unfold H; rw [h,Nat.cast_one]
    rw [one,div_one]
    exact (density_one _ _ _).trans (coeff_ge _ (le_max_left _ _))
  have bpos : 2 ≤ b := by
    by_contra! h1
    exact h (prod_eq_one fun i _ => by have := hb i; have := hom_pos (A i); omega)
  have Rpos : 2 ≤ R := total_rank A hr hr' h
  have mpos : 16 ≤ m :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left bpos 2)
      (Nat.pow_le_pow_left Rpos 2)).trans (le_max_right _ _)
  have vpos : 2 ≤ Fintype.card W := by
    obtain ⟨x,hx⟩ := unions_nonempty A
    exact Rpos.trans ((uni x hx).symm.le.trans (card_le_univ _))
  let k := (m^Fintype.card W).log2+1
  have hm : 0 < m := by omega
  have hkp : m^Fintype.card W ≤ 2^k :=
    ((Nat.log2_lt (Nat.pow_pos hm).ne').mp (show (m^Fintype.card W).log2 < k by
      exact Nat.lt_succ_self _)).le
  apply ciSup_le
  intro n
  let T := complete (Fin n) R
  have hT : ∀ x ∈ T, x.Nodup ∧ b^2*x.card^2 ≤ m := by
    intro x hx
    obtain ⟨hd,hr⟩ := in_complete.mp hx
    exact ⟨hd,by rw [hr]; exact le_max_right _ _⟩
  obtain ⟨S,sub,cost,hit⟩ := mixed (E := E) (fun i j => (A i j).val)
    (fun i => homNumber (A i)) (fun i => hom_pos (A i)) (fun i => hom_bound (A i))
    T (b^2) m k (by exact Nat.pow_pos (by omega))
    (fun i => (hb i).trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)))
    (fun i j _ => by rw [sq]; exact Nat.mul_le_mul (hb i) (hb j)) hT hm hkp
  have hh : covers (unions A) 1 S := by
    intro g
    have e (i) : (raw A i).toFinset.val = raw A i := Multiset.dedup_eq_self.mpr (raw_valid A ha i)
    obtain ⟨i,hi⟩ := hit g (fun i => in_complete.mpr ⟨
      Multiset.Nodup.map g.injective (raw_valid A ha i),
      by rw [Multiset.card_map]; exact raw_card A hr i⟩)
    refine card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),?_⟩⟩
    rw [e]
    exact hi
  have opt_le := min_opt _ _ _ _ sub hh
  have u : H*(opt (unions A) R 1 n).card ≤ (((k+1:ℕ):ℝ)*2)*T.card := by
    unfold H
    exact_mod_cast (Nat.mul_le_mul_left _ opt_le).trans cost
  have sz : T.card = n.choose R := by simp [T,complete_card]
  rw [sz] at u
  by_cases hcn : n.choose R = 0
  · rw [ratio,hcn,Nat.cast_zero,div_zero]
    exact div_nonneg (zero_le_one.trans (coeff_ge _ (by omega))) hH.le
  rw [ratio,div_le_div_iff₀ (by positivity) hH,mul_comm _ H]
  exact u.trans (mul_le_mul_of_nonneg_right (coeff_log mpos vpos) (Nat.cast_nonneg _))
