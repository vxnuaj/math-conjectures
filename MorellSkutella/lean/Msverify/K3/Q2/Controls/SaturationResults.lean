/-
Both blues cannot be saturated at both deficient lower-two arcs, even
with unrestricted fractional routing. The original rows have a nearby
fractional repair and eight integral solutions.
-/
import Msverify.K3.Q2.Controls.Conditioning
import Msverify.K3.Q2.Controls.Saturation

namespace Msverify.K3.Q2.Controls.Saturation

open JointFractional Crossing LowLowerSlack

def paths : Fin 3 → Mixture Arc :=
  ![[(63,[0,3]), (63,[1,6,7]), (54,[0,2,6,7])],
    [(80,[0,4]), (80,[1,6,8])],
    [(16,[0,5]), (16,[1,6,9]), (68,[0,2,6,9])]]

theorem original : Original sample 20 paths := by constructor <;> decide +kernel

noncomputable def nstar (a : Arc) :=
  sound.X.normalized 0 a + sound.X.normalized 1 a + sound.X.normalized 2 a

def deficient (a : Arc) := nstar a < (sound.X.undiscountedLower a : ℝ)

theorem nstar_eq (a : Arc) : nstar a = (sample.normalized a : ℝ) / 100 := by
  unfold nstar Selectors.Sample.normalized
  simp_rw [sound.normalized_eq, show sample.D = 100 by decide +kernel]
  push_cast
  ring

theorem deficits (a : Arc) : deficient a ↔ a = 0 ∨ a = 6 := by
  have hd : ∀ e, sample.normalized e < sample.rules.lower e * 100 ↔ e = 0 ∨ e = 6 :=
    by decide +kernel
  rw [deficient, nstar_eq, sound.lower_eq, div_lt_iff₀ (by norm_num : (0:ℝ) < 100)]
  exact_mod_cast hd a

theorem strict :
    (∀ a, sound.X.Thin a → nstar a < 1) ∧
    (∀ a, sound.X.Mid a → sound.X.normalized 0 a + sound.X.normalized 1 a < 1) :=
  ⟨graph_thin_strict_total _ sound.m_one sound.q_one,
    fun a ha => graph_below_d2_strict_blue _ sound.q_one a ha.2⟩

theorem gate (a : Arc) (ha : deficient a) :
    sound.X.normalized 0 a = 13 / 20 ∧ sound.X.normalized 1 a = 1 / 2 ∧
    sound.X.normalized 2 a = 21 / 25 ∧ nstar a = 199 / 100 ∧
    sound.X.aggregate a = 281 / 20 ∧ sound.X.roundedAggregate a = 199 / 20 ∧
    sound.X.lowerWindow a = 1 / 10 ∧ sound.X.undiscountedLower a = 2 := by
  have hraw : ∀ e : Arc, e = 0 ∨ e = 6 → sample.u 0 e = 65 ∧ sample.u 1 e = 50 ∧
      sample.u 2 e = 84 ∧ sample.normalized e = 199 ∧ sample.original e = 1405 ∧
      sample.rules.lower e = 2 := by decide +kernel
  obtain ⟨hu,hv,hw,hn,hb,hl⟩ := hraw a ((deficits a).mp ha)
  have hr : sound.K.rho1 = 4 := by
    rw [K3Instance.rho1, K3Instance.e1, sound.q_one, sound.e2_eq]
    change ((9 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) * ((5 : ℤ) : ℝ) = 4
    norm_num
  have hh := sound.X.rounded_add_lower_eq_max_of_q_one sound.q_one a
  simp only [nstar_eq, sound.normalized_eq, sound.aggregate_eq, sound.rounded_eq,
    sound.lower_eq, hr, hu,hv,hw,hn,hb,hl, show sample.D = 100 by decide +kernel,
    show sample.d 2 = 5 by decide +kernel] at hh ⊢
  norm_num [max_def] at hh ⊢
  linarith

theorem asymmetric (a : Arc) (ha : deficient a) :
    1 < sound.X.normalized 0 a + sound.X.normalized 1 a ∧
    5 * ((sound.X.undiscountedLower a : ℝ) - nstar a) <
      3 * sound.X.normalized 1 a - 4 * (1 - sound.X.normalized 0 a) := by
  obtain ⟨hu,hv,_,hn,_,_,_,hl⟩ := gate a ha
  rw [hu,hv,hl,hn]
  norm_num

theorem middle :
    sound.X.Mid 2 ∧ sound.X.aggregate 2 = 61 / 10 ∧
    sound.X.normalized 0 2 + sound.X.normalized 1 2 = 3 / 10 ∧
    sound.X.undiscountedLower 1 = 1 ∧ nstar 1 = 101 / 100 := by
  rw [sound.mid_eq, sound.aggregate_eq, sound.normalized_eq, sound.normalized_eq,
    sound.lower_eq, nstar_eq, show sample.D = 100 by decide +kernel,
    show sample.u 0 2 = 30 by decide +kernel, show sample.u 1 2 = 0 by decide +kernel,
    show sample.original 2 = 610 by decide +kernel,
    show sample.normalized 1 = 101 by decide +kernel]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Rules.M
    decide +kernel
  · norm_num
  · norm_num
  · decide +kernel
  · norm_num

/-- Conservation at vertices zero and two gives this exact identity
for every real unit of any label. -/
theorem connector (i : Fin 3) (y : Arc → ℝ)
    (h : RealSTFlow sample.tail sample.head sample.s (sample.t i) 1 y) :
    y 2 = y 0 + y 6 - 1 := by
  have hs := h.2 0
  have hv := h.2 2
  have hout : ∀ v : Vertex, v = 0 ∨ v = 2 →
      (Finset.univ.filter fun a => sample.tail a = v) = if v = 0 then {0,1} else {6} :=
    by decide +kernel
  have hin : ∀ v : Vertex, v = 0 ∨ v = 2 →
      (Finset.univ.filter fun a => sample.head a = v) = if v = 0 then ∅ else {1,2} :=
    by decide +kernel
  have h0 : (0 : Vertex) ≠ sample.t i := (sound.ne i).symm
  have h2 : (2 : Vertex) ≠ sample.t i := (show ∀ j, (2 : Vertex) ≠ sample.t j by decide +kernel) i
  rw [div, hout _ (Or.inl rfl), hin _ (Or.inl rfl)] at hs
  rw [div, hout _ (Or.inr rfl), hin _ (Or.inr rfl)] at hv
  simp [realEndpointBalance, show sample.s = 0 from rfl, h0, h2] at hs hv
  linarith

def saturated (y : Fin 3 → Arc → ℝ) := ∀ a, deficient a → y 0 a = 1 ∧ y 1 a = 1

theorem obstruction :
    ¬ ∃ y, Feasible sample.tail sample.head sample.s sample.t
      sound.X.Thin sound.X.Mid sound.X.undiscountedLower y ∧ saturated y := by
  rintro ⟨y, hy, hs⟩
  obtain ⟨hu, hv⟩ := hs 0 ((deficits 0).mpr (Or.inl rfl))
  obtain ⟨hw, hz⟩ := hs 6 ((deficits 6).mpr (Or.inr rfl))
  have hh := hy.mid 2 middle.1
  rw [connector 0 _ (hy.unit 0), connector 1 _ (hy.unit 1), hu,hv,hw,hz] at hh
  norm_num at hh

abbrev Good (p : Routing sample.tail sample.head sample.s sample.t) :=
  PathFeasible sample.tail sample.head sample.s sample.t
    sample.rules.T sample.rules.M sample.rules.lower p

def both (p : Routing sample.tail sample.head sample.s sample.t) (a : Arc) : Prop :=
  (p 0).flow a = 1 ∧ (p 1).flow a = 1

def testBoth (l : Triple Arc) (a : Arc) : Bool :=
  decide (bit l.1 a = 1 ∧ bit l.2.1 a = 1)

private theorem conditioned_count (g : List Arc) :
    Nat.card {p // Good p ∧ ∀ a ∈ g, both p a} =
      ((accepted sample).filter fun l => g.all (testBoth l)).length := by
  let ls := (accepted sample).filter fun l => g.all (testBoth l)
  have ev (p : Routing sample.tail sample.head sample.s sample.t) :
      encode p ∈ ls ↔ Good p ∧ ∀ a ∈ g, both p a := by
    rw [List.mem_filter, accepted, List.mem_filter,
      (Rules.good_iff (r := sample.rules) sound.covers p)]
    rw [and_iff_right (sound.table.mem_routes p)]
    simp only [List.all_eq_true, testBoth, encode, bit_eq,
      decide_eq_true_eq, both, Good]
  let F : {p // Good p ∧ ∀ a ∈ g, both p a} → {l // l ∈ ls} :=
    fun p => ⟨encode p.val, (ev p.val).mpr p.property⟩
  have hb : Function.Bijective F := by
    refine ⟨fun _ _ he => Subtype.ext (encode_injective (congrArg Subtype.val he)), ?_⟩
    rintro ⟨l, hl⟩
    obtain ⟨p, rfl⟩ := sound.table.decode (List.mem_filter.mp (List.mem_filter.mp hl).1).1
    exact ⟨⟨p, (ev p).mp hl⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective F hb)]
  exact Selectors.card_of_exact _ ls ((sound.table.routes_nodup.filter _).filter _) (fun _ => Iff.rfl)

theorem census :
    Nat.card {p // Good p} = 8 ∧
    Nat.card {p // Good p ∧ ∀ a ∈ ([0] : List Arc), both p a} = 2 ∧
    Nat.card {p // Good p ∧ ∀ a ∈ ([6] : List Arc), both p a} = 4 ∧
    Nat.card {p // Good p ∧ ∀ a ∈ ([0,6] : List Arc), both p a} = 0 := by
  unfold Good
  rw [routing_count sound, conditioned_count, conditioned_count, conditioned_count]
  decide +kernel

theorem q2 : Selectors.Witness sample ([1,6,7], [0,4], [0,2,6,9]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

def repaired : Fin 3 → Mixture Arc :=
  ![[(34,[0,3]), (34,[1,6,7]), (32,[0,2,6,7])],
    [(50,[0,4]), (50,[1,6,8])],
    [(16,[0,5]), (16,[1,6,9]), (68,[0,2,6,9])]]

noncomputable def y := point 100 repaired

theorem repair_exact : Witness sample.tab sample.t sample.rules 100 repaired := by
  constructor <;> decide +kernel

theorem repair : Feasible sample.tail sample.head sample.s sample.t
    sound.X.Thin sound.X.Mid sound.X.undiscountedLower y := by
  rw [sound.thin_eq, sound.mid_eq, sound.lower_eq]
  exact repair_exact.feasible sound.table

theorem fixed (i : Fin 3) (hi : i ≠ 0) : y i = sound.X.normalized i := by
  have hh : ∀ j, j ≠ 0 → ∀ a, mass (repaired j) a = sample.u j a := by decide +kernel
  funext a
  rw [y, point, scaled, hh i hi, sound.normalized_eq, show sample.D = 100 by decide +kernel]
  norm_num

theorem tight (a : Arc) (ha : deficient a ∨ a = 1) :
    y 0 a + y 1 a + y 2 a = (sound.X.undiscountedLower a : ℝ) := by
  rw [deficits] at ha
  have hh : ∀ e, (e = 0 ∨ e = 6) ∨ e = 1 → total repaired e = sample.rules.lower e * 100 :=
    by decide +kernel
  unfold y
  rw [point_total, hh a ha, sound.lower_eq]
  norm_num

end Msverify.K3.Q2.Controls.Saturation
