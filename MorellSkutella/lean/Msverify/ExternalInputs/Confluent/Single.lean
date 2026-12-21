/- Strict lower rounding on the original single-source instance. -/
import Msverify.ExternalInputs.Confluent.Transshipment
import Msverify.Foundations.RealTransshipment
import Msverify.Question
namespace Msverify.Confluent
open DGG
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {f : A → ℝ} {b : V → ℝ} {D : ℝ} {upper : Bool}

variable {I : Type} [Fintype I] {t : I → V} {d : I → ℝ} {s : V}

omit [Fintype V] [DecidableEq A] in
theorem single_supply (h : FractionalMultiflow u v s t d f) (w) :
    supply u v t d f w = if w = s then ∑ i, d i else 0 := by
  rw [supply,h.2]
  unfold multiflowBalance realEndpointBalance Need
  simp only [eq_comm (a := w),Finset.sum_sub_distrib]
  split <;> simp

omit [DecidableEq A] in
theorem single_local {g : I → A → ℝ} (h : FractionalMultiflow u v s t d f)
    (hg : Sol u v t d D f (fun _ => False) upper g)
    (i : I) (w : V) :
    div u v (g i) w + Need t d i w = if w = s then d i else 0 := by
  have hz (z) (hn : z ≠ s) : div u v (g i) z + Need t d i z = 0 := by
    refine le_antisymm ?_ (hg.localSupply i z)
    have he := Finset.single_le_sum (f := fun j => div u v (g j) z + Need t d j z)
      (fun j _ => hg.localSupply j z) (Finset.mem_univ i)
    rwa [hg.split,single_supply h,if_neg hn] at he
  split
  · rename_i he
    subst w
    have hu : ∑ z, (div u v (g i) z + Need t d i z) = d i := by
      rw [Finset.sum_add_distrib,RealTransshipment.sum_div_zero]
      simp [Need]
    rwa [Finset.sum_eq_single_of_mem s (Finset.mem_univ _) (fun z _ => hz z)] at hu
  exact hz _ ‹_›

theorem single (hr : IsRankedDAG u v) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hp : 0 < D) (hD : ∀ i, d i ≤ D)
    (h : FractionalMultiflow u v s t d f) (upper : Bool) :
    ∃ P : Routing u v s t, (∀ a, f a = 0 → routingLoad u v d P a = 0) ∧
      (upper = true → ∀ a, routingLoad u v d P a < f a + D) ∧
      (upper = false → ∀ a, f a - D < routingLoad u v d P a) := by
  classical
  have H : State u v t d D f (fun _ => False) := by
    refine ⟨hd,hD,h.1,?_,by simp,by simp,by simp,by simp⟩
    intro w
    rw [single_supply h]
    split
    · exact Finset.sum_nonneg fun i _ => (hd i).le
    exact le_rfl
  obtain ⟨r,hρ⟩ := hr
  obtain ⟨g,hg⟩ := rounding hρ hp H upper
  have get (i) : ∃ p : DirectedPath u v s (t i), ∀ a, g i a = d i * p.flow a := by
    have he (w) (hn : w ≠ t i) : div u v (g i) w = if w = s then d i else 0 := by
      simpa [Need,Ne.symm hn] using single_local h hg i w
    have hp' (w) (hn : w ≠ t i) : 0 ≤ div u v (g i) w := by
      rw [he _ hn]
      split
      · exact (hd i).le
      exact le_rfl
    obtain ⟨p,hp⟩ := paths ⟨r,hρ⟩ (hg.nonneg i) (hg.confluent i) hp'
    let src : {w // w ≠ t i ∧ 0 < div u v (g i) w} :=
      ⟨s,Ne.symm (ht i),by rw [he _ (Ne.symm (ht i)),if_pos rfl]; exact hd i⟩
    refine ⟨p src, fun a => ?_⟩
    rw [hp,Finset.sum_eq_single_of_mem src (Finset.mem_univ _)]
    · rw [he _ src.property.1,if_pos (show src.val = s from rfl)]
    intro j _ hj
    have hn : j.val ≠ s := fun eq => hj (Subtype.ext eq)
    rw [he _ j.property.1,if_neg hn,zero_mul]
  choose P hP using get
  have eq (a) : routingLoad u v d P a = total g a :=
    Finset.sum_congr rfl fun i _ => (hP i a).symm
  refine ⟨P,fun a ha => ?_,fun hu a => ?_,fun hl a => ?_⟩
  · rw [eq]
    exact Finset.sum_eq_zero fun i _ => hg.zero i a ha
  · rw [eq]; exact hg.above hu a
  rw [eq]; exact hg.below hl a

theorem strict_lower {n : ℕ} [NeZero n] {t : Fin n → V} {d : Fin n → ℝ}
    (hac : C1.Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d f) :
    ∃ P : Routing u v s t, (∀ a, f a = 0 → routingLoad u v d P a = 0) ∧
      ∀ a, f a - C1.largest d < routingLoad u v d P a := by
  obtain ⟨P,hz,_,hl⟩ := single ((C1.ranked_iff_acyclic _ _).mpr hac) ht hd
    (D := C1.largest d) ((hd 0).trans_le (Finset.le_sup' d (Finset.mem_univ 0)))
    (fun i => Finset.le_sup' d (Finset.mem_univ i)) ((C1.equationOne_iff hi ht).mp hx) false
  exact ⟨P,hz,hl rfl⟩

end Msverify.Confluent

