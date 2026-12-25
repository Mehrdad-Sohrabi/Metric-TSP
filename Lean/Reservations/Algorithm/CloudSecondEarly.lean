import CloudSecondEarlyMenu
import CloudSecondMeanMask
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}

def beforeTest (D : System I J A) (j : J) (a : A) : Test J A :=
  if D.Below (D.ht j) a then .span a else .bit j

theorem before_iff {j : J} {a : A} {x y : Outcome J A}
    (he : C.read x (beforeTest D j a) = C.read y (beforeTest D j a)) :
    a ∈ D.LR (C.rule x) x.x x.s (D.ht j) ↔ a ∈ D.LR (C.rule y) y.x y.s (D.ht j) := by
  by_cases hb : D.Below (D.ht j) a
  · rw [Bool.eq_iff_iff] at he
    simp only [beforeTest,ite_eq_left hb,Source.read,decide_eq_true_eq,Source.inSpan,FallsR,
      D.stableR _ _ _ hb (D.bound j).le] at he
    exact he
  exact iff_of_false (fun h => hb (D.lowerR _ _ _ h)) (fun h => hb (D.lowerR _ _ _ h))

theorem Knows.pin_early (C : Source D) (_g : D.Regular) (j : J) {a : A}
    (ht : D.Top (D.ht j) a) (hs : Short D 64 a) :
    Knows C (D.ht j) 256 (fun z => ind (C.inSpan z a)) := by
  obtain ⟨U,hU,sU,mU⟩ := common_menu C j
  obtain ⟨V,hV,sV,mV⟩ := witness_menu C j
  obtain ⟨W,hW,sW,mW⟩ := opp_menu C j true
  obtain ⟨Z,hZ,sZ,mZ⟩ := opp_menu C j false
  let L := [D.mark j,a + D.value j true,a + D.value j false] ++ U ++ V ++ W ++ Z
  have hL : ∀ v ∈ L, Short D widthLimit v := by
    intro v hv
    simp only [L,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with (((((rfl|rfl|rfl)|h)|h)|h)|h)
    · exact (Short.mark D j).mono (by decide)
    · exact (hs.add (Short.value D j _)).mono (by decide)
    · exact (hs.add (Short.value D j _)).mono (by decide)
    · exact (sU _ h).mono (by decide)
    · exact (sV _ h).mono (by decide)
    · exact (sW _ h).mono (by decide)
    exact (sZ _ h).mono (by decide)
  refine ⟨[.mask (D.mark j),.bit j,.extra j true,.extra j false] ++ L.map (beforeTest D j),
    by simp [L];omega,?_,?_⟩
  · intro t ht'
    rcases List.mem_append.mp ht' with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact (Short.mark D j).mono (by decide)
      all_goals trivial
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    unfold beforeTest
    split
    · exact ⟨hL _ hv,by assumption⟩
    trivial
  intro x y h
  have hx : x.x (D.mark j) = y.x (D.mark j) := by
    have e := h (.mask (D.mark j)) (by simp)
    simp only [Source.read] at e
    rcases binary (x.x (D.mark j)) with a|a <;> rcases binary (y.x (D.mark j)) with b|b <;>
      simp [a,b] at e ⊢
  have hc : x.s j = y.s j := h (.bit j) (by simp)
  have hw (d : Bool) : TrialWords.includeExtra x.ω j d ↔ TrialWords.includeExtra y.ω j d := by
    have e := h (.extra j d) (by cases d <;> simp)
    rw [Bool.eq_iff_iff] at e
    simpa only [Source.read,decide_eq_true_eq] using e
  have pre (v : A) (hv : v ∈ L) :
      v ∈ D.LR (C.rule x) x.x x.s (D.ht j) ↔ v ∈ D.LR (C.rule y) y.x y.s (D.ht j) :=
    before_iff (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩)))
  have rule (d : Bool) :
      C.rule x j d (D.runR (C.rule x) x.x x.s (D.ht j)) ↔
      C.rule y j d (D.runR (C.rule y) y.x y.s (D.ht j)) := by
    rw [C.rule_eq _ (hw d)]
    refine and_congr (forall_congr' fun S => forall_congr' fun hS => not_congr ?_)
      (and_congr (forall_congr' fun v => forall_congr' fun hv => not_congr ?_)
        (forall_congr' fun v => forall_congr' fun hv => not_congr ?_))
    · exact forall_congr' fun v => forall_congr' fun hv =>
        pre v (by simp [L,mU S hS v hv])
    · exact pre v (by simp [L,mV y.ω d v hv])
    · change v ∈ C.δ.red j d at hv
      cases d
      · exact pre _ (by simp [L,mZ v hv])
      exact pre _ (by simp [L,mW v hv])
  have pm := pre (D.mark j) (by simp [L])
  have pt (d : Bool) := pre (a + D.value j d) (by cases d <;> simp [L])
  apply congrArg ind
  apply propext
  simp only [Source.inSpan,D.entryR _ _ _ j ht,AllowedR,hx,hc]
  exact and_congr (and_congr Iff.rfl (and_congr (not_congr pm) (rule _))) (pt _)

theorem FairLaw.pin_cap (H : FairLaw C μ) (g : D.Regular) (_hb : ∀ i,D.Below D.n (D.raw i))
    (j : J) {a : A} (ht : D.Top (D.ht j) a) (hs : Short D 64 a)
    {f : Price J A} (hf : Knows C (D.ht j) 1000 f) (hp : ∀ z, 0 ≤ f z)
    (he : ∀ z, f {z with s := Selection.flip j z.s} = f z) :
    2 * μ (fun z => f z * ind (C.inSpan z a)) ≤ μ (fun z => f z * miss (D.mark j) z.x) := by
  rw [H.pair_coin (hf.mul (Knows.pin_early C g j ht hs)) (by decide)]
  apply H.mono
  intro z
  rw [he,← mul_add]
  exact mul_le_mul_of_nonneg_left (D.pair_capR (C.rule z) z.x z.s j ht) (hp z)

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.pin_cap
