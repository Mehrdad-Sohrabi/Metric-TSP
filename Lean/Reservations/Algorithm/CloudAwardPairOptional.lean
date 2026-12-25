import CloudAwardPairCost
import CloudSecondAwardPair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Two distinct mandatory designations, with one optional witness.
The extra test is sampled with its original 5/16 weight. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}
    {j i k l r : J} {b c e : Bool} {d : Option A} {a : A}
    (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))

variable {u v : Bool}

include H g hb

theorem forced_optional (ki : k ≠ i) (hk : D.ht k < D.ht j) (hi : D.ht i < D.ht j)
    (hr : j ≠ r)
    (sep : ∀ l, D.NoComplement j l → D.NoLowerPair j l →
      D.mark k + D.mark i ≠ D.mark l ∧ D.mark k + D.mark i ≠ D.mark j + D.mark l)
    (free : ∀ a, Free D j a → D.mark k ≠ a + D.mark j ∧ D.mark i ≠ a + D.mark j)
    (imp : ∀ z, lost C j b z → (dry D j z ∧ basic D k i c e z) ∨ added D j b r u z) :
    ForcedResult C μ j b := by
  let E := fun z => dry D j z ∧ basic D k i c e z
  let W := added D j b r u
  have jk := D.ht_ne hk
  have ji := D.ht_ne hi
  have total (d) (hd : Good D d) : cost μ d (lost C j b) ≤ cost μ d E + 5/128 :=
    (mono H d imp).trans ((union_le H d E W).trans
      (add_le_add_right (extra_bound H g hb hd hr b u) _))
  have q (a) (ha : Free D j a) :
      5/128 ≤ μ (fun z => miss a z.x * ind (C.inSpan z (D.value j b))) := by
    apply conditioned_slot H g hb ha
    have eq : cost μ none (conditioned a E) ≤ 7/64 := by
      rw [cost_none]
      simp only [conditioned,ind_and]
      have u := D.witness_design_zero C.hh g.complete (ha.short.below hb) ha.nz c e
        ki jk ji (ha.diff _ le_rfl) (ha.diff _ hk.le) (ha.diff _ hi.le) (free _ ha).1 (free _ ha).2
      simpa only [E,miss,ind_and] using positive_design H g hb ha.short j k i c e u
    have hm : cost μ none (conditioned a (lost C j b)) ≤
        cost μ none (conditioned a E) + cost μ none W :=
      (mono H none (G:=fun z => conditioned a E z ∨ W z)
        (fun z h => (imp z h.2).imp_left (fun e => ⟨h.1,e⟩))).trans (union_le H none _ _)
    have hw : cost μ none W ≤ 5/128 := extra_bound H g hb (narrow_none D).good hr b u
    linarith only [hm,eq,hw]
  refine ⟨?_,?_,?_,fun _ hs ha => q _ (Free.zero hs ha),fun _ ha => q _ (Free.at_mark C.hh ha)⟩
  · have base : cost μ none E ≤ 7/32 := basic_cost H g hb c e ki jk ji
    linarith only [total _ (narrow_none D).good,base]
  · intro l _
    have base : cost μ (some (D.mark l)) E ≤ 1/4 := basic_cond H g hb c e ki jk ji l
    linarith only [total _ (narrow_mark D l).good,base]
  intro l hne nc nl
  have base : cost μ (some (D.mark l)) E ≤ 7/32 :=
    basic_sharp H g hb c e ki jk ji hne.symm (sep _ nc nl).1 (sep _ nc nl).2
  linarith only [total _ (narrow_mark D l).good,base]

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.forced_optional
