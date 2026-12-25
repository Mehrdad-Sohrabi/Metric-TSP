import CloudAwardPairCost
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Partner witnesses force the top mark, except for the simultaneous
pair of lower designations. Removing the overlap saves another half. -/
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


def lowerPair (D : System I J A) (j i k l : J) (c e : Bool) (z : Outcome J A) :=
  ((three D j k l z ∧ ¬dry D i z) ∧ z.s k = c) ∧ z.s l = e

include H
theorem split_lower (hd : Good D d) (j i : J) (hne : k ≠ l) (c e : Bool) :
    cost μ d (lowerPair D j i k l c e) =
      cost μ d (fun z => three D j k l z ∧ ¬dry D i z) / 2 / 2 := by
  have h₁ := (three_knows C (D.ht k) j k l).pair
    (knows_dry C (D.ht k) i) (fun x y => x ∧ ¬ y)
  have h₂ := ((three_knows C (D.ht l) j k l).pair
    (knows_dry C (D.ht l) i) (fun x y => x ∧ ¬ y)).pair
    (Knows.coin C k) (fun x y => x ∧ y = c)
  unfold lowerPair
  rw [coin H hd h₂ (by decide) (by intro z; simp [Selection.flip,hne,three,dry]) e,
    coin H hd h₁ (by decide) (fun _ => Iff.rfl) c]

include g hb

theorem forced_lower_triple (hd : Good D d) (p : D.Doubled j) :
    cost μ d (three D j p.k p.l) ≤ 1/8 := by
  refine triple_cost H g hb hd (D.ht_ne (p.lt.trans p.top)) (D.ht_ne (p.lt'.trans p.top))
    p.ne ?_
  have ht := D.repr_top _ _ p.lt p.left
  exact D.ne_sum_top ht (fun x hx => D.mark_lower p.k x (p.lt.le.trans hx))
    (fun x hx => D.mark_lower p.l x (p.lt'.le.trans hx))

theorem lower_none (p : D.Doubled j) :
    cost μ none (lowerPair D j p.i p.k p.l p.b p.c) ≤ 1/64 := by
  rw [split_lower H (narrow_none D).good _ _ p.ne]
  linarith only [three_half H g hb j p.k p.l p.i,forced_lower_triple H g hb (narrow_none D).good p]

theorem forced_pair_condition (ha : Free D j a) (hk : D.ht k < D.ht j)
    (hx : D.mark k ≠ a + D.mark j) :
    cost μ none (conditioned a (fun z => dry D j z ∧ dry D k z)) = 1/8 := by
  rw [cost_none]
  let f (x : Mask A) := miss a x * miss (D.mark j) x * miss (D.mark k) x
  have h := H.mask_eq g hb (f:=f)
    (((Knows.miss' C ha.short (by decide)).mul (Knows.miss' C (Short.mark D j) (by decide))).mul
      (Knows.miss' C (Short.mark D k) (by decide))) (by decide)
  have e := D.fair_three_row C.hh g.complete (ha.short.below hb) ha.nz
    (ha.diff _ le_rfl) (ha.diff _ hk.le) (D.ht_ne hk) hx
  simpa only [conditioned,dry,ind_and,f,miss,mul_assoc] using h.trans e

theorem forced_partners (p : D.Doubled j) (b : Bool)
    (imp : ∀ z, lost C j b z → (dry D j z ∧ dry D p.i z) ∨
      lowerPair D j p.i p.k p.l p.b p.c z) :
    ForcedResult C μ j b := by
  let E := fun z => dry D j z ∧ dry D p.i z
  let W := lowerPair D j p.i p.k p.l p.b p.c
  have h (d) : cost μ d (lost C j b) ≤ cost μ d E + cost μ d W :=
    (mono H d imp).trans (union_le H d E W)
  have jm := D.ht_ne p.top
  have u : cost μ none E = 1/4 := pair_cost H g hb jm
  have v : cost μ none W ≤ 1/64 := lower_none H g hb p
  have t (d) (hd : Good D d) : cost μ d (lost C j b) ≤ 9/32 := by
    have a : cost μ d E ≤ 1/4 := pair_le H g hb hd jm
    have c : cost μ d W ≤ 1/32 := by
      unfold W
      rw [split_lower H hd _ _ p.ne]
      have e := mono H d (E:=fun z => three D j p.k p.l z ∧ ¬dry D p.i z)
        (G:=three D j p.k p.l) (fun _ hz => hz.1)
      linarith only [e,forced_lower_triple H g hb hd p]
    linarith only [h d,a,c]
  have q (a) (ha : Free D j a) :
      5/128 ≤ μ (fun z => miss a z.x * ind (C.inSpan z (D.value j b))) := by
    apply conditioned_slot H g hb ha
    have eq : cost μ none (conditioned a E) = 1/8 :=
      forced_pair_condition H g hb ha p.top (ha.pair (D.ht_ne p.lt) p.top p.left)
    have hm : cost μ none (conditioned a (lost C j b)) ≤
        cost μ none (conditioned a E) + cost μ none W :=
      (mono H none (G:=fun z => conditioned a E z ∨ W z)
        (fun z h => (imp z h.2).imp_left (fun e => ⟨h.1,e⟩))).trans (union_le H none _ _)
    linarith only [hm,eq,v]
  exact ⟨by linarith only [h none,u,v],
    fun l _ => (t _ (narrow_mark D l).good).trans (by norm_num),
    fun l _ _ _ => t _ (narrow_mark D l).good,
    fun _ hs ha => q _ (Free.zero hs ha),fun _ ha => q _ (Free.at_mark C.hh ha)⟩

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.forced_partners
