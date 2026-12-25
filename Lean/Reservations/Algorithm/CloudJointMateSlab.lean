import CloudJointMateFixed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recover the slab graph in the original cities. A label qualifies if
it is below the level or has stage zero, is under the upper price, and
does not cross any current chamber at the given level. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false

open SmallCut (members mem_members)

def violates (a : Due.Entry) (e : Index) (w : Due.Entry) :=
  Due.sameLevel a w && hit w.2.1.2 e

def onSlab (b : Due.Trial) (E : List Due.Entry) (a : Due.Entry) (e : Index) :=
  let q := Refund.amount b.1 e
  decide (q < Column.mu * a.1.1.1) &&
    ((decide (q < a.1.1.1) || decide (Refund.time b.1 e = 0)) &&
      (E.filter (violates a e)).isEmpty)

def slabRows (b : Due.Trial) (E : List Due.Entry) (initial : Rows)
    (agenda : List Due.Entry) (ord : List PairRow) (a : Due.Entry) : Rows :=
  (mirror (allRows b E initial agenda ord)).filter (onSlab b E a)

noncomputable section
open scoped Classical
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {Y : Forest} {es : Rows}
  {b : Due.Trial} {E agenda : List Due.Entry}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Z : ℤ → Piece (n+1) → Labels (n+1)}

variable {ord : List PairRow} {w : Due.Entry} {j : ℤ} {u v : Fin (n+1)}
attribute [local irreducible] allRows Refund.time Refund.amount Column.mu mirror

theorem shield_iff (stock : Due.Stock J A hh E) (hj : j ∈ J)
    (level : (w.1.1.1:ℝ) = d.s j) (u v : Fin (n+1)) :
    (E.filter (violates w (u.val,v.val))).isEmpty = true ↔
      ∀ K ∈ (A j).pieces (ceiling d j h), s(u,v) ∉ cutEdges K := by
  rw [List.isEmpty_iff,List.filter_eq_nil_iff]
  constructor
  · intro hclear K hK hit'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hK
    obtain ⟨z,hz,fit⟩ := stock.complete _ hj e he
    have side : Side (part L (ceiling d j h) e.2) z.2.1.2 := by
      intro x
      rw [←fit.chamber,mem_members]
    apply hclear z hz
    rw [violates,Bool.and_eq_true,Due.sameLevel,decide_eq_true_eq,←Rat.cast_inj (α:=ℝ),
      fit.level,level,hit_spec side]
    exact ⟨rfl,hit'⟩
  intro all z hz bad
  obtain ⟨l,_,e,fit⟩ := stock.sound _ hz
  rw [violates,Bool.and_eq_true,Due.sameLevel,decide_eq_true_eq,←Rat.cast_inj (α:=ℝ),
    fit.level,level,d.strict_price.injective.eq_iff] at bad
  obtain ⟨rfl,cross⟩ := bad
  have side : Side (part L (ceiling d l h) e.2) z.2.1.2 := by
    intro x
    rw [←fit.chamber,mem_members]
  exact all _ (mem_image_of_mem _ fit.mem) ((hit_spec side u v).mp cross)

theorem onSlab_iff (stock : Due.Stock J A hh E) (ok : OldRows.Good W b.1)
    (hj : j ∈ J) (level : (w.1.1.1:ℝ) = d.s j) (ne : u ≠ v) :
    onSlab b E w (u.val,v.val) = true ↔
      c s(u,v) < d.s (j+1) ∧ (d.band s(u,v) < d.s j ∨ L.stage s(u,v) = 0) ∧
        ∀ K ∈ (A j).pieces (ceiling d j h), s(u,v) ∉ cutEdges K := by
  have upper : (Column.mu:ℝ) * d.s j = d.s (j+1) := by rw [d.upper]
  simp only [onSlab,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Refund.time_eq ok ne,
    ←Rat.cast_lt (K:=ℝ),Rat.cast_mul,Refund.amount_eq ok,level,upper,d.band_lt,
    shield_iff stock hj level]

attribute [local irreducible] onSlab

theorem slab_from_copy (stock : Due.Stock J A hh E) (ok : OldRows.Good W b.1)
    (hj : j ∈ J) (level : (w.1.1.1:ℝ) = d.s j)
    {P : Plan (n+1) m} {X : Interleaved P k}
    (all : Copies (X.core + fixedLinks X) (allRows b E es agenda ord)) :
    Records (slab A h j (X.core + fixedLinks X)).toFinset (slabRows b E es agenda ord w) := by
  intro u v
  rw [slabRows,List.mem_filter,all.mirror u v,Multiset.mem_toFinset,
    Multiset.mem_toFinset,slab,Multiset.mem_filter]
  refine and_congr_right fun he => onSlab_iff stock ok hj level ?_
  exact mt Sym2.mk_isDiag_iff.mpr (loopless X _ he)

local notation "ℱ" => family J A hh hc hT
local notation "ℛ" => Quotient.cartRun J A hh hT W hc Z (cart J A hh W)
local notation "σ" => Assembly.Discount.Cutoff.sequence J A hh hc hT


theorem slabRows_spec (stock : Due.Stock J A hh E) (ok : OldRows.Good W b.1)
    (sim : Due.Simulates d J h b.2) (listed : Listed J A hh Y)
    (v : Assembly.Discount.Cutoff.Valid (ℱ) Z)
    (init : Copies (ℛ v).extra.core es)
    {g : Fin (ℛ v).k → Due.Entry} (order : agenda = (List.finRange _).map g)
    (assigned : ∀ i, Due.Assigned J A hh hc hT (g i) (σ i))
    (eq : ord = ordinary b.1 Y) (i : Fin (ℛ v).k) :
    Records ((ℛ v).switches.N i).toFinset (slabRows b E es agenda ord (g i)) := by
  have w : Due.Leads (A (σ i).1) hh (σ i).2.val (g i) := assigned i
  exact slab_from_copy stock ok (σ i).1.property w.desc.1
    (allRows_spec stock ok sim listed v init ⟨g,order,assigned⟩ eq)
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.slabRows_spec
