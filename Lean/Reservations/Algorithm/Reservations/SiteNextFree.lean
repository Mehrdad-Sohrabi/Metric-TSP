import Reservations.SiteNextGap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Additional deletions in the original final Kruskal forest

Every path made of lower cells, final pieces and cheap spokes is
restored in every switch outcome. Delete all stage-zero edges above
the spoke threshold whose endpoints have such a path.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Region.Step Bands.Residual
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {D E : Finset (Piece n)} {e : Label n} {i : Fin L.m} {V : Piece n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (W : Realized L T)
variable {u v : Fin n} {N : Edges n} {Y : ℤ → Piece n → Labels n}
local notation "ℱ" => family J A hh hc hT

inductive FreePath (A : ∀ j, Board L j) (h : ℝ) (j : ℤ) : Fin n → Fin n → Prop
  | cell {U u v} (c : d.Cell j U) (a : u ∈ U) (b : v ∈ U) : FreePath A h j u v
  | piece {K u v} (z : Located L j (ceiling d j h) K) (a : u ∈ K) (b : v ∈ K) :
      FreePath A h j u v
  | spoke {e : Edge L} (mem : e ∈ (A j).P.contacts) (price : (A j).premium e < h) :
      FreePath A h j ((A j).point e).1 ((A j).point e).2
  | symm {u v : Fin n} : FreePath A h j u v → FreePath A h j v u
  | trans {u v w : Fin n} : FreePath A h j u v → FreePath A h j v w → FreePath A h j u w

def redundant (J : Finset ℤ) (A : ∀ j, Board L j) (h : ℝ) (e : Label n) : Prop :=
  L.stage e = 0 ∧ ∃ j ∈ J, d.band e = d.s j ∧ ceiling d j h ≤ c e ∧
    ∃ u v, e = s(u,v) ∧ FreePath A h j u v

def omitEdge (J : Finset ℤ) (A : ∀ j, Board L j) (h : ℝ) (e : Label n) :=
  discard J A h e ∨ redundant J A h e

theorem retained_high (ok : Valid (ℱ) Y) (mem : e ∈ T) (red : redundant J A h e) :
    e ∈ (ℱ).edited Y ∧ ¬localLow (ℱ) e := by
  obtain ⟨_,k,hk,same,high,_⟩ := red
  constructor
  · refine ok.old_kept mem same fun K _ old => ?_
    exact (high.not_gt (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_inter.mp old).1).2).1).2).elim
  rintro ⟨l,_,band,low,_⟩
  have eq := d.strict_price.injective (same.symm.trans band)
  subst l
  exact high.not_gt low

namespace Level
variable {J A hh hc hT} (Q : Level J A hh hc hT Y j N)
include Q

theorem on_free (hj : j ∈ J) (p : FreePath A h j u v) : (support N).Reachable u v := by
  induction p with
  | cell c a b => exact Q.low.joined c _ a _ b
  | piece z a b => exact Q.piece hj z _ a _ b
  | spoke mem price => exact Q.contact hj mem price
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem on_high (band : d.band s(u,v) = d.s j) (p : redundant J A h s(u,v)) :
    (support N).Reachable u v := by
  obtain ⟨_,k,hk,age,_,a,b,eq,p⟩ := p
  have lev := d.strict_price.injective (age.symm.trans band)
  subst k
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Q.on_free hk p
  exact (Q.on_free hk p).symm

include W in
theorem fully_reached (r : ℕ)
    (ordinary : ∀ a ∈ T, a ∈ (ℱ).edited Y → d.band a = d.s j → L.stage a ≤ r →
      ¬omitEdge J A h a → a ∈ N) :
    ∀ u v : Fin n, s(u,v) ∈ T → d.band s(u,v) = d.s j → L.stage s(u,v) ≤ r →
      (support N).Reachable u v := by
  induction r with
  | zero =>
    intro u v mem band st
    apply Q.replace mem band
    intro kept _
    by_cases out : redundant J A h s(u,v)
    · exact Q.on_high band out
    apply reach_of_mem (ordinary _ mem kept band st ?_) rfl
    rintro (⟨_,bad⟩|red)
    · have := bad.1;omega
    exact out red
  | succ r ih =>
    intro u v mem band st
    apply Q.replace mem band
    intro kept _
    by_cases out : discard J A h s(u,v)
    · obtain ⟨i,bad⟩ := out
      have hi := bad.1
      have mate := (W.mate i).1
      have lev := d.strict_price.injective ((L.stage_spec hi).1.1.symm.trans band)
      have saved : W.plan.a i ∈ N := by
        refine ordinary _ (W.in_tree i).1 (retained_active Q.valid (W.in_tree i).1 (by omega))
          ((L.stage_spec mate).1.1.trans (congrArg d.s lev)) (by omega) ?_
        rintro (dis|red)
        · exact mate_not_discarded W i dis
        have := red.1;omega
      refine Q.bypass_reached W bad band saved ?_
      intro a b tree same small
      exact ih (fun _ h keep eq low => ordinary _ h keep eq (Nat.le_succ_of_le low))
        a b tree same (by omega)
    by_cases red : redundant J A h s(u,v)
    · exact Q.on_high band red
    exact reach_of_mem (ordinary _ mem kept band st (not_or.mpr ⟨out,red⟩)) rfl

end Level
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Level.fully_reached
