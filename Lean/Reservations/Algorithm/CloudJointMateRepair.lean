import CloudJointMateGoodTime
import CloudWallSmallest
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Deterministically ordered repair label for a good child

The band lower bound is automatic across the cut of a child. On this
band, the clipped cost is the maximum of the actual cost and the band
floor. The strict upper-cut test therefore suffices for the entire
admissibility condition. -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500
open SmallCut (members mem_members)
open Spokes.PieceBudget


def cheapRepair (b : Due.Trial) (z : Due.Zone) (e : Index) :=
  decide (Due.ask b.1.1.1 e < Due.limit z.1 b.2)

def repairOffers (b : Due.Trial) (z : Due.Zone) (U : Cell) :=
  (Due.crossings b.1.1.1 U (residual z U)).filter (cheapRepair b z)

def repair (b : Due.Trial) (z : Due.Zone) (U : Cell) :=
  Due.smallest id (repairOffers b z U) (0,0)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {j : ℤ} {J : Finset ℤ} {A : ∀ j, Board L j}
  {K : Piece (n+1)} {b : Due.Trial} {z : Due.Zone} {U V : Cell} {Y : Cells}
  (ok : OldRows.Good W b.1) (sim : Due.Simulates d J h b.2)
  (hj : j ∈ J) (w : Due.Describes d j K z)

attribute [local irreducible] Due.smallest Due.limit Due.ask Due.crossings residual

theorem affordable_iff {V : Piece (n+1)} {e : Label (n+1)}
    (hh : h ∈ Set.Ioc 0 0.07204) (s : Reserve d j h K V)
    (he : e ∈ betweenEdges V (K \ V)) :
    e ∈ Reserve.repairs d j h K V ↔ c e < ceiling d j h := by
  rw [Reserve.repairs,mem_filter,and_iff_right he]
  refine and_iff_left_of_imp fun ub => ?_
  have lb := s.cell.price (show Disjoint V (K \ V) from
    disjoint_left.mpr fun _ hv hk => (mem_sdiff.mp hk).2 hv) he
  have floor : Windows.floorPrice d j ≤ ceiling d j h :=
    floor_ceiling d j hh.1.le
  rw [Windows.clipped,d.adjusted_eq,d.base_eq lb (ub.trans_le (window d j hh).2)]
  exact ⟨le_max_right _ _,max_le ub.le floor⟩

include ok sim hj w

theorem cheapRepair_iff (p : Fin (n+1) × Fin (n+1)) :
    cheapRepair b z (Due.names p) = true ↔ c s(p.1,p.2) < ceiling d j h := by
  rw [cheapRepair,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Due.price_name ok.count ok.cost,
    ←(sim _ hj _ w.1 _).1]

theorem repair_spec {V : Piece (n+1)} (hh : h ∈ Set.Ioc 0 0.07204)
    (hu : members (n+1) U = V) (s : Reserve d j h K V) :
    Names (Reserve.ordered s) (repair b z U) := by
  have rem : members (n+1) (residual z U) = K \ V := (residual_eq U w).trans (by rw [hu])
  have safe : ∀ e ∈ repairOffers b z U, ∃ f ∈ Reserve.repairs d j h K V, Names f e := by
    intro e he
    obtain ⟨hit,cheap⟩ := List.mem_filter.mp he
    obtain ⟨p,left,right,rfl⟩ := (Due.crossings_iff ok.count).mp hit
    rw [hu] at left
    rw [rem] at right
    have valid : s(p.1,p.2) ∈ betweenEdges V (K \ V) := mem_betweenEdges_pair.mpr (.inl ⟨left,right⟩)
    exact ⟨_,(affordable_iff hh s valid).mpr ((cheapRepair_iff ok sim hj w p).mp cheap),
      p.1,p.2,rfl,rfl⟩
  have covers : ∀ f ∈ Reserve.repairs d j h K V, ∃ e ∈ repairOffers b z U, Names f e := by
    intro f hf
    obtain ⟨valid,cheap,_⟩ := mem_filter.mp hf
    obtain ⟨a,ha,t,ht,rfl⟩ := (mem_filter.mp valid).2
    have hit : Due.names (a,t) ∈ Due.crossings b.1.1.1 U (residual z U) :=
      (Due.crossings_iff ok.count).mpr ⟨(a,t),hu.symm ▸ ha,rem.symm ▸ ht,rfl⟩
    exact ⟨_,List.mem_filter.mpr ⟨hit,(cheapRepair_iff ok sim hj w (a,t)).mpr cheap⟩,a,t,rfl,rfl⟩
  obtain ⟨e,he,name,least⟩ := Due.smallest_spec (name:=id) (0,0) safe covers s.room
  rw [s.ordered_eq he least]
  exact name

end

section
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encNat encRat encList encPair encBool encUnary
  Due.smallest Due.limit Due.ask Due.crossings residual

theorem cheapRepair_poly : ComputableInPolyTime
    (fun p : (Due.Trial × Due.Zone) × Index => cheapRepair p.1.1 p.1.2 p.2)
    (encPair zoneInput indexCode) encBool := by
  have h := fst zoneInput indexCode
  have v := h.fst'.fst'.fst'.fst'
  exact rat_lt' (Due.ask_poly.comp (v.prod (snd zoneInput indexCode)))
    (Due.limit_poly.comp (h.snd'.fst'.prod h.fst'.snd'))

attribute [local irreducible] cheapRepair
theorem repair_poly : ComputableInPolyTime
    (fun p : (Due.Trial × Due.Zone) × Cell => repair p.1.1 p.1.2 p.2)
    zoneProbe indexCode := by
  have h := fst zoneInput nodeCode
  have v := h.fst'.fst'.fst'.fst'
  have U := snd zoneInput nodeCode
  have rem := residual_poly.comp (h.snd'.prod U)
  have all := Due.crossings_poly.comp (v.prod (U.prod rem))
  exact (Due.smallest_poly (name:=id) id' (0,0)).comp (filterWith cheapRepair_poly h all)
end

end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.repair_spec
#print axioms Reservations.Paper.Cable.Mate.repair_poly
