import CloudWallAgendaTime
import CloudWallRun
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Delete just one copy of an undirected edge. Repeated names and reversed
orientations remain available for later parity decisions. -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP.Pricing Flex Cable
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

def without (e : Index) (g : Rows) :=
  (g.filter fun p => !ChoicesAt.equal p e) ++ (g.filter fun p => ChoicesAt.equal p e).tail

section
attribute [local irreducible] encPair encList encNat encUnary encBool encRat ChoicesAt.equal

theorem without_poly : ComputableInPolyTime (fun t : Index × Rows => without t.1 t.2)
    (encPair indexCode linksCode) linksCode := by
  have q := Receipt.compare_poly.comp ((snd indexCode indexCode).prod (fst indexCode indexCode))
  have e := fst indexCode linksCode
  have g := snd indexCode linksCode
  have xs := filterWith (bool_not.comp q) e g
  have ys := (listTail indexCode).comp (filterWith q e g)
  exact (listAppend indexCode).comp (xs.prod ys)

theorem without_size (e : Index) (g : Rows) :
    (encList indexCode (without e g)).length ≤ (encList indexCode g).length := by
  let t := fun p => ChoicesAt.equal p e
  have r := (List.filter_append_perm t g)
  have q := (List.perm_append_comm (l₁:=g.filter t) (l₂:=g.filter fun a => !t a)).symm.trans r
  have h := length_encList_sublist indexCode
    ((List.tail_sublist (l:=g.filter t)).append_left (g.filter fun a => !t a))
  refine h.trans_eq ?_
  rw [length_encList,length_encList indexCode g]
  exact (q.map _).sum_eq
end

noncomputable section
open scoped Classical
variable {n : ℕ} {G : RecursiveTSP.Pricing.Edges (n+1)} {e : Label (n+1)} {p : Index} {g : Rows}

theorem partition_spec (g : Rows) (M : RecursiveTSP.Pricing.Edges (n+1)) (h : Copies M g) (t : Index → Bool) :
    Copies M ((g.filter fun a => !t a) ++ g.filter t) := by
  have rep (r : Rows) (ok : ∀ a ∈ r, ∃ e : Label (n+1), Names e a) :
      Copies (Incidence.Plan.Interleaved.MultilevelSchedule.readState n r) r := by
    induction r with
    | nil => exact .nil
    | cons a xs ih =>
      obtain ⟨e,u,v,_,ha⟩ := ok a List.mem_cons_self
      rw [ha]
      have z := ih (fun p hp => ok _ (List.mem_cons_of_mem _ hp))
      simp only [Incidence.Plan.Interleaved.MultilevelSchedule.readState,List.map_cons]
      simpa [Incidence.Plan.Interleaved.MultilevelSchedule.readLabel,Incidence.Plan.Interleaved.MultilevelSchedule.readState] using Copies.cons u v z
  have all : ∀ a ∈ g, ∃ e : Label (n+1), Names e a := by
    induction h with
    | nil => simp
    | @cons H L u v _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · exact ⟨_,u,v,rfl,rfl⟩
      exact ih _ m
  have perm := List.perm_append_comm.trans (List.filter_append_perm t g)
  have eq := Incidence.Plan.Interleaved.MultilevelSchedule.readState_eq h
  have z := rep _ (fun a ha => all a (perm.mem_iff.mp ha))
  unfold Incidence.Plan.Interleaved.MultilevelSchedule.readState at z eq
  rw [Multiset.coe_eq_coe.mpr (perm.map _),eq] at z
  exact z

theorem without_spec (h : Copies G g) (hp : Names e p) :
    Copies (G.erase e) (without p g) := by
  induction h with
  | nil => simp [without];exact .nil
  | @cons M xs u v hx ih =>
    have nm : Names s(u,v) (u.val,v.val) := ⟨u,v,rfl,rfl⟩
    by_cases eq : s(u,v) = e
    · have yes := (ChoicesAt.equal_iff nm hp).mpr eq
      rw [←eq,Multiset.erase_cons_head]
      simpa [without,List.filter_cons,yes] using
        partition_spec xs M hx (fun q => ChoicesAt.equal q p)
    have no := mt (ChoicesAt.equal_iff nm hp).mp eq
    rw [Multiset.erase_cons_tail _ eq]
    simpa [without,List.filter_cons,no] using Copies.cons u v ih
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.without_spec
#print axioms Reservations.Paper.Due.without_poly
