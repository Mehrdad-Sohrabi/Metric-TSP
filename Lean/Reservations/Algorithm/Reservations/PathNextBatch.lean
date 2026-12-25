import Reservations.PathNextDisjoint

/-!
# §6.7. Simultaneous assignment of all missing tests on a heavy path

The assignment only affects the accounting. A saturated orientation
continues to determine every tested edge and every bypass.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

structure MissBatch (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) where
  path : q.Straight H T J
  pick : Label q.final.card → Piece n
  tip : Label q.final.card → Piece n
  valid : ∀ e ∈ H \ q.trialEdges T J, q.AssignedMiss H T J e (pick e) (tip e)

theorem Straight.has_batch (b : q.Straight H T J) : Nonempty (q.MissBatch H T J) := by
  choose! p t h using fun e he => b.assign (e:=e) he
  exact ⟨b,p,t,h⟩

namespace MissBatch
variable (M : q.MissBatch H T J)

def fiber (U) := (H \ q.trialEdges T J).filter fun e => M.pick e = U
def owners := (J ∩ q.ordinary).filter fun U => (M.fiber U).Nonempty
def free := (J ∩ q.ordinary) \ M.owners
def freeLoss := ∑ U ∈ M.free, q.loss U
def due (U) := ∑ e ∈ M.fiber U, (1-q.cap e-surcharge x (M.tip e)-q.loss U)
def rate (U) := (1+Paths.Global.T)*M.due U

theorem sub : M.owners ⊆ J ∩ q.ordinary := filter_subset _ _
theorem stake (hu : U ∈ M.owners) : (q.stake H T J U).Nonempty := by
  obtain ⟨e,he⟩ := (mem_filter.mp hu).2
  obtain ⟨he,hu'⟩ := mem_filter.mp he
  obtain ⟨W,hw,_⟩ := (M.valid _ he).stake_chord
  exact ⟨W,hu' ▸ hw⟩

theorem count : M.owners.card ≤ (q.isolates J).card := by
  choose! w hw using fun U hu => M.stake (U:=U) hu
  have inj : Set.InjOn w M.owners := by
    intro U hu V hv eq
    by_contra hne
    exact disjoint_left.mp (M.path.stake_disjoint (M.sub hu) (M.sub hv) hne)
      (hw U hu) (eq ▸ hw V hv)
  exact card_le_card_of_injOn w (fun U hu => (mem_filter.mp (hw U hu)).1) inj

theorem assigned (he : e ∈ M.fiber U) : q.AssignedMiss H T J e U (M.tip e) := by
  obtain ⟨he,hh⟩ := mem_filter.mp he
  exact hh ▸ M.valid e he

theorem degree (hu : U ∈ J ∩ q.ordinary) : (M.fiber U).card ≤ 2 := by
  have sub : M.fiber U ⊆ q.linksAt H U := by
    intro e he
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,by rw [(M.assigned he).labelEq];simp⟩
  exact (card_le_card sub).trans (q.ordinary_small M.path.g.rel.1 M.path.base
    (mem_inter.mp hu).1 (mem_inter.mp hu).2)

theorem split (hu : U ∈ M.owners) :
    (∃ e, M.fiber U = {e}) ∨ ∃ e f, e ≠ f ∧ M.fiber U = {e,f} := by
  have ht := M.degree (M.sub hu)
  have hn := card_pos.mpr (mem_filter.mp hu).2
  rcases (by omega : (M.fiber U).card = 1 ∨ (M.fiber U).card = 2) with h|h
  · exact .inl (card_eq_one.mp h)
  exact .inr (card_eq_two.mp h)

theorem sum_fibers {α : Type} [AddCommMonoid α] (v : Label q.final.card → α) :
    (∑ U ∈ M.owners, ∑ e ∈ M.fiber U, v e) = ∑ e ∈ H \ q.trialEdges T J, v e := by
  exact sum_fiberwise_of_maps_to (g:=M.pick) (fun e he =>
    mem_filter.mpr ⟨(M.valid e he).owner,⟨e,mem_filter.mpr ⟨he,rfl⟩⟩⟩) v

theorem total :
    (∑ U ∈ M.owners, (M.fiber U).card) = (H \ q.trialEdges T J).card := by
  simpa using M.sum_fibers (fun _ => 1 : Label q.final.card → ℕ)

theorem fee_one (he : M.fiber U = {e}) :
    M.due U = face x U (M.tip e) - surcharge x (M.tip e) - q.loss U := by
  have ha := M.assigned (show e ∈ M.fiber U by rw [he];simp)
  rw [due,he,sum_singleton,cap,q.oriented_mass ha.labelEq]
  rfl

theorem fee_pair {f : Label q.final.card} (hne : e ≠ f) (he : M.fiber U = {e,f}) :
    M.due U = (face x U (M.tip e)-surcharge x (M.tip e)-q.loss U) +
      (face x U (M.tip f)-surcharge x (M.tip f)-q.loss U) := by
  have ha := M.assigned (show e ∈ M.fiber U by rw [he];simp)
  have hb := M.assigned (show f ∈ M.fiber U by rw [he];simp)
  rw [due,he,sum_pair hne,cap,cap,q.oriented_mass ha.labelEq,q.oriented_mass hb.labelEq]
  rfl
end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.count
#print axioms Reservations.Bands.Region.Schedule.MissBatch.total
