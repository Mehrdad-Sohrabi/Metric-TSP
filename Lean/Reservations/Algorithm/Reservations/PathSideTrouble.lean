import Reservations.PathShortest

/-!
# Section 6.3, resolving the witnesses of one side of an edit

Take a shortest unresolved exchange within one of the two sides.
Every smaller exchange stays on that side, so edges through the
edited vertex need no resolution hypothesis here.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 3200000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W : Finset V} {u v w p q s t o : V} {f : V → Y}

def ResolveAway (G H : SimpleGraph V) (J W : Finset V) (f : V → Y) (o : V) : Prop :=
  ∀ i ∈ J.erase o, ∀ j ∈ J.erase o, H.Adj i j → f i ≠ f j →
    (∃ p t, t ≠ o ∧ Detour G H J W f i p j t) ∨
    (∃ p t, t ≠ o ∧ Detour G H J W f j p i t)

theorem Trouble.smaller_away (a : Trouble G H J W f B) (h : Biconnected G J) (le : H ≤ G)
    (sp : Sparse G W) (res : ResolveAway G H J W f o) (off : B ⊆ J.erase o) :
    ∃ D ⊂ B, Trouble G H J W f D := by
  obtain ⟨u,p,s,t,d,hb,sg⟩ := a
  have sub : B ⊆ J := hb.trans (erase_subset _ _)
  obtain ⟨i,hi,j,hj,he,hf⟩ := broken_edge sg.connected sg.left sg.right d.diff
  have ne : s ≠ t := fun h => d.diff (congrArg f h)
  have step (w q r v : V) (hw : w ∈ B) (hq : q ∈ B) (a : Detour G H J W f w r q v) :
      ∃ D ⊂ B, Trouble G H J W f D := by
    have uw := (mem_erase.mp (hb hw)).1.symm
    have sw : s ≠ w := fun hh => sp u d.center w a.center (hh ▸ d.succ_adj)
    have tw : t ≠ w := fun hh => sp u d.center w a.center (hh ▸ d.contact)
    have two : ∀ z ∈ B, H.Adj w z → z = r ∨ z = q :=
      fun z hz => a.limited z (sub hz)
    have cycle := sg.loop_connected ne hw sw tw le uw d.succ_adj d.contact two
    have both := sg.split_pair ne hw sw tw two
    have all : usable G J w ⊆ insert u B := by
      rw [a.full]
      exact insert_subset (mem_insert_of_mem both.1) (singleton_subset_iff.mpr (mem_insert_of_mem hq))
    have loc := confinement h a.inside a.narrow (insert_subset d.inside sub) all cycle
      a.destination a.contact
    have vu : v ≠ u := fun hh => sp w a.center u d.center (hh ▸ a.contact)
    exact a.shrink sub hw hq ((mem_insert.mp loc).resolve_left vu) both.2.2.2
  rcases res _ (off hi) _ (off hj) he hf with ⟨r,v,_,e⟩|⟨r,v,_,e⟩
  · exact step i j r v hi hj e
  exact step j i r v hj hi e

theorem Detour.same_side (a : Detour G H J W f w p q t) (h : Biconnected G J)
    (le : H ≤ G) (sp : Sparse G W) (res : ResolveAway G H J W f o)
    (hq : q ∈ J.erase o) (ht : t ∈ J.erase o)
    (reach : (remaining H (J.erase o)).Reachable w t) : False := by
  have fixed (B) (bad : Trouble G H J W f B) (off : B ⊆ J.erase o) : False := by
    revert bad off
    refine Finset.strongInductionOn B ?_
    intro A ih bad off
    obtain ⟨D,hd,b⟩ := bad.smaller_away h le sp res off
    exact ih _ hd b (hd.1.trans off)
  have ht' := mem_erase.mpr ⟨a.contact.ne.symm,ht⟩
  have hq' := mem_erase.mpr ⟨a.succ_adj.ne.symm,hq⟩
  obtain ⟨X,hx,he,hr⟩ := neighbor_of_reachable H (J.erase o) ht' reach.symm
  have sub : (J.erase o).erase w ⊆ J.erase w := erase_subset_erase _ (erase_subset _ _)
  have eq := (a.limited X (mem_erase.mp (sub hx)).2 he).resolve_left (fun e =>
    a.separated ((e ▸ (hr.symm.mono (remaining_mono _ sub))).trans a.reach.symm))
  subst X
  obtain ⟨B,hb,sg⟩ := segment_of_reachable hq' ht' hr.symm
  exact fixed _ ⟨w,p,q,t,a,hb.trans sub,sg⟩ (hb.trans (erase_subset _ _))

end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Detour.same_side
