import Reservations.PathMinimalSet
import Reservations.PathIndependent

/-!
# Simultaneous reconnection by independent witnesses

The current component label is f. Each broken tree edge goes from
a chosen witness to its successor. Every witness can use an edge to
a vertex of the successor branch. A shortest unresolved exchange
would contain a strictly smaller one.
-/

noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 2100000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W : Finset V} {u v w p q s t : V} {f : V → Y}

structure Detour (G H : SimpleGraph V) (J W : Finset V) (f : V → Y) (w p q t : V) : Prop where
  center : w ∈ W
  inside : w ∈ J
  full : usable G J w = {p,q}
  different : p ≠ q
  limited : ∀ a ∈ J, H.Adj w a → a = p ∨ a = q
  fail : f w ≠ f q
  destination : t ∈ J
  contact : G.Adj w t
  hit : f w = f t
  reach : (remaining H (J.erase w)).Reachable q t
  separated : ¬(remaining H (J.erase w)).Reachable p q

def Resolve (G H : SimpleGraph V) (J W : Finset V) (f : V → Y) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, H.Adj i j → f i ≠ f j →
    (∃ p t, Detour G H J W f i p j t) ∨ (∃ p t, Detour G H J W f j p i t)

def Sparse (G : SimpleGraph V) (W : Finset V) := ∀ u ∈ W, ∀ v ∈ W, ¬G.Adj u v

def Trouble (G H : SimpleGraph V) (J W : Finset V) (f : V → Y) (B : Finset V) :=
  ∃ w p q t, Detour G H J W f w p q t ∧ B ⊆ J.erase w ∧ Segment H B q t

namespace Detour
variable (a : Detour G H J W f w p q t)
include a

theorem succ_mem : q ∈ usable G J w := by rw [a.full]; simp

theorem succ_adj : G.Adj w q := (mem_usable.mp a.succ_mem).2.1

theorem diff : f q ≠ f t := fun h => a.fail (a.hit.trans h.symm)

theorem narrow : (usable G J w).card = 2 := by rw [a.full,card_pair a.different]

theorem shrink (hB : B ⊆ J) (hw : w ∈ B) (hq : q ∈ B) (ht : t ∈ B)
    (side : ∀ v ∈ B.erase w, (remaining H (B.erase w)).Reachable v p ∨
      (remaining H (B.erase w)).Reachable v q) :
    ∃ D ⊂ B, Trouble G H J W f D := by
  have hq' : q ∈ B.erase w := mem_erase.mpr ⟨a.succ_adj.ne.symm,hq⟩
  have ht' : t ∈ B.erase w := mem_erase.mpr ⟨a.contact.ne.symm,ht⟩
  have hr := (side t ht').resolve_left <| by
    intro hr
    exact a.separated ((hr.symm.mono (remaining_mono _ (erase_subset_erase _ hB))).trans a.reach.symm)
  obtain ⟨D,hd,hs⟩ := segment_of_reachable hq' ht' hr.symm
  exact ⟨D,Finset.ssubset_of_subset_of_ssubset hd (erase_ssubset hw),
    w,p,q,t,a,hd.trans (erase_subset_erase _ hB),hs⟩

end Detour

omit [DecidableEq V] in
theorem broken_edge (hc : connectedOn H B) (hs : s ∈ B) (ht : t ∈ B) (h : f s ≠ f t) :
    ∃ u ∈ B, ∃ v ∈ B, H.Adj u v ∧ f u ≠ f v := by
  by_contra! hh
  exact h (propagate_reachable (hc s hs t ht) (fun v => f s = f v) rfl
    fun _ _ e he => e.trans (hh _ he.2.1 _ he.2.2 he.1))

theorem Trouble.smaller (a : Trouble G H J W f B) (h : Biconnected G J) (le : H ≤ G)
    (sp : Sparse G W) (res : Resolve G H J W f) :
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
  rcases res _ (sub hi) _ (sub hj) he hf with ⟨r,v,e⟩|⟨r,v,e⟩
  · exact step i j r v hi hj e
  exact step j i r v hj hi e

theorem simultaneous (h : Biconnected G J) (le : H ≤ G)
    (sp : Sparse G W) (res : Resolve G H J W f) :
    ∀ i ∈ J, ∀ j ∈ J, H.Adj i j → f i = f j := by
  have fixed (B) (bad : Trouble G H J W f B) : False := by
    revert bad
    refine Finset.strongInductionOn B ?_
    intro A ih bad
    obtain ⟨D,hd,b⟩ := bad.smaller h le sp res
    exact ih _ hd b
  have repair (u p q v) (e : Detour G H J W f u p q v) : False := by
    have hq := mem_erase.mpr ⟨e.succ_adj.ne.symm,(mem_usable.mp e.succ_mem).1⟩
    have hv := mem_erase.mpr ⟨e.contact.ne.symm,e.destination⟩
    obtain ⟨B,hb,sg⟩ := segment_of_reachable hq hv e.reach
    exact fixed _ ⟨u,p,q,v,e,hb,sg⟩
  intro i hi j hj he
  by_contra hn
  rcases res i hi j hj he hn with ⟨p,v,e⟩|⟨p,v,e⟩ <;> exact repair _ _ _ _ e

end Reservations.Bands.Residual
