import Reservations.PathEditResolve

/-!
# Section 6.3, restoration with both ends of a soft chord selected

Permitting one endpoint to use a chord suffices when the opposite
endpoint uses only strict interior targets. In a shortest unsuccessful
exchange the selected target is now allowed to be a new witness. Its
next path is strictly shorter. An interior witness cannot escape back
to the original starting vertex, by the same inward condition.
-/
noncomputable section
namespace Reservations.Bands.Residual.Soft
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 3700000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W F : Finset V} {u v w p q s t o : V} {f : V → Y}
    {M : V → V → Prop} {P Q : V → V}

def Aligned (H : SimpleGraph V) (W : Finset V) (M : V → V → Prop) : Prop :=
  ∀ u ∈ W, ∀ t ∈ W, M u t → ∀ v, M t v → v ≠ u ∧
    ∀ B, connectedOn H B → u ∈ B → t ∈ B → v ∈ B

def Move (G H : SimpleGraph V) (J W : Finset V) (M : V → V → Prop)
    (f : V → Y) (u p q t : V) :=
  Detour G H J W f u p q t ∧ H.Adj u q ∧ M u t

def Resolves (G H : SimpleGraph V) (J W F : Finset V) (M : V → V → Prop)
    (f : V → Y) := ∀ i ∈ F, ∀ j ∈ F, H.Adj i j → f i ≠ f j →
    (∃ p t, Move G H J W M f i p j t) ∨ (∃ p t, Move G H J W M f j p i t)

def Failure (G H : SimpleGraph V) (J W : Finset V) (M : V → V → Prop)
    (f : V → Y) (B : Finset V) :=
  ∃ u p s t, Move G H J W M f u p s t ∧ B ⊆ J.erase u ∧ Segment H B s t

theorem attach (hc : connectedOn H B) (hs : s ∈ B) (he : H.Adj u s) :
    connectedOn H (insert u B) := by
  have go (v) (hv : v ∈ insert u B) : (remaining H (insert u B)).Reachable v s := by
    rcases mem_insert.mp hv with rfl|hv
    · exact (show (remaining H (insert v B)).Adj v s from
        ⟨he,mem_insert_self _ _,mem_insert_of_mem hs⟩).reachable
    exact (hc _ hv _ hs).mono (remaining_mono _ (subset_insert _ _))
  exact fun _ ha _ hb => (go _ ha).trans (go _ hb).symm

theorem shorten (a : Move G H J W M f w p q t)
    (hB : B ⊆ J) (hw : w ∈ B) (hq : q ∈ B) (ht : t ∈ B)
    (side : ∀ v ∈ B.erase w, (remaining H (B.erase w)).Reachable v p ∨
      (remaining H (B.erase w)).Reachable v q) :
    ∃ D ⊂ B, Failure G H J W M f D := by
  have hq' : q ∈ B.erase w := mem_erase.mpr ⟨a.2.1.ne.symm,hq⟩
  have ht' : t ∈ B.erase w := mem_erase.mpr ⟨a.1.contact.ne.symm,ht⟩
  have hr := (side t ht').resolve_left <| by
    intro hr
    exact a.1.separated ((hr.symm.mono (remaining_mono _ (erase_subset_erase _ hB))).trans a.1.reach.symm)
  obtain ⟨D,hd,hs⟩ := segment_of_reachable hq' ht' hr.symm
  exact ⟨D,Finset.ssubset_of_subset_of_ssubset hd (erase_ssubset hw),
    w,p,q,t,a,hd.trans (erase_subset_erase _ hB),hs⟩

theorem smaller (bad : Failure G H J W M f B) (h : Biconnected G J) (le : H ≤ G)
    (sp : Sparse H W) (safe : Aligned H W M)
    (res : Resolves G H J W F M f) (hf : B ⊆ F) :
    ∃ D ⊂ B, Failure G H J W M f D := by
  obtain ⟨u,p,s,t,⟨d,hs,mt⟩,hb,sg⟩ := bad
  have sub : B ⊆ J := hb.trans (erase_subset _ _)
  obtain ⟨i,hi,j,hj,he,hd⟩ := broken_edge sg.connected sg.left sg.right d.diff
  have ne : s ≠ t := fun h => d.diff (congrArg f h)
  have step (w q r v : V) (hw : w ∈ B) (hq : q ∈ B) (m : Move G H J W M f w r q v) :
      ∃ D ⊂ B, Failure G H J W M f D := by
    have a := m.1
    have mv := m.2.2
    have uw := (mem_erase.mp (hb hw)).1.symm
    have sw : s ≠ w := fun hh => sp u d.center w a.center (hh ▸ hs)
    by_cases tw : t = w
    · subst w
      have inside := safe u d.center t a.center mt v mv
      have on := inside.2 (insert u B) (attach sg.connected sg.left hs)
        (mem_insert_self _ _) (mem_insert_of_mem sg.right)
      refine shorten m sub hw hq ((mem_insert.mp on).resolve_left inside.1) ?_
      intro z hz
      exact .inr (sg.erase_right ne _ hz _ (mem_erase.mpr ⟨a.succ_adj.ne.symm,hq⟩))
    have two : ∀ z ∈ B, H.Adj w z → z = r ∨ z = q :=
      fun z hz => a.limited z (sub hz)
    have cycle := sg.loop_connected ne hw sw tw le uw d.succ_adj d.contact two
    have both := sg.split_pair ne hw sw tw two
    have all : usable G J w ⊆ insert u B := by
      rw [a.full]
      exact insert_subset (mem_insert_of_mem both.1) (singleton_subset_iff.mpr (mem_insert_of_mem hq))
    have loc := confinement h a.inside a.narrow (insert_subset d.inside sub) all cycle
      a.destination a.contact
    have vu : v ≠ u := by
      intro eq
      subst v
      have off : t ∈ insert u (B.erase t) := (safe w a.center u d.center mv t mt).2 _
        (attach (sg.erase_right ne) (mem_erase.mpr ⟨ne,sg.left⟩) hs)
        (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm tw,hw⟩)) (mem_insert_self _ _)
      exact (mem_erase.mp ((mem_insert.mp off).resolve_left d.contact.ne.symm)).1 rfl
    exact shorten m sub hw hq ((mem_insert.mp loc).resolve_left vu) both.2.2.2
  rcases res _ (hf hi) _ (hf hj) he hd with ⟨r,v,e⟩|⟨r,v,e⟩
  · exact step i j r v hi hj e
  exact step j i r v hj hi e

theorem success (h : Biconnected G J) (le : H ≤ G) (sp : Sparse H W)
    (safe : Aligned H W M) (res : Resolves G H J W F M f)
    (bad : Failure G H J W M f B) (hf : B ⊆ F) : False := by
  revert bad hf
  refine Finset.strongInductionOn B ?_
  intro B ih bad hb
  obtain ⟨D,hd,b⟩ := smaller bad h le sp safe res hb
  exact ih _ hd b (hd.1.trans hb)

end Reservations.Bands.Residual.Soft
#print axioms Reservations.Bands.Residual.Soft.success
