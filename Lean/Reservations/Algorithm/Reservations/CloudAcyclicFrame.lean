import Reservations.CloudKruskalShed
import Reservations.CloudAcyclicReplay

/-! Reconstructing the tree through a variable set of omitted labels.
A missing final edge is restored as soon as its band's active connectors
are in place.  A nonprincipal attachment can wait until its own pair
has been restored.  Both then belong to every required later prefix. -/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Incidence Incidence.Plan Incidence.Plan.SiteData
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T Q : Labels n} {A : Finset (Fin L.m)}
  {ext : Fin L.m → Label n} {i j : Fin L.m} {e : Label n}

def finalFrame (L : d.Schedules hx) (T Q : Labels n) (A : Finset (Fin L.m))
    (ext : Fin L.m → Label n) (i : Fin L.m) :=
  T ∩ d.F (L.site i).level ∪ ((T ∩ L.lowPrefix (d.s ((L.site i).level+1))) \ Q) ∪
    L.cables A ext (L.site i).level

def priorFrame (L : d.Schedules hx) (T Q : Labels n) (A : Finset (Fin L.m))
    (ext : Fin L.m → Label n) (i : Fin L.m) :=
  L.finalFrame T Q (A.filter fun j => j < i) ext i

namespace Realized
variable (W : Realized L T)

/-- At the end of a band's active phase the new edges connect the
endpoints of every omitted stage-zero edge in that band. -/
structure FrameData (Q : Labels n) (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) : Prop where
  valid : L.CablesValid A ext
  omitted : ∀ e ∈ Q, L.stage e = 0 ∧ ∃ i, d.band e = d.s (L.site i).level ∧
    ConnectedEnds (L.finalFrame T Q A ext i).val e

def Kept (Q : Labels n) (G : Edges n) :=
  ∀ e ∈ W.plan.G, L.stage e = 0 → e ∉ Q → e ∈ G

def Activated (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) (G : Edges n) (i : Fin L.m) :=
  ∀ j ∈ A, (L.site j).level = (L.site i).level →
    EndsJoined (T ∩ d.F (L.site j).level).val G → ConnectedEnds G (ext j)

def Restored (L : d.Schedules hx) (T : Labels n) (G : Edges n) (i : Fin L.m) :=
  EndsJoined (T ∩ L.pre i).val G ∧ EndsJoined (entireStage L T i).val G

theorem stage_zero_base (ht : e ∈ T) (h : L.stage e = 0) : e ∈ W.plan.G := by
  change e ∈ T.val at ht
  rw [← W.full,Plan.full] at ht
  rcases Multiset.mem_add.mp ht with ht|ht
  · rcases Multiset.mem_add.mp ht with ht|ht
    · exact ht
    obtain ⟨i,_,rfl⟩ := mem_copies.mp ht
    rw [(W.mate i).1] at h; omega
  obtain ⟨i,_,rfl⟩ := mem_copies.mp ht
  rw [(W.second i).1] at h; omega

variable {G : Edges n} {W}

theorem Kept.zero (K : W.Kept Q G) (tree : e ∈ T) (zero : L.stage e = 0)
    (off : e ∉ Q) : e ∈ G := by
  exact K e (W.stage_zero_base tree zero) zero off

theorem Kept.frame (K : W.Kept Q G)
    (low : EndsJoined (T ∩ d.F (L.site i).level).val G) {B : Finset (Fin L.m)}
    (act : Activated (T:=T) B ext G i) :
    EndsJoined (L.finalFrame T Q B ext i).val G := by
  intro e he
  change e ∈ L.finalFrame T Q B ext i at he
  rcases mem_union.mp he with h|h
  · rcases mem_union.mp h with h|h
    · exact low _ h
    obtain ⟨h,nq⟩ := mem_sdiff.mp h
    obtain ⟨tree,pref⟩ := mem_inter.mp h
    rcases (mem_filter.mp pref).2 with zero|early
    · exact fun _ _ e => reach_of_mem (K.zero tree zero nq) e
    rw [d.succ] at early
    have below := d.band_lt.mp (lt_of_mul_lt_mul_left early (by norm_num))
    exact low _ (mem_inter.mpr ⟨tree,mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp pref).1).1,below⟩⟩)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨ha,eq⟩ := mem_filter.mp hj
  exact act j ha eq (eq.symm ▸ low)

namespace FrameData
variable (D : FrameData (T:=T) Q A ext) (K : W.Kept Q G)
include D K

theorem earlier_lower (prev : ∀ j, (L.site j).level < (L.site i).level → Restored L T G j) :
    EndsJoined (T ∩ d.F (L.site i).level).val G := by
  intro e he
  obtain ⟨tree,lo⟩ := mem_inter.mp (show e ∈ T ∩ d.F (L.site i).level from he)
  obtain ⟨mem,cost⟩ := mem_filter.mp lo
  have below := d.band_lt.mpr cost
  rcases L.stage_cases e with zero|⟨j,st⟩
  · by_cases h : e ∈ Q
    · obtain ⟨_,j,eq,_⟩ := D.omitted e h
      have lt := d.strict_price.lt_iff_lt.mp (eq.symm.trans_lt below)
      exact (prev j lt).1 _ (mem_inter.mpr ⟨tree,mem_filter.mpr ⟨mem,.inr ⟨eq,by omega⟩⟩⟩)
    exact fun _ _ eq => reach_of_mem (K.zero tree zero h) eq
  rw [(L.stage_spec st).1.1] at below
  exact (prev j (d.strict_price.lt_iff_lt.mp below)).2 _ (mem_filter.mpr ⟨tree,st⟩)

theorem previous (prior : ∀ j, j < i → Restored L T G j)
    (act : Activated (T:=T) A ext G i) : EndsJoined (T ∩ L.pre i).val G := by
  have low := D.earlier_lower K (i:=i) (fun j lt => prior j (by
    by_contra! no
    rcases no.eq_or_lt with rfl|h
    · exact (lt_irrefl _ lt).elim
    have := L.rank h
    omega))
  intro e he
  obtain ⟨tree,h⟩ := mem_inter.mp (show e ∈ T ∩ L.pre i from he)
  rcases L.stage_cases e with zero|⟨j,st⟩
  · by_cases out : e ∈ Q
    · obtain ⟨_,j,eq,conn⟩ := D.omitted e out
      obtain ⟨mem,early⟩ := mem_filter.mp h
      rcases early with lt|⟨same,_⟩
      · exact low _ (mem_inter.mpr ⟨tree,mem_filter.mpr ⟨mem,d.band_lt.mp lt⟩⟩)
      have same' := d.strict_price.injective (eq.symm.trans same)
      apply fun u v e => (preserves_of_endsJoined (K.frame low act)).reach ?_
      unfold finalFrame at conn
      rw [same'] at conn
      exact conn _ _ e
    exact fun _ _ eq => reach_of_mem (K.zero tree zero out) eq
  exact (prior j (L.index_pre h st)).2 _ (mem_filter.mpr ⟨tree,st⟩)

end FrameData
end Realized
end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.Realized.FrameData.previous
