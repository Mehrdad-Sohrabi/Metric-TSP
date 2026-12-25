import Reservations.PathEditCap

/-!
# Section 6.3, scheduling one bypass at each edited final component

This local definition is independent of higher and lower decisions
except for the actual multiset of earlier edges received by the block.
It chooses one blocked witness in each final component needing an edit.
The choice agrees with the one used for the global edit allowance.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual
set_option maxHeartbeats 3100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule
variable {R : d.Region} (q : Schedule R R.children) {J : Finset (Piece n)}
    {U V : Piece n}

theorem joined_block (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (hv : V ∈ J) :
    cluster R.graph q.final U = cluster R.graph q.final V := by
  have h := q.block_connected hj U hu V hv
  have hh : Exposure.remaining (q.indexed (q.blockEdges J)) J ≤ Exposure.remaining R.graph q.final :=
    fun _ _ he => ⟨q.indexed_le (q.block_sub J) he.1,q.blocks.sub _ hj he.2.1,q.blocks.sub _ hj he.2.2⟩
  exact cluster_eq (mem_cluster.mpr ⟨q.blocks.sub _ hj hv,h.mono hh⟩)

namespace RegionalDirections
variable {q} {B : q.BlockTrees} {T : Labels q.final.card}
    (A : RegionalDirections B T) (G : Edges n)

def touched := hits R q.final (A.blockedSites G)
def pivot (D : ↥(A.touched G)) := occupant R q.final (A.blockedSites G) D
def edits := (A.touched G).attach.image (A.pivot G)

theorem pivot_info (D : ↥(A.touched G)) : A.pivot G D ∈ A.blockedSites G ∧
    cluster R.graph q.final (A.pivot G D) = D.val := by
  have h := (least_occupant R q.final (A.blockedSites G) D).choose_spec
  exact ⟨(mem_inter.mp h.1).2,h.2.1⟩

theorem pivot_least (D : ↥(A.touched G)) {V : Piece n}
    (hv : V ∈ A.blockedSites G) (hc : cluster R.graph q.final V = D.val) :
    firstResident (A.pivot G D) ≤ firstResident V :=
  (least_occupant R q.final (A.blockedSites G) D).choose_spec.2.2 V
    (mem_inter.mpr ⟨q.ordinary_final (A.blocked_info G hv).1,hv⟩) hc

theorem covered (hu : U ∈ A.blockedSites G) :
    ∃ V ∈ A.edits G, cluster R.graph q.final U = cluster R.graph q.final V := by
  have hv := q.ordinary_final (A.blocked_info G hu).1
  let D : ↥(A.touched G) := ⟨_,mem_image_of_mem _ (mem_inter.mpr ⟨hv,hu⟩)⟩
  exact ⟨A.pivot G D,mem_image_of_mem _ (mem_attach _ D),(A.pivot_info G D).2.symm⟩

theorem edits_sub : A.edits G ⊆ A.blockedSites G := by
  intro U hu
  obtain ⟨D,_,rfl⟩ := mem_image.mp hu
  exact (A.pivot_info G D).1

theorem selects_once (hu : U ∈ A.edits G) (hv : V ∈ A.edits G)
    (eq : cluster R.graph q.final U = cluster R.graph q.final V) : U = V := by
  obtain ⟨D,_,rfl⟩ := mem_image.mp hu
  obtain ⟨E,_,rfl⟩ := mem_image.mp hv
  rw [(A.pivot_info G D).2,(A.pivot_info G E).2] at eq
  exact congrArg (A.pivot G) (Subtype.ext eq)

theorem one_per_block (hj : J ∈ q.blocks.blocks) : (J ∩ A.edits G).card ≤ 1 :=
  card_le_one.mpr fun _ hu _ hv => A.selects_once G (mem_inter.mp hu).2 (mem_inter.mp hv).2
    (q.joined_block hj (mem_inter.mp hu).1 (mem_inter.mp hv).1)

theorem edited_here (hj : J ∈ q.blocks.blocks) (hu : U ∈ J ∩ A.edits G) :
    U ∈ A.blockedIn G J := by
  have h := A.edits_sub G (mem_inter.mp hu).2
  have ho := (A.blocked_info G h).1
  obtain ⟨D,hd,h⟩ := mem_biUnion.mp h
  have he := q.ordinary_unique hj hd (mem_inter.mp hu).1 (mem_inter.mp (A.in_block G D h)).1 ho
  rwa [he]

theorem edited_test (hj : J ∈ q.blocks.blocks) (hu : U ∈ J ∩ A.edits G) :
    J ∈ q.cyclic ∧ U ∈ q.ordinary ∧ Odd (crossings U G) ∧
    ∃ p t, Interior R.graph (q.indexed (q.portion T J)) J U p t := by
  have h := A.edited_here G hj hu
  rw [blockedIn] at h
  split at h
  next hc =>
    obtain ⟨hu,hn,V,hv⟩ := mem_filter.mp h
    obtain ⟨_,_,t,hi,_⟩ := q.options_mem.mp ((A.blocks J hc).dirs.tests_sub U hv)
    exact ⟨hc,(mem_inter.mp hu).2,Nat.not_even_iff_odd.mp hn,V,t,hi⟩
  simp at h

end RegionalDirections
end Bands.Region.Schedule

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} (a : Played P W)

theorem centers_eq (R) : a.centers R = (a.dirs R).edits (a.pairs.earlier R) := rfl

end Grid.PriceFamily.Played
end Reservations
