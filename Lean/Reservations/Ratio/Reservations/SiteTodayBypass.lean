import Reservations.SiteTodayBlock
/-!
# Simultaneous removal of represented attachments (§11)

Delete every ordinary attachment into a block reached directly by
a cheap contact of its own represented member. Its two endpoints are
joined through the mate, the spoke forest and the original block.
The needed connection inside a block uses only lower levels and
strictly smaller ordinary stages, so the deletions are simultaneous.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2800000
set_option maxRecDepth 9600
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {D : Finset (Piece n)} {a : Label n} {i : Fin L.m} {V : Piece n}
  {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Y : ℤ → Piece n → Labels n} {N : Edges n}
local notation "ℱ" => family J A hh hc hT

def discard (J : Finset ℤ) (A : ∀ j, Board L j) (h : ℝ) (a : Label n) : Prop :=
  ∃ i, bypass J A h i a

theorem skip_possible (sp : potential J A h a) : discard J A h a := by
  obtain ⟨j,hj,⟨i,V⟩,he,cheap,rfl⟩ := sp
  obtain ⟨hi,hv⟩ := (A j).P.mem_contacts.mp he
  obtain ⟨D,block,inside⟩ := L.block_of_child ((A j).P.sub i hi hv)
  obtain ⟨u,w,_⟩ := (A j).point_spec he
  exact ⟨i,(A j).stage he,D,block,⟨j,hj,V,inside,he,cheap⟩,
    mem_cutEdges_pair.mpr (.inl ⟨mem_biUnion.mpr ⟨V,inside,u⟩,
      disjoint_left.mp (block.away ((A j).P.ends _ hi).mem.2) w⟩)⟩

omit [NeZero n] in
theorem claimed (bad : bypass J A h i a) : i ∈ used J A hh := by
  obtain ⟨_,D,_,⟨j,hj,V,_,mem,cheap⟩,_⟩ := bad
  exact mem_biUnion.mpr ⟨j,hj,(used_iff A hh).mpr ⟨(i,V),mem,cheap,rfl⟩⟩

theorem mate_not_discarded (W : Realized L T) (i : Fin L.m) :
    ¬discard J A h (W.plan.a i) := by
  rintro ⟨l,bad⟩
  have eq := Fin.ext (Nat.succ.inj (bad.1.symm.trans (W.mate i).1))
  subst l
  exact bypass_not_mate J A W bad

theorem retained_active (v : Valid (ℱ) Y) (tree : a ∈ T) (pos : 0 < L.stage a) :
    a ∈ (ℱ).edited Y := by
  refine Multiset.mem_add.mpr (.inl (mem_val.mpr (mem_sdiff.mpr ⟨tree,?_⟩)))
  intro gone
  obtain ⟨j,hj,gone⟩ := mem_biUnion.mp gone
  obtain ⟨K,hK,drop⟩ := mem_biUnion.mp gone
  have scheduled : K ∈ (A j).due hh := (selects J A hh hc hT j) ▸ hK
  have z := Board.at_location scheduled
  exact pos.ne' (z.stable (window d j hh) (mem_inter.mp (mem_sdiff.mp drop).1).2
    (v.removed_band hj hK drop))

namespace Level
variable (Q : Level J A hh hc hT Y j N) (W : Realized L T)
include Q

theorem block_reached (block : L.Block i D) (lev : (L.site i).level = j)
    (prior : ∀ u v : Fin n, s(u,v) ∈ T → d.band s(u,v) = d.s j →
      L.stage s(u,v) ≤ i.val → (support N).Reachable u v) :
    Joined N (D.biUnion id) := by
  intro a ha b hb
  have path : (edgeGraph (T ∩ L.pre i)).Reachable a b := by
    rw [hT.prefix_reach _ (L.pre_down _)]
    exact block_pre block ha hb
  refine transport path ?_
  intro u v h
  obtain ⟨mem,pre⟩ := mem_inter.mp h
  have test := (mem_filter.mp pre).2
  rw [lev] at test
  rcases test with low|⟨same,st⟩
  · exact Q.low u v (d.band_lt.mp low)
  exact prior _ _ mem same st

theorem bypass_reached {u v : Fin n} (bad : bypass J A h i s(u,v))
    (band : d.band s(u,v) = d.s j) (mate : W.plan.a i ∈ N)
    (prior : ∀ u v : Fin n, s(u,v) ∈ T → d.band s(u,v) = d.s j →
      L.stage s(u,v) ≤ i.val → (support N).Reachable u v) : (support N).Reachable u v := by
  obtain ⟨stage,D,block,⟨l,hl,V,hV,edge,cheap⟩,cross⟩ := bad
  have lev := d.strict_price.injective ((L.stage_spec stage).1.1.symm.trans band)
  have site := ((A l).P.mem_contacts.mp edge).1
  have same : l = j := ((A l).level _ site).symm.trans lev
  subst l
  have pc := Q.block_reached block lev prior
  have left := L.U_cell i
  have right := L.V_cell i
  rw [lev] at left right
  have members : Joined N (L.U i ∪ L.V i) :=
    union_join (Q.low.joined left) (Q.low.joined right) (Slot.original W i).pair mate
  let p := (A j).point (i,V)
  have attach : (support N).Reachable p.1 p.2 := Q.contact hl edge cheap
  obtain ⟨inside,outside,_⟩ := (A j).point_spec edge
  have inD : p.1 ∈ D.biUnion id := mem_biUnion.mpr ⟨V,hV,inside⟩
  have inM : p.2 ∈ L.U i ∪ L.V i := by
    rcases (A j).P.ends i site with ⟨_,eq⟩|⟨_,eq⟩
    · exact mem_union_right _ (eq ▸ outside)
    exact mem_union_left _ (eq ▸ outside)
  obtain ⟨E,hE,link⟩ := block.meets stage cross
  have inc : E ⊆ L.U i ∪ L.V i := by
    rcases mem_insert.mp hE with rfl|h
    · exact subset_union_left
    obtain rfl := mem_singleton.mp h
    exact subset_union_right
  rcases mem_betweenEdges_pair.mp link with ⟨uE,vD⟩|⟨vE,uD⟩
  · exact ((members u (inc uE) p.2 inM).trans attach.symm).trans (pc p.1 inD v vD)
  exact ((pc u uD p.1 inD).trans attach).trans (members p.2 inM v (inc vE))

include W in
theorem after_omissions (r : ℕ)
    (ordinary : ∀ a ∈ T, a ∈ (ℱ).edited Y → d.band a = d.s j → L.stage a ≤ r →
      ¬discard J A h a → a ∈ N) :
    ∀ u v : Fin n, s(u,v) ∈ T → d.band s(u,v) = d.s j → L.stage s(u,v) ≤ r →
      (support N).Reachable u v := by
  induction r with
  | zero =>
    intro u v mem band st
    apply Q.replace mem band
    intro kept _
    exact reach_of_mem (ordinary _ mem kept band st (fun ⟨_,bad⟩ => by have := bad.1;omega))
  | succ r ih =>
    intro u v mem band st
    apply Q.replace mem band
    intro kept _
    by_cases out : discard J A h s(u,v)
    · obtain ⟨i,bad⟩ := out
      have hi := bad.1
      have mate := (W.mate i).1
      have lev := d.strict_price.injective ((L.stage_spec hi).1.1.symm.trans band)
      have saved : W.plan.a i ∈ N := ordinary _ (W.in_tree i).1
        (retained_active Q.valid (W.in_tree i).1 (by omega))
        ((L.stage_spec mate).1.1.trans (congrArg d.s lev)) (by omega) (mate_not_discarded W i)
      refine Q.bypass_reached W bad band saved ?_
      intro a b tree same small
      exact ih (fun _ h keep eq low => ordinary _ h keep eq (Nat.le_succ_of_le low))
        a b tree same (by omega)
    exact reach_of_mem (ordinary _ mem kept band st out)

end Level
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Level.after_omissions
