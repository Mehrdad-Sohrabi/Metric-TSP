import Reservations.SiteNextPaths
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# A test on the original graph for the two connector shores

Only the graph edges outside the still unprocessed displacements
are needed. The tested member can use every final contact on its
shore. The partner only needs its own anchor on the other shore.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem final_links {Y : Piece (n+1)}
    (contacts : ∀ A ∈ L.finalContactsAt i (L.U i), A ⊆ Y)
    {f : Label (n+1)} (hf : f ∈ L.finalLabels i (L.U i)) : Links (L.U i) Y f := by
  obtain ⟨A,hA,hf⟩ := mem_biUnion.mp hf
  obtain ⟨u,hu,v,hv,h⟩ := (mem_filter.mp (mem_inter.mp hf).1).2
  exact ⟨u,hu,v,contacts A hA hv,h⟩

theorem anchor_to {A Y : Piece (n+1)} (X : L.Anchor i A (anchorMass L i))
    (sub : X.A ⊆ Y) :
    Links A Y (L.anchorLink (L.final_sub _ _ X.final)) := by
  have h := (L.anchorLink_spec (L.final_sub _ _ X.final)).1
  obtain ⟨u,hu,v,hv,h⟩ := (mem_filter.mp (mem_inter.mp h).1).2
  exact ⟨u,hu,v,sub hv,h⟩

namespace Selection
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)

theorem before_edge (j : Fin B.sites.card) {f : Label (n+1)}
    (h : f ∈ W.plan.G) (avoid : ∀ i ∈ B.sites, B.pick j ≤ i → f ≠ B.edge i) :
    f ∈ (B.family full).previous j := by
  rw [B.split] at h
  rcases Multiset.mem_add.mp h with h|h
  · exact Multiset.mem_add.mpr (.inl h)
  obtain ⟨k,_,eq⟩ := mem_copies.mp h
  have lt : B.pick k < B.pick j := lt_of_not_ge (fun le => avoid _ (B.mem k) le eq.symm)
  exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,lt⟩,eq⟩))

theorem past_frame (j : Fin B.sites.card) {f : Label (n+1)}
    (h : f ∈ (B.family full).previous j) :
    f ∈ (B.family full).frame j :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))

theorem shores (j : Fin B.sites.card) {X Y : Piece (n+1)}
    (hu : Joined ((B.family full).previous j) (L.U (B.pick j)))
    (hv : Joined ((B.family full).previous j) (L.V (B.pick j)))
    (hx : Joined ((B.family full).previous j) X)
    (hy : Joined ((B.family full).previous j) Y)
    (contacts : ∀ A ∈ L.finalContactsAt (B.pick j) (L.U (B.pick j)), A ⊆ X)
    (mate : (B.second full j).A ⊆ Y)
    (between : Links X Y (B.edge (B.pick j))) :
    (B.family full).Crossing j := by
  let N := (B.family full).frame j
  have sub : ∀ f ∈ (B.family full).previous j, f ∈ N :=
    fun _ h => B.past_frame full j h
  have pair : W.plan.a (B.pick j) ∈ N :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))))
  have fixed : B.rightLink full j ∈ N := Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))
  have pp := W.plan.pair (B.pick j)
  rw [W.left,W.right] at pp
  have partners := joined_union_link (joined_mono hu sub) (joined_mono hv sub) pair pp
  have tube : Joined N ((L.U (B.pick j) ∪ L.V (B.pick j)) ∪ Y) := by
    apply joined_union_link partners (joined_mono hy sub) fixed
    obtain ⟨v,hv,y,hy,h⟩ := anchor_to (B.second full j) mate
    exact ⟨v,mem_union_right _ hv,y,hy,h⟩
  refine ⟨_,_,tube,joined_mono hx sub,?_,?_,?_⟩
  · obtain ⟨u,hu,x,hx,h⟩ := anchor_to (B.first full j) (contacts _ (B.first full j).final)
    exact ⟨u,mem_union_left _ (mem_union_left _ hu),x,hx,h⟩
  · obtain ⟨x,hx,y,hy,h⟩ := between
    exact ⟨y,mem_union_right _ hy,x,hx,h.trans Sym2.eq_swap⟩
  intro f hf
  obtain ⟨u,hu,x,hx,h⟩ := final_links contacts hf
  exact ⟨u,mem_union_left _ (mem_union_left _ hu),x,hx,h⟩

end Selection
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Selection.shores
