import Reservations.SiteStopGeometry
import Reservations.HeadSpec
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Regional ownership of child-tree edges for stopping a restored tail
-/
noncomputable section
namespace Reservations.Assembly.Stop
open Finset TSPGap Classical RecursiveTSP Grid Bands.Schedules Laminar Purchase Purchase.Offer
open Cover Twins
set_option maxHeartbeats 60000
set_option maxRecDepth 900
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {C : ChildTrees d} {T : Finset (Label n)}
  {hn : 0 < n} {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

variable {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

theorem owned_region (hs : HeadSpec hn C (T := T) (keep := keep) (htop := htop) (hsingle := hsingle) heads) (R : d.Region)
    (e : ↥(C.tree R)) {P : Piece n} (hp : P ∈ R.children) :
    P ⊆ (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).owner.val := by
  let A := C.adj R e
  have ha : A.U ⊂ (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).owner.val := by
    have hu := (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).within false
    have hv := (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).within true
    rw [(hs.paid R e).1] at hu
    rw [(hs.paid R e).2.1] at hv
    refine ⟨hu,fun h => ?_⟩
    obtain ⟨w,hw⟩ := (R.mem_children.mp A.right).1.nonempty
    exact disjoint_left.mp A.sep (h (hv hw)) hw
  exact above_child_restrict d hn R A.left hp (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).owner ha

theorem owned_common (hs : HeadSpec hn C (T := T) (keep := keep) (htop := htop) (hsingle := hsingle) heads) (R : d.Region)
    (e f : ↥(C.tree R)) : (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).owner = (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,f⟩))).owner := by
  have le (a b : ↥(C.tree R)) : (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,a⟩))).owner ≤ (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,b⟩))).owner := by
    rw [(hs.paid R a).2.2]
    apply (((Ret d hn keep htop hsingle)).least_spec _ _).2
    exact union_subset (owned_region hs R b (C.adj R a).left)
      (owned_region hs R b (C.adj R a).right)
  exact le_antisymm (le e f) (le f e)

theorem paid_region (hs : HeadSpec hn C (T := T) (keep := keep) (htop := htop) (hsingle := hsingle) heads) (R : d.Region)
    (j : Fin (Fintype.card C.Edge)) {b : Bool}
    (h : (heads (Fin.castAdd (zeroEdges c T).card j)).side b ∈ R.children) :
    ∀ e : ↥(C.tree R), (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).owner =
      (heads (Fin.castAdd (zeroEdges c T).card j)).owner := by
  obtain ⟨⟨S,a⟩,rfl⟩ := (Fintype.equivFin C.Edge).surjective j
  have hS : S = R := by
    apply Grid.child_unique _ h
    cases b
    · rw [(hs.paid S a).1]; exact (C.adj S a).left
    rw [(hs.paid S a).2.1]; exact (C.adj S a).right
  subst S
  exact fun e => owned_common hs R e a

theorem incident (C : ChildTrees d) (R : d.Region) {P : Piece n} (hp : P ∈ R.children) :
    ∃ e : ↥(C.tree R), (C.adj R e).U = P ∨ (C.adj R e).V = P := by
  obtain ⟨a,rfl⟩ := R.kid_onto hp
  obtain ⟨Q,hQ,hne⟩ := Finset.exists_mem_ne (show 1 < R.children.card from R.two_children)
    (R.kid a)
  obtain ⟨b,rfl⟩ := R.kid_onto hQ
  have conn : (edgeGraph (C.tree R)).Reachable b a := by
    rw [(C.forest R).reach]
    exact R.full_reach b a
  have reach := (SimpleGraph.reachable_iff_reflTransGen _ _).mp conn
  rcases Relation.ReflTransGen.cases_tail reach with h|⟨v,_,hv⟩
  · exact absurd (congrArg R.kid h.symm) hne
  let e : ↥(C.tree R) := ⟨s(v,a),(edgeGraph_adj.mp hv).1⟩
  refine ⟨e,?_⟩
  have eq : s((C.ends R e).1,(C.ends R e).2) = s(v,a) := C.ends_mk R e
  rcases Sym2.eq_iff.mp eq with ⟨_,ha⟩|⟨ha,_⟩
  · exact .inr (congrArg R.kid ha)
  exact .inl (congrArg R.kid ha)
end Reservations.Assembly.Stop
