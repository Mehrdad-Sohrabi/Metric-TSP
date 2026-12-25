import Reservations.TreeEvents
import Reservations.Pricing

/-!
# Simultaneous single-exit reservations in Section 5

A local cut argument proves the graph hypothesis of the pricing theorem
for a laminar set of regions with their specified children. The retained
multigraph may contain parallel root copies.
-/

noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing

variable {n : ℕ} {ι : Type*} {c x : Vec n}

abbrev Shore (n : ℕ) := Finset (Fin n)

def localGraph (G : Edges n) (P : Shore n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | e ∈ G ∧ e ∈ internalEdges P}

def Spans (G : Edges n) (P : Shore n) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, (localGraph G P).Reachable a b

/-- Edges inside P which cross the child shore U. -/
def inner (P U : Shore n) : Finset (Label n) := cutEdges U ∩ internalEdges P

/-- Edges leaving P from a vertex of U. -/
def outer (P U : Shore n) : Finset (Label n) := betweenEdges U Pᶜ

theorem outer_eq {P U : Shore n} (hu : U ⊆ P) :
    outer P U = cutEdges U \ internalEdges P := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [outer, mem_betweenEdges_pair, mem_compl, mem_sdiff,
      mem_cutEdges_pair, mem_internalEdges_pair]
    have ha : a ∈ U → a ∈ P := @hu a
    have hb : b ∈ U → b ∈ P := @hu b
    by_cases hab : a = b
    · subst a; tauto
    · tauto

theorem outer_weight (x : Vec n) {P U : Shore n} (hu : U ⊆ P) :
    ∑ e ∈ outer P U, x e = pairSum x U Pᶜ :=
  sum_betweenEdges x (disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hu h))

/-- On a connected induced subgraph, two cuts agreeing on all present
internal edges agree on every pair of vertices of the region. -/
theorem cuts_agree {P S U : Shore n} {G : Edges n} (hG : Spans G P)
    (h : ∀ e ∈ G, e ∈ internalEdges P → (e ∈ cutEdges U ↔ e ∈ cutEdges S))
    (e : Label n) (he : e ∈ inner P U) : e ∈ cutEdges S := by
  classical
  let A := {v : Fin n | v ∈ U ↔ v ∈ S}
  have hsame (a b) (hadj : (localGraph G P).Adj a b) : a ∈ A ↔ b ∈ A := by
    have had : s(a,b) ∈ G ∧ s(a,b) ∈ internalEdges P := hadj.1
    have hh := h _ had.1 had.2
    rw [mem_cutEdges_pair, mem_cutEdges_pair] at hh
    change (a ∈ U ↔ a ∈ S) ↔ (b ∈ U ↔ b ∈ S)
    tauto
  have prop (a b : Fin n) (ha : a ∈ P) (hb : b ∈ P) (ha' : a ∈ A) : b ∈ A := by
    by_contra hh
    obtain ⟨p⟩ := hG _ ha _ hb
    obtain ⟨d, _, hd, hd'⟩ := p.exists_boundary_dart A ha' hh
    exact hd' ((hsame _ _ d.adj).mp hd)
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨hc,hi⟩ := mem_inter.mp he
    obtain ⟨_,ha,hb⟩ := mem_internalEdges_pair.mp hi
    have h' : (a ∈ U ↔ a ∈ S) ↔ (b ∈ U ↔ b ∈ S) :=
      ⟨prop _ _ ha hb, prop _ _ hb ha⟩
    rw [mem_cutEdges_pair] at hc ⊢
    tauto

/-- Every other chosen region is disjoint, is a proper descendant
contained on one side of the selected child, or is an ancestor with
the analogous property. -/
structure Hierarchy (D : Finset ι) (P U : ι → Shore n) : Prop where
  child : ∀ i ∈ D, U i ⊆ P i
  apart : ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
    Disjoint (P i) (P j) ∨
    (P j ⊂ P i ∧ (P j ⊆ U i ∨ Disjoint (P j) (U i))) ∨
    (P i ⊂ P j ∧ (P i ⊆ U j ∨ Disjoint (P i) (U j)))

theorem side_no_cross {P U : Shore n} (hh : P ⊆ U ∨ Disjoint P U)
    {e : Label n} (he : e ∈ internalEdges P) : e ∉ cutEdges U := by
  intro hc
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hc
  obtain ⟨_,hu',hv'⟩ := mem_internalEdges_pair.mp he
  rcases hh with h | h
  · exact mem_compl.mp hv (h hv')
  · exact disjoint_left.mp h hu' hu

variable {D : Finset ι} {P U : ι → Shore n} {reserved : ι → Label n}

theorem hierarchy_local (H : Hierarchy D P U)
    (hd : ∀ j ∈ D, reserved j ∈ inner (P j) (U j))
    (i : ι) (hi : i ∈ D) (j : ι) (hj : j ∈ D) (hne : i ≠ j)
    (hin : reserved j ∈ internalEdges (P i)) :
    (P j).card < (P i).card ∧ reserved j ∉ cutEdges (U i) := by
  obtain ⟨hcut,hj'⟩ := mem_inter.mp (hd j hj)
  rcases H.apart i hi j hj hne with h | ⟨hsmall,hside⟩ | ⟨_,hside⟩
  · exact (disjoint_left.mp (disjoint_internalEdges h) hin hj').elim
  · exact ⟨card_lt_card hsmall, side_no_cross hside hj'⟩
  · exact (side_no_cross hside hin hcut).elim

/-- A graph after all reservations. Every selected child has odd exterior
count in F, and all of its interior crossing copies have been set aside.
The remaining hypotheses concern the connected graph before reservations. -/
structure Ready (F : Edges n) (D : Finset ι) (P U : ι → Shore n)
    (reserved : ι → Label n) : Prop where
  hierarchy : Hierarchy D P U
  loopless : ∀ e ∈ F, ¬ e.IsDiag
  connected : (RecursiveTSP.Pricing.support (F + copies D reserved)).Connected
  localSpan : ∀ i ∈ D, Spans (F + copies D reserved) (P i)
  links : ∀ i ∈ D, reserved i ∈ inner (P i) (U i)
  clear : ∀ i ∈ D, ∀ e ∈ F, e ∉ inner (P i) (U i)
  exits : ∀ i ∈ D, Odd (Multiset.card (F.filter (fun e => e ∈ outer (P i) (U i))))

variable {F : Edges n}

theorem Ready.cut_odd (h : Ready F D P U reserved) (i : ι) (hi : i ∈ D) :
    Odd (crossings (U i) F) := by
  have heq : (F.filter fun e => e ∈ cutEdges (U i)) =
      (F.filter fun e => e ∈ outer (P i) (U i)) := by
    apply Multiset.filter_congr
    intro e he
    rw [outer_eq (h.hierarchy.child i hi), mem_sdiff]
    exact ⟨fun hc => ⟨hc, fun hp => h.clear i hi e he (mem_inter.mpr ⟨hc,hp⟩)⟩,
      fun hh => hh.1⟩
  rw [crossings, heq]
  exact h.exits i hi

/-- Resolving smaller regions first is valid even when the join uses
an edge in several allowed sets. -/
theorem Ready.ranked (h : Ready F D P U reserved) :
    RankedTests F D reserved (fun i => outer (P i) (U i)) U (fun i => (P i).card) := by
  refine ⟨h.connected, h.cut_odd, ?_⟩
  intro i hi S hiS hF hsmall e he hmiss
  have hin : e ∈ internalEdges (P i) := by
    change e ∉ outer (P i) (U i) at hmiss
    rw [outer_eq (h.hierarchy.child i hi)] at hmiss
    exact by_contra (fun h => hmiss (mem_sdiff.mpr ⟨he,h⟩))
  refine cuts_agree (h.localSpan i hi) ?_ e (mem_inter.mpr ⟨he,hin⟩)
  intro f hf hfP
  rcases Multiset.mem_add.mp hf with hf | hf
  · exact iff_of_false (fun h' => h.clear i hi f hf (mem_inter.mpr ⟨h',hfP⟩)) (hF f hf)
  obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
  by_cases heq : i = j
  · subst j
    exact iff_of_true (mem_inter.mp (h.links i hi)).1 hiS
  · obtain ⟨hlt,hno⟩ := hierarchy_local h.hierarchy h.links i hi j hj heq hfP
    exact iff_of_false hno (hsmall j hj hlt)

/-- The actual simultaneous tour inequality, with one credit c_e(1-b_i)
for each reserved crossing. -/
theorem Ready.tour (h : Ready F D P U reserved)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    TourAt c (cost c (F + copies D reserved) + lpCost c x / 2 -
      ∑ i ∈ D, c (reserved i) * (1 - pairSum x (U i) (P i)ᶜ)) := by
  have hdiag : ∀ i ∈ D, ¬ (reserved i).IsDiag := fun i hi =>
    (mem_internalEdges.mp (mem_inter.mp (h.links i hi)).2).1
  have hsum : (∑ i ∈ D, c (reserved i) * (1 - pairSum x (U i) (P i)ᶜ)) =
      ∑ i ∈ D, c (reserved i) * (1 - ∑ e ∈ outer (P i) (U i), x e) := by
    apply sum_congr rfl
    intro i hi
    rw [outer_weight x (h.hierarchy.child i hi)]
  rw [hsum]
  exact pricing_ranked hn hc hx F D reserved _ h.loopless hdiag h.ranked

end Reservations.Exterior.Exchange
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing

variable {n : ℕ} {c x : Vec n}

def count (G : Edges n) (D : Finset (Label n)) : ℕ :=
  Multiset.card (G.filter fun e => e ∈ D)

theorem single_region_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (G : Edges n) (P U : Shore n) (hu : U ⊆ P)
    (hg : (RecursiveTSP.Pricing.support G).Connected)
    (hl : ∀ e ∈ G, ¬ e.IsDiag) (hP : Spans G P)
    (hi : count G (inner P U) = 1) (ho : Odd (count G (outer P U))) :
    ∃ e ∈ G, e ∈ inner P U ∧
      TourAt c (cost c G + lpCost c x / 2 - c e * (1 - pairSum x U Pᶜ)) := by
  obtain ⟨e,he⟩ := Multiset.card_eq_one.mp hi
  have he' : e ∈ G.filter (fun f => f ∈ inner P U) := by
    rw [he]; exact Multiset.mem_singleton_self _
  obtain ⟨heg,hei⟩ := Multiset.mem_filter.mp he'
  refine ⟨e,heg,hei,?_⟩
  let F := G.erase e
  have hs : e ::ₘ F = G := Multiset.cons_erase heg
  have hfo : e ∉ outer P U := by
    rw [outer_eq hu]
    exact fun h => (mem_sdiff.mp h).2 (mem_inter.mp hei).2
  have hclear : ∀ f ∈ F, f ∉ inner P U := by
    apply Multiset.filter_eq_nil.mp
    apply Multiset.card_eq_zero.mp
    unfold count at hi
    rw [← hs, Multiset.filter_cons_of_pos _ hei, Multiset.card_cons] at hi
    omega
  have hexit : Odd (count F (outer P U)) := by
    unfold count at ho
    rw [← hs, Multiset.filter_cons_of_neg _ hfo] at ho
    exact ho
  let D : Finset Unit := {()}
  have hsum : F + copies D (fun _ => e) = G := by
    have hh : copies D (fun _ => e) = ({e} : Edges n) := by simp [copies, D]
    rw [hh, add_comm, Multiset.singleton_add, hs]
  have hr : Ready F D (fun _ => P) (fun _ => U) (fun _ => e) := by
    refine ⟨⟨fun _ _ => hu, fun i _ j _ ne => (ne (Subsingleton.elim i j)).elim⟩,
      ?_, ?_, ?_, fun _ _ => hei, fun _ _ => hclear, fun _ _ => hexit⟩
    · intro f hf
      exact hl f (by rw [← hs]; exact Multiset.mem_cons.mpr (Or.inr hf))
    · rw [hsum]; exact hg
    · intro _ _; rw [hsum]; exact hP
  have htour := hr.tour hn hc hx
  rw [hsum] at htour
  simpa [D] using htour

theorem no_reservation (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (G : Edges n) (hg : (RecursiveTSP.Pricing.support G).Connected)
    (hl : ∀ e ∈ G, ¬ e.IsDiag) : TourAt c (cost c G + lpCost c x / 2) := by
  let e := s((⟨0,by omega⟩ : Fin n),(⟨0,by omega⟩ : Fin n))
  have hr : Ready G (∅ : Finset Unit) (fun _ => ∅) (fun _ => ∅) (fun _ => e) := by
    refine ⟨⟨by simp, by simp⟩,hl,?_,by simp,by simp,by simp,by simp⟩
    simpa [copies] using hg
  simpa [copies] using hr.tour hn hc hx
end Reservations.Exterior.Exchange
namespace Reservations.Exterior.Trees
open Finset TSPGap RecursiveTSP.Pricing Exchange

variable {n : ℕ}

def sampled (T : Sample n) (a b : RootLabel n) : Edges (n+1) :=
  a.val ::ₘ b.val ::ₘ T.val.val.map (Sym2.map Fin.castSucc)

theorem sampled_cost (T : Sample n) (a b : RootLabel n) (c : Vec (n+1)) :
    cost c (sampled T a b) = sampleCost c T a b := by
  rw [cost, sampled, sampleCost, sum_eq_multiset_sum]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_map]
  change c a.val + (c b.val + (T.val.val.map (internal c)).sum) = _
  ring

theorem root_nondiag (a : RootLabel n) : ¬a.val.IsDiag :=
  (mem_filter.mp (cutEdges_subset_edgeFinset _ a.property)).2

theorem sampled_loopless (T : Sample n) (a b : RootLabel n) :
    ∀ e ∈ sampled T a b, ¬ e.IsDiag := by
  intro e he
  simp only [sampled, Multiset.mem_cons, Multiset.mem_map, mem_val] at he
  rcases he with rfl | rfl | ⟨z,hz,rfl⟩
  · exact root_nondiag a
  · exact root_nondiag b
  · rw [Sym2.isDiag_map (Fin.castSucc_injective n)]
    exact (mem_treeFamily.mp T.property).1 _ hz

theorem sampled_edge (T : Sample n) (a b : RootLabel n)
    {e : Edge n} (he : e ∈ T.val) :
    Sym2.map Fin.castSucc e ∈ sampled T a b :=
  Multiset.mem_cons.mpr (.inr (Multiset.mem_cons.mpr (.inr
    (Multiset.mem_map.mpr ⟨e,mem_val.mpr he,rfl⟩))))

theorem root_end (a : RootLabel n) :
    ∃ i : Fin n, a.val = s(Fin.last n,i.castSucc) := by
  obtain ⟨u,hu,v,hv,he⟩ := mem_cutEdges_iff''.mp a.property
  have hu' := mem_singleton.mp hu
  subst u
  have hv' : v ≠ Fin.last n := by simpa using hv
  obtain ⟨i,hi⟩ := Fin.eq_castSucc_of_ne_last hv'
  exact ⟨i, by rw [he,hi]⟩

theorem sampled_connected (T : Sample n) (a b : RootLabel n) :
    (RecursiveTSP.Pricing.support (sampled T a b)).Connected := by
  let G := RecursiveTSP.Pricing.support (sampled T a b)
  let H := SimpleGraph.fromEdgeSet (↑T.val : Set (Edge n))
  have hc : H.Connected := (mem_treeFamily.mp T.property).2.2
  let L : SimpleGraph.Hom H G := ⟨Fin.castSucc, by
    intro u v huv
    refine ⟨?_, (Fin.castSucc_injective n).ne huv.ne⟩
    exact sampled_edge T a b (e := s(u,v)) huv.1⟩
  obtain ⟨i,hi⟩ := root_end a
  have hr : G.Adj (Fin.last n) i.castSucc := by
    refine ⟨?_, (Fin.castSucc_ne_last i).symm⟩
    change s(Fin.last n,i.castSucc) ∈ sampled T a b
    rw [← hi]
    exact Multiset.mem_cons.mpr (.inl rfl)
  have all (u : Fin (n+1)) : G.Reachable (Fin.last n) u := by
    induction u using Fin.lastCases with
    | last => exact SimpleGraph.Reachable.refl _
    | cast j => exact hr.reachable.trans ((hc.preconnected i j).map L)
  exact ⟨fun u v => (all u).symm.trans (all v)⟩

theorem sampled_spans (T : Sample n) (a b : RootLabel n)
    (P : Shore n) (ht : InducesTreeOn P T.val) :
    Spans (sampled T a b) (P.image Fin.castSucc) := by
  let G := localGraph (sampled T a b) (P.image Fin.castSucc)
  let H := SimpleGraph.fromEdgeSet (↑(insidePart P T.val) : Set (Edge n))
  let L : SimpleGraph.Hom H G := ⟨Fin.castSucc, by
    intro u v huv
    have hi : s(u,v) ∈ insidePart P T.val := huv.1
    obtain ⟨ht',hend⟩ := mem_insidePart.mp hi
    have hne := (Fin.castSucc_injective n).ne huv.ne
    exact ⟨⟨sampled_edge T a b (e := s(u,v)) ht',
      mem_internalEdges_pair.mpr ⟨hne,
        mem_image_of_mem _ (hend u (Sym2.mem_mk_left _ _)),
        mem_image_of_mem _ (hend v (Sym2.mem_mk_right _ _))⟩⟩,hne⟩⟩
  intro u hu v hv
  obtain ⟨u',hu',rfl⟩ := mem_image.mp hu
  obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
  exact (ht.2.2 u' hu' v' hv').map L

end Reservations.Exterior.Trees
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
variable {n : ℕ} {c : Vec n}

/-- Candidate low-priced labels which stay on one side of the deleted cut. -/
def cheap (c : Vec n) (s : ℝ) (A : Shore n) :=
  (internalEdges A).filter (fun e => c e ≤ s)

def Available (c : Vec n) (s : ℝ) (A : Shore n) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, (edgeGraph (cheap c s A)).Reachable a b

def deficit (T : Finset (Label n)) (A : Shore n) : ℕ :=
  A.card - 1 - (internalEdges A ∩ T).card

/-- Complete the forest induced by the original sample using at most the
rank deficiency in new cheap labels. This handles the two distinct price
ceilings independently. -/
theorem complete_side {T : Finset (Label n)} (hT : IsSpanningTree n T)
    (A : Shore n) (hA : A.Nonempty) (s : ℝ) (hs : Available c s A) :
    ∃ R : Finset (Label n), R ⊆ cheap c s A ∧ R.card ≤ deficit T A ∧
      ∀ a ∈ A, ∀ b ∈ A, (edgeGraph ((internalEdges A ∩ T) ∪ R)).Reachable a b := by
  classical
  let O := internalEdges A ∩ T
  let E := O ∪ cheap c s A
  have hO : O ⊆ internalEdges A := inter_subset_left
  have hE : E ⊆ internalEdges A := union_subset hO (filter_subset _ _)
  have hoc : (edgeGraph O).IsAcyclic :=
    isAcyclic_of_subset inter_subset_right (isAcyclic_edgeGraph_of_isSpanningTree hT)
  obtain ⟨F,hOF,hFE,hac,hreach⟩ :=
    SimpleGraph.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
      (edgeGraph_mono (show O ⊆ E from subset_union_left)) hoc
  have hIF : O ⊆ F.edgeFinset := by
    have h := SimpleGraph.edgeFinset_mono hOF
    rwa [edgeFinset_edgeGraph (hO.trans (internalEdges_subset_edgeFinset _))] at h
  have hFI : F.edgeFinset ⊆ E := by
    have h := SimpleGraph.edgeFinset_mono hFE
    rwa [edgeFinset_edgeGraph (hE.trans (internalEdges_subset_edgeFinset _))] at h
  have hc : (edgeGraph T).Connected := hT.2.2
  have hg : (edgeGraph T ⊔ F).Connected := hc.mono le_sup_left
  obtain ⟨W,hFW,_,htree⟩ := hg.exists_isTree_le_of_le_of_isAcyclic le_sup_right hac
  have hw : IsSpanningTree n W.edgeFinset := by
    refine ⟨fun _ h => SimpleGraph.not_isDiag_of_mem_edgeFinset h, ?_, ?_⟩
    · have h := htree.card_edgeFinset
      rw [Fintype.card_fin] at h
      omega
    · rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      exact htree.connected
  have hsize : F.edgeFinset.card + 1 ≤ A.card :=
    (Nat.add_le_add_right (card_le_card (show F.edgeFinset ⊆ internalEdges A ∩ W.edgeFinset
      from subset_inter (hFI.trans hE) (SimpleGraph.edgeFinset_mono hFW))) 1).trans
        (card_internal_inter_add_one_le hw hA)
  refine ⟨F.edgeFinset \ O, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hf,ho⟩ := mem_sdiff.mp he
    exact (mem_union.mp (hFI hf)).resolve_left ho
  · rw [card_sdiff_of_subset hIF]
    change #F.edgeFinset - #O ≤ #A - 1 - #O
    omega
  · intro a ha b hb
    have hh : O ∪ (F.edgeFinset \ O) = F.edgeFinset := by
      rw [union_comm, sdiff_union_of_subset hIF]
    change (edgeGraph (O ∪ (F.edgeFinset \ O))).Reachable a b
    rw [hh, edgeGraph, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet, hreach]
    exact (hs a ha b hb).mono (edgeGraph_mono subset_union_right)

theorem repair_cost {A : Shore n} {s : ℝ} {R : Finset (Label n)}
    (hr : R ⊆ cheap c s A) : cost c R.val ≤ R.card * s := by
  rw [cost, ← sum_eq_multiset_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul R c s fun e he => (mem_filter.mp (hr he)).2

theorem inner_eq {P U : Shore n} (hu : U ⊆ P) : inner P U = betweenEdges U (P \ U) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [inner, mem_inter, mem_cutEdges_pair, mem_internalEdges_pair,
      mem_betweenEdges_pair, mem_sdiff]
    have ha : a ∈ U → a ∈ P := @hu a
    have hb : b ∈ U → b ∈ P := @hu b
    by_cases hab : a = b
    · subst a; tauto
    · tauto

theorem crossing_count {T : Finset (Label n)} {P U : Shore n}
    (ht : InducesTreeOn P T) (hu : U ⊆ P) (hU : U.Nonempty) (hV : (P \ U).Nonempty) :
    (inner P U ∩ T).card = deficit T U + deficit T (P \ U) + 1 := by
  have hd : Disjoint U (P \ U) := disjoint_sdiff_self_right
  have hp : U ∪ (P \ U) = P := by rw [union_comm, sdiff_union_of_subset hu]
  have hm := card_internal_union_inter hd T
  have hc := card_union_of_disjoint hd
  rw [hp] at hm hc
  have htu := card_internal_inter_add_one_le ht.1 hU
  have htv := card_internal_inter_add_one_le ht.1 hV
  have htp := (inducesTreeOn_iff_card ht.1 P).mp ht
  rw [inner_eq hu, deficit, deficit]
  omega

end Reservations.Exterior.Exchange
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing

variable {n : ℕ} {c x : Vec n} {G H : Edges n} {P U : Shore n}

/-- Replacing internal links by any other connected graph on the region
preserves global connectivity. -/
theorem replace_inside (hg : (RecursiveTSP.Pricing.support G).Connected)
    (hspan : Spans H P) (hkeep : ∀ e ∈ G, e ∉ internalEdges P → e ∈ H) :
    (RecursiveTSP.Pricing.support H).Connected := by
  let _ := hg.nonempty
  have edge (a b : Fin n) (h : (RecursiveTSP.Pricing.support G).Adj a b) :
      (RecursiveTSP.Pricing.support H).Reachable a b := by
    by_cases hi : s(a,b) ∈ internalEdges P
    · obtain ⟨_,ha,hb⟩ := mem_internalEdges_pair.mp hi
      exact (hspan a ha b hb).mono (by
        intro u v huv
        exact ⟨huv.1.1,huv.ne⟩)
    · have he : (RecursiveTSP.Pricing.support H).Adj a b := ⟨hkeep _ h.1 hi,h.ne⟩
      exact he.reachable
  refine ⟨?_⟩
  intro a b
  obtain ⟨p⟩ := hg.preconnected a b
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (edge _ _ h).trans ih

theorem join_sides (hu : U ⊆ P) {e : Label n} (he : e ∈ inner P U)
    (heH : e ∈ H) (hU : Spans H U) (hV : Spans H (P \ U)) : Spans H P := by
  have mono {A B : Shore n} (hs : A ⊆ B) : localGraph H A ≤ localGraph H B := by
    intro a b h
    exact ⟨⟨h.1.1,internalEdges_mono hs h.1.2⟩, h.ne⟩
  have heP := (mem_inter.mp he).2
  obtain ⟨u,hu',v,hv',rfl⟩ := mem_cutEdges_iff''.mp (mem_inter.mp he).1
  obtain ⟨hne,_,hv⟩ := mem_internalEdges_pair.mp heP
  have had : (localGraph H P).Adj u v := ⟨⟨heH,heP⟩,hne⟩
  have fromU (w : Fin n) (hw : w ∈ P) : (localGraph H P).Reachable u w := by
    by_cases h : w ∈ U
    · exact (hU u hu' w h).mono (mono hu)
    · exact had.reachable.trans ((hV v (mem_sdiff.mpr ⟨hv,mem_compl.mp hv'⟩)
        w (mem_sdiff.mpr ⟨hw,h⟩)).mono (mono sdiff_subset))
  exact fun a ha b hb => (fromU a ha).symm.trans (fromU b hb)

theorem retained_side {A : Shore n} {T R : Finset (Label n)} (s : ℝ)
    (_hA : A ⊆ P) (ha : A ⊆ U ∨ Disjoint A U)
    (hr : R ⊆ cheap c s A)
    (hc : ∀ a ∈ A, ∀ b ∈ A, (edgeGraph ((internalEdges A ∩ T) ∪ R)).Reachable a b)
    (ht : ∀ e ∈ T, e ∉ inner P U → e ∈ H) (hr' : ∀ e ∈ R, e ∈ H) :
    Spans H A := by
  intro a ha' b hb
  apply (hc a ha' b hb).mono
  intro u v huv
  obtain ⟨hm,hne⟩ := edgeGraph_adj.mp huv
  rcases mem_union.mp hm with h | h
  · obtain ⟨hi,hT⟩ := mem_inter.mp h
    have hn : s(u,v) ∉ inner P U := fun he => side_no_cross ha hi (mem_inter.mp he).1
    exact ⟨⟨ht _ hT hn,hi⟩,hne⟩
  · exact ⟨⟨hr' _ h,(mem_filter.mp (hr h)).1⟩,hne⟩

theorem edited_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {F : Edges n} {e : Label n} (hu : U ⊆ P) (he : e ∈ inner P U)
    (hg : (RecursiveTSP.Pricing.support (F + {e})).Connected)
    (hl : ∀ f ∈ F, ¬ f.IsDiag) (hs : Spans (F + {e}) P)
    (hclear : ∀ f ∈ F, f ∉ inner P U) (ho : Odd (count F (outer P U))) :
    TourAt c (cost c (F + {e}) + lpCost c x / 2 - c e * (1 - pairSum x U Pᶜ)) := by
  let D : Finset Unit := {()}
  have hsum : F + copies D (fun _ => e) = F + {e} := by simp [copies, D]
  have hr : Ready F D (fun _ => P) (fun _ => U) (fun _ => e) := by
    refine ⟨⟨fun _ _ => hu, fun i _ j _ ne => (ne (Subsingleton.elim i j)).elim⟩,
      hl, ?_, ?_, fun _ _ => he, fun _ _ => hclear, fun _ _ => ho⟩
    · rw [hsum]; exact hg
    · intro _ _; rw [hsum]; exact hs
  have htour := hr.tour hn hc hx
  rw [hsum] at htour
  simpa [D] using htour

theorem count_add (G H : Edges n) (D : Finset (Label n)) :
    count (G+H) D = count G D + count H D := by
  rw [count, Multiset.filter_add, Multiset.card_add, count, count]

theorem count_zero {G : Edges n} {D : Finset (Label n)} (h : ∀ e ∈ G, e ∉ D) :
    count G D = 0 := Multiset.card_eq_zero.mpr (Multiset.filter_eq_nil.mpr h)

end Reservations.Exterior.Exchange
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
variable {n : ℕ} {c x : Vec n}

/-- Both forests are completed once. Every possible crossing is valid
with these same repairs. The supplementary multiset W allows a second
root attachment, including a repeated label. -/
theorem exchange_forest (T : Finset (Label n)) (W : Edges n)
    (P U : Shore n) (ht : InducesTreeOn P T)
    (hu : U ⊆ P) (hU : U.Nonempty) (hV : (P \ U).Nonempty)
    (hw : ∀ e ∈ W, ¬e.IsDiag ∧ e ∉ inner P U)
    (s ρ : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ ρ)
    (low : Available c s U) (high : Available c ((1+ρ)*s) (P \ U)) :
    ∃ F : Edges n, (∀ e ∈ F, ¬e.IsDiag) ∧
      (∀ e ∈ F, e ∉ inner P U) ∧
      count F (outer P U) = count (T.val + W) (outer P U) ∧
      cost c F ≤ cost c (T.val + W) - cost c (inner P U ∩ T).val
        + (deficit T U : ℝ)*s + (deficit T (P \ U) : ℝ)*((1+ρ)*s) ∧
      ∀ e ∈ inner P U, (RecursiveTSP.Pricing.support (F + {e})).Connected ∧
        Spans (F + {e}) P := by
  let L := inner P U ∩ T
  let K := T \ L
  have hkept : K.val + L.val = T.val := by
    have heq : K.disjUnion L (show Disjoint K L from disjoint_sdiff_self_left) = T := by
      rw [disjUnion_eq_union]
      exact sdiff_union_of_subset inter_subset_right
    exact congrArg Finset.val heq
  obtain ⟨A,ha,hca,hra⟩ := complete_side ht.1 U hU s low
  obtain ⟨B,hb,hcb,hrb⟩ := complete_side ht.1 (P \ U) hV _ high
  let F := K.val + W + A.val + B.val
  have had (e) (he : e ∈ A.val) : e ∈ internalEdges U :=
    (mem_filter.mp (ha (mem_val.mp he))).1
  have hbd (e) (he : e ∈ B.val) : e ∈ internalEdges (P \ U) :=
    (mem_filter.mp (hb (mem_val.mp he))).1
  have hko : count L.val (outer P U) = 0 := by
    apply count_zero
    intro e he
    rw [outer_eq hu]
    exact fun hm => (mem_sdiff.mp hm).2 (mem_inter.mp (mem_inter.mp (mem_val.mp he)).1).2
  have hao : count A.val (outer P U) = 0 := by
    apply count_zero
    intro e he
    rw [outer_eq hu]
    exact fun hm => (mem_sdiff.mp hm).2 (internalEdges_mono hu (had e he))
  have hbo : count B.val (outer P U) = 0 := by
    apply count_zero
    intro e he
    rw [outer_eq hu]
    exact fun hm => (mem_sdiff.mp hm).2 (internalEdges_mono sdiff_subset (hbd e he))
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro e he
    simp only [F, Multiset.mem_add] at he
    rcases he with ((h|h)|h)|h
    · exact ht.1.1 _ (mem_sdiff.mp (mem_val.mp h)).1
    · exact (hw _ h).1
    · exact (mem_internalEdges.mp (had _ h)).1
    · exact (mem_internalEdges.mp (hbd _ h)).1
  · intro e he hei
    simp only [F, Multiset.mem_add] at he
    rcases he with ((h|h)|h)|h
    · obtain ⟨hm,hno⟩ := mem_sdiff.mp (mem_val.mp h)
      exact hno (mem_inter.mpr ⟨hei,hm⟩)
    · exact (hw _ h).2 hei
    · exact side_no_cross (.inl Subset.rfl) (had _ h) (mem_inter.mp hei).1
    · exact side_no_cross (.inr disjoint_sdiff_self_left) (hbd _ h) (mem_inter.mp hei).1
  · rw [← hkept]
    simp only [F, count_add, hko, hao, hbo, add_zero]
  · have hcostA := (repair_cost ha).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hca) hs)
    have hcostB := (repair_cost hb).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcb) (by positivity : 0 ≤ (1+ρ)*s))
    have heq := congrArg (cost c) hkept
    rw [cost_add] at heq
    change cost c F ≤ cost c (T.val + W) - cost c L.val + _ + _
    simp only [F, cost_add]
    linarith only [hcostA,hcostB,heq]
  · intro e he
    have keep (f) (hf : f ∈ T) (hn : f ∉ inner P U) : f ∈ F + {e} := by
      have hk : f ∈ K := mem_sdiff.mpr ⟨hf,fun hl => hn (mem_inter.mp hl).1⟩
      simp only [F, Multiset.mem_add, mem_val]
      exact .inl (.inl (.inl (.inl hk)))
    have sa : Spans (F + {e}) U := by
      refine retained_side s hu (.inl Subset.rfl) ha hra keep ?_
      intro f hf; simp [F, hf]
    have sb : Spans (F + {e}) (P \ U) := by
      refine retained_side _ sdiff_subset (.inr disjoint_sdiff_self_left) hb hrb keep ?_
      intro f hf; simp [F, hf]
    have hp : Spans (F + {e}) P :=
      join_sides hu he (by simp) sa sb
    refine ⟨?_,hp⟩
    have hconn : (RecursiveTSP.Pricing.support T.val).Connected := by
      apply ht.1.2.2.mono
      intro a b h
      exact ⟨mem_val.mpr h.1,h.ne⟩
    apply replace_inside hconn hp
    exact fun f hf hn => keep f (mem_val.mp hf) (fun h => hn (mem_inter.mp h).2)

end Reservations.Exterior.Exchange
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
variable {n : ℕ} {c x : Vec n}

/-- A full one-site exchange, allowing arbitrarily many original crossings.
An odd number of exterior labels suffices. Keep any one of the original
crossings for the parity reservation. -/
theorem site_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (T : Finset (Label n)) (W : Edges n) (P U : Shore n)
    (ht : InducesTreeOn P T) (hu : U ⊆ P) (hU : U.Nonempty) (hV : (P \ U).Nonempty)
    (hw : ∀ e ∈ W, ¬e.IsDiag ∧ e ∉ inner P U)
    (s ρ : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ ρ)
    (low : Available c s U) (high : Available c ((1+ρ)*s) (P \ U))
    (floor : ∀ e ∈ inner P U, s ≤ c e)
    (odd : Odd (count (T.val + W) (outer P U))) (hb : pairSum x U Pᶜ ≤ 1) :
    TourAt c (cost c (T.val + W) + lpCost c x / 2 -
      s * (1 - pairSum x U Pᶜ - ρ * (deficit T (P \ U) : ℝ))) := by
  obtain ⟨F,hl,hclear,hex,hcost,hnew⟩ := exchange_forest T W P U ht hu hU hV hw s ρ hs hr low high
  let L := inner P U ∩ T
  have hcount : L.card = deficit T U + deficit T (P \ U) + 1 :=
    crossing_count ht hu hU hV
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < L.card by omega)
  have hei := (mem_inter.mp he).1
  have hec := floor _ hei
  have hcostL : c e + ((deficit T U : ℝ) + deficit T (P \ U)) * s ≤ cost c L.val := by
    have hcard : (L.erase e).card = deficit T U + deficit T (P \ U) := by
      have := card_erase_add_one he
      omega
    have hsum : ∑ _ ∈ L.erase e, s ≤ ∑ f ∈ L.erase e, c f :=
      sum_le_sum fun f hf => floor _ (mem_inter.mp (mem_of_mem_erase hf)).1
    rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_add] at hsum
    rw [cost, ← sum_eq_multiset_sum, ← add_sum_erase _ _ he]
    exact add_le_add_right hsum _
  obtain ⟨hg,hp⟩ := hnew e hei
  obtain ⟨v,w,hham,hbound⟩ := edited_tour hn hc hx hu hei hg hl hp hclear (hex.symm ▸ odd)
  refine ⟨v,w,hham,hbound.trans ?_⟩
  rw [cost_add, show cost c {e} = c e by simp [cost]]
  have hgain := mul_le_mul_of_nonneg_right hec (sub_nonneg.mpr hb)
  unfold L at hcostL
  linarith only [hcost,hcostL,hgain]

end Reservations.Exterior.Exchange

namespace Reservations.Exterior.Trees
open Finset TSPGap RecursiveTSP.Pricing Exchange

variable {n : ℕ}

def liftLabel (n : ℕ) : Edge n ↪ Edge (n+1) :=
  ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective n)⟩

def firstAttachment (T : Sample n) (a : RootLabel n) :=
  insert a.val (T.val.map (liftLabel n))

theorem root_outside (P : Shore n) (a : RootLabel n) :
    a.val ∉ internalEdges (P.image Fin.castSucc) := by
  obtain ⟨i,hi⟩ := root_end a
  rw [hi, mem_internalEdges_pair]
  exact fun h => last_not_mem P h.2.1

theorem root_not_lift (T : Sample n) (a : RootLabel n) :
    a.val ∉ T.val.map (liftLabel n) := by
  intro h
  obtain ⟨e,_,he⟩ := mem_map.mp h
  apply root_outside univ a
  rw [← he, mem_internalEdges]
  constructor
  · rw [he]
    exact root_nondiag a
  · intro v hv
    obtain ⟨u,_,hu⟩ := Sym2.mem_map.mp hv
    exact mem_image.mpr ⟨u,mem_univ _,hu⟩

theorem attached_eq (T : Sample n) (a b : RootLabel n) :
    (firstAttachment T a).val + ({b.val} : Edges (n+1)) = sampled T a b := by
  rw [firstAttachment, insert_val_of_notMem (root_not_lift T a), map_val, sampled,
    Multiset.cons_add, add_comm _ ({b.val} : Edges (n+1)), Multiset.singleton_add]
  rfl

theorem attached_tree (T : Sample n) (a : RootLabel n) :
    IsSpanningTree (n+1) (firstAttachment T a) := by
  have he (e) : e ∈ sampled T a a ↔ e ∈ firstAttachment T a := by
    rw [← attached_eq, Multiset.mem_add, mem_val, Multiset.mem_singleton]
    exact ⟨fun h => h.elim id (fun he => he.symm ▸ mem_insert_self _ _), Or.inl⟩
  refine ⟨fun e h => sampled_loopless T a a e ((he e).mpr h), ?_, ?_⟩
  · rw [firstAttachment,card_insert_of_notMem (root_not_lift T a),card_map,
        (mem_treeFamily.mp T.property).2.1]
    have hp := (mem_treeFamily.mp T.property).2.2.nonempty
    obtain ⟨i⟩ := hp
    have := i.isLt
    omega
  · apply (sampled_connected T a a).mono
    intro u v h
    exact ⟨(he _).mp h.1,h.ne⟩

theorem attached_count (T : Sample n) (a : RootLabel n) (P : Shore n) :
    (internalEdges (P.image Fin.castSucc) ∩ firstAttachment T a).card =
      (internalEdges P ∩ T.val).card := by
  let S := P.image Fin.castSucc
  have he : internalEdges S ∩ firstAttachment T a =
      internalEdges S ∩ T.val.map (liftLabel n) := by
    ext e
    simp only [firstAttachment, mem_inter, mem_insert]
    constructor
    · rintro ⟨hi,h | h⟩
      · subst e
        exact (root_outside P a hi).elim
      · exact ⟨hi,h⟩
    · exact fun h => ⟨h.1,.inr h.2⟩
  rw [he]
  have hmap : internalEdges S = (internalEdges P).map (liftLabel n) := by
    change insideEdges (P.image Fin.castSucc) = (insideEdges P).map (liftLabel n)
    rw [inside_map, map_eq_image]
    rfl
  rw [hmap, ← map_inter, card_map]

theorem attached_induces (T : Sample n) (a : RootLabel n) (P : Shore n)
    (ht : InducesTreeOn P T.val) :
    InducesTreeOn (P.image Fin.castSucc) (firstAttachment T a) := by
  rw [inducesTreeOn_iff_card (attached_tree T a), attached_count,
    card_image_of_injective P (Fin.castSucc_injective n)]
  exact (inducesTreeOn_iff_card ht.1 P).mp ht

theorem attached_deficit (T : Sample n) (a : RootLabel n) (P : Shore n) :
    deficit (firstAttachment T a) (P.image Fin.castSucc) = deficit T.val P := by
  rw [deficit, deficit, attached_count, card_image_of_injective P (Fin.castSucc_injective n)]

end Reservations.Exterior.Trees
namespace Reservations.Exterior.Trees
open Finset TSPGap RecursiveTSP.Pricing Exchange

variable {n : ℕ} {c x : Vec (n+1)}

/-- A child with connected cheap graphs on both sides of its cut.
All cost comparisons concern original labels. -/
structure Candidate (c x : Vec (n+1)) where
  P : Shore n
  U : Shore n
  s : ℝ
  ρ : ℝ
  sub : U ⊆ P
  left : U.Nonempty
  right : (P \ U).Nonempty
  base : 0 ≤ s
  extra : 0 ≤ ρ
  low : Available c s (U.image Fin.castSucc)
  high : Available c ((1+ρ)*s) ((P \ U).image Fin.castSucc)
  floor : ∀ e ∈ inner (P.image Fin.castSucc) (U.image Fin.castSucc), s ≤ c e
  exterior : pairSum x (U.image Fin.castSucc) (P.image Fin.castSucc)ᶜ ≤ 1

namespace Candidate

variable (d : Candidate c x)

def b := pairSum x (d.U.image Fin.castSucc) (d.P.image Fin.castSucc)ᶜ

def exits (T : Sample n) (i j : RootLabel n) :=
  Exchange.count (sampled T i j) (outer (d.P.image Fin.castSucc) (d.U.image Fin.castSucc))

def reduction (T : Sample n) :=
  d.s * (1 - d.b - d.ρ * (deficit T.val (d.P \ d.U) : ℝ))

open Classical in
def reward (T : Sample n) (i j : RootLabel n) : ℝ :=
  if InducesTreeOn d.P T.val ∧ d.exits T i j = 1 then d.reduction T else 0

theorem proposal_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (T : Sample n) (i j : RootLabel n)
    (ht : InducesTreeOn d.P T.val) (hsole : d.exits T i j = 1) :
    TourAt c (sampleCost c T i j + lpCost c x / 2 - d.reduction T) := by
  let A := d.P.image Fin.castSucc
  let B := d.U.image Fin.castSucc
  have hab : A \ B = (d.P \ d.U).image Fin.castSucc :=
    (image_sdiff d.P d.U (Fin.castSucc_injective n)).symm
  have hsub : B ⊆ A := image_subset_image d.sub
  have hright : (A \ B).Nonempty := hab.symm ▸ (d.right.image Fin.castSucc)
  have hw : ∀ e ∈ ({j.val} : Edges (n+1)), ¬e.IsDiag ∧ e ∉ inner A B := by
    intro e he
    obtain rfl := Multiset.mem_singleton.mp he
    exact ⟨root_nondiag j,fun h => root_outside d.P j (mem_inter.mp h).2⟩
  have hodd : Odd (Exchange.count ((firstAttachment T i).val + {j.val}) (outer A B)) := by
    rw [attached_eq]
    change Odd (d.exits T i j)
    rw [hsole]
    exact odd_one
  have hh : Available c ((1+d.ρ)*d.s) (A \ B) := by rw [hab]; exact d.high
  have h := site_tour (by omega : 3 ≤ n+1) hc hx (firstAttachment T i) {j.val}
    A B (attached_induces T i d.P ht) hsub (d.left.image Fin.castSucc) hright hw
    d.s d.ρ d.base d.extra d.low hh d.floor hodd d.exterior
  rw [attached_eq, sampled_cost, hab, attached_deficit] at h
  exact h

theorem sample_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (T : Sample n) (i j : RootLabel n) :
    TourAt c (sampleCost c T i j + lpCost c x / 2 - max 0 (d.reward T i j)) := by
  have h0 : TourAt c (sampleCost c T i j + lpCost c x / 2) := by
    rw [← sampled_cost]
    exact no_reservation (by omega) hc hx _ (sampled_connected T i j) (sampled_loopless T i j)
  unfold reward
  split
  · rename_i h
    rcases le_total 0 (d.reduction T) with hpos | hneg
    · rw [max_eq_right hpos]
      exact d.proposal_tour hn hc hx T i j h.1 h.2
    · rw [max_eq_left hneg,sub_zero]; exact h0
  · simpa using h0

end Candidate

theorem splitMean_sub (hx : x ∈ subtourLP (n+1)) (q : Law (Sample n))
    (f g : Sample n → RootLabel n → RootLabel n → ℝ) :
    splitMean hx q (fun T a b => f T a b - g T a b) =
      splitMean hx q f - splitMean hx q g := by
  simp only [splitMean, Law.avg_sub]

/-- Any saving certified sample by sample yields a tour with at least
the mean saving. Here the law is exact, so there is no numerical loss. -/
theorem tour_from_sample_score (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (g : Sample n → RootLabel n → RootLabel n → ℝ)
    (hg : ∀ T i j, TourAt c (sampleCost c T i j + lpCost c x / 2 - g T i j)) :
    TourAt c (3/2 * lpCost c x - splitMean hx (asLaw μ) g) := by
  let r := rootLaw hx
  let q := asLaw μ
  let f := fun T i j => sampleCost c T i j - g T i j
  let F := fun T i => r.avg (f T i)
  let G := fun T => r.avg (F T)
  obtain ⟨T,_,hT⟩ := q.exists_below G
  obtain ⟨i,_,hi⟩ := r.exists_below (F T)
  obtain ⟨j,_,hj⟩ := r.exists_below (f T i)
  have h : f T i j ≤ splitMean hx q f := hj.trans (hi.trans hT)
  unfold f at h
  rw [splitMean_sub hx q (sampleCost c) g,
      split_mean_cost hx c q (asLaw_marginal μ)] at h
  obtain ⟨v,w,hw,hb⟩ := hg T i j
  refine ⟨v,w,hw,?_⟩
  unfold q at h
  linarith only [h,hb]

theorem Candidate.expected_tour (d : Candidate c x) (hn : 2 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) :
    TourAt c (3/2 * lpCost c x -
      splitMean hx (asLaw μ) (fun T i j => max 0 (d.reward T i j))) :=
  tour_from_sample_score hx μ _ (d.sample_tour hn hc hx)

end Reservations.Exterior.Trees
namespace Reservations.Exterior.Trees
open Finset TSPGap RecursiveTSP.Pricing Exchange
variable {n : ℕ} {c x : Vec (n+1)}

namespace Candidate
variable (d : Candidate c x)

def sole (i j : RootLabel n) (T : Finset (Edge n)) : Prop :=
  Exchange.count (({i.val} : Edges (n+1)) + {j.val} + T.val.map (Sym2.map Fin.castSucc))
    (outer (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)) = 1

theorem sole_iff (i j : RootLabel n) (T : Sample n) :
    d.sole i j T.val ↔ d.exits T i j = 1 := by
  rw [sole, exits, sampled, add_assoc, Multiset.singleton_add, Multiset.singleton_add]

theorem sole_outside (i j : RootLabel n) : OutsideDetermined d.P (d.sole i j) := by
  let D := outer (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)
  have heq (T : Finset (Edge n)) :
      Exchange.count (T.val.map (Sym2.map Fin.castSucc)) D =
      Exchange.count ((outsidePart d.P T).val.map (Sym2.map Fin.castSucc)) D := by
    have hparts : (insidePart d.P T).val + (outsidePart d.P T).val = T.val := by
      have hp : (insidePart d.P T).disjUnion (outsidePart d.P T)
          (disjoint_inside_outside d.P T T) = T := by
        rw [disjUnion_eq_union, union_parts]
      exact congrArg Finset.val hp
    have hz : Exchange.count ((insidePart d.P T).val.map (Sym2.map Fin.castSucc)) D = 0 := by
      apply count_zero
      intro e he
      obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp he
      have hin := (mem_insidePart.mp (mem_val.mp hf)).2
      intro h
      obtain ⟨u,_,v,hv,he⟩ := (mem_filter.mp h).2
      have hv' : v ∈ Sym2.map Fin.castSucc f := by rw [he]; exact Sym2.mem_mk_right _ _
      obtain ⟨w,hw,hw'⟩ := Sym2.mem_map.mp hv'
      exact mem_compl.mp hv (mem_image.mpr ⟨w,hin w hw,hw'⟩)
    rw [← hparts, Multiset.map_add, count_add,hz,zero_add]
  intro T T' h
  unfold sole
  rw [count_add, count_add _ (T'.val.map _),heq T,heq T',h]

end Candidate

theorem cond_edge_factor {y : Edge n → ℝ} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (P : Shore n) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (B : Finset (Edge n) → Prop) (hb : OutsideDetermined P B)
    (e : Edge n) (he : e ∈ internalEdges P) :
    μ.probEvent (fun T => e ∈ T ∧ B T ∧ InducesTreeOn P T) =
      conditionalEdge μ P e * μ.probEvent (fun T => B T ∧ InducesTreeOn P T) := by
  have hin : InsideDetermined P (fun T => e ∈ T) := by
    intro T T' h
    have hh : e ∈ insidePart P T ↔ e ∈ insidePart P T' := by rw [h]
    rw [mem_insidePart,mem_insidePart] at hh
    have he' := (mem_internalEdges.mp he).2
    exact ⟨fun h => (hh.mp ⟨h,he'⟩).1, fun h => (hh.mpr ⟨h,he'⟩).1⟩
  have hi := hμ.condIndep P _ _ hin hb hp
  unfold conditionalEdge
  field_simp at hi ⊢
  exact hi

open Classical in
def eventDeficit (P U : Shore n) (B : Finset (Edge n) → Prop) (T : Sample n) : ℝ :=
  if B T.val ∧ InducesTreeOn P T.val then (deficit T.val (P \ U) : ℝ) else 0

theorem cond_deficit_factor {y : Edge n → ℝ} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (P U : Shore n) (ho : (P \ U).Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    (B : Finset (Edge n) → Prop) (hb : OutsideDetermined P B) :
    (asLaw μ).avg (eventDeficit P U B) =
      ((((P \ U).card-1 : ℕ) : ℝ) -
        ∑ e ∈ internalEdges (P \ U), conditionalEdge μ P e) *
        μ.probEvent (fun T => B T ∧ InducesTreeOn P T) := by
  classical
  let V := P \ U
  let A := internalEdges V
  let k : ℝ := ((V.card-1 : ℕ) : ℝ)
  let J (T : Finset (Edge n)) := B T ∧ InducesTreeOn P T
  let I := fun T : Sample n => if J T.val then (1:ℝ) else 0
  let L := fun e (T : Sample n) => if e ∈ T.val ∧ J T.val then (1:ℝ) else 0
  have hpoint (T : Sample n) :
      eventDeficit P U B T =
        k * I T - ∑ e ∈ A, L e T := by
    by_cases h : J T.val
    · have hle : (A ∩ T.val).card ≤ V.card-1 := by
        have := card_internal_inter_add_one_le (mem_treeFamily.mp T.property) ho
        unfold A V; omega
      have hj : B T.val ∧ InducesTreeOn P T.val := h
      simp only [h, I, L, eventDeficit, hj, ite_true, and_true, mul_one]
      rw [sum_boole, filter_mem_eq_inter, deficit, Nat.cast_sub hle]
    · unfold J at h; simp [h,I,L,J,eventDeficit]
  have hi : (asLaw μ).avg I = μ.probEvent J := asLaw_event μ J
  have hl (e : Edge n) (he : e ∈ A) :
      (asLaw μ).avg (L e) = conditionalEdge μ P e * μ.probEvent J := by
    unfold L
    rw [asLaw_event μ (fun T => e ∈ T ∧ J T)]
    exact cond_edge_factor μ hμ P hp B hb e (internalEdges_mono sdiff_subset he)
  change (asLaw μ).avg (eventDeficit P U B) =
    (k - ∑ e ∈ A, conditionalEdge μ P e) * μ.probEvent J
  rw [funext hpoint, Law.avg_sub _ (fun T => k*I T) (fun T => ∑ e ∈ A, L e T),
    Law.avg_smul _ k I, hi, Law.avg_sum _ A L, sub_mul, sum_mul]
  exact congrArg (fun z => k * μ.probEvent J - z) (sum_congr rfl hl)

end Reservations.Exterior.Trees
namespace Reservations.Exterior

theorem Law.avg_swap {A B : Type*} [Fintype A] [Fintype B] (p : Law A) (q : Law B)
    (f : A → B → ℝ) :
    p.avg (fun a => q.avg (f a)) = q.avg (fun b => p.avg fun a => f a b) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

namespace Trees
open Finset TSPGap RecursiveTSP.Pricing Exchange
variable {n : ℕ} {c x : Vec (n+1)}

theorem split_reverse (hx : x ∈ subtourLP (n+1)) (q : Law (Sample n))
    (f : Sample n → RootLabel n → RootLabel n → ℝ) :
    splitMean hx q f = (rootLaw hx).avg (fun i =>
      (rootLaw hx).avg (fun j => q.avg (fun T => f T i j))) := by
  let r := rootLaw hx
  unfold splitMean
  rw [q.avg_swap r (fun T i => r.avg (f T i))]
  apply congrArg r.avg
  funext i
  exact q.avg_swap r (fun T => f T i)

namespace Candidate
variable (d : Candidate c x)

/-- Probability, including the two independent root choices, that the
region induces a tree and that this child has one exit. -/
def probability (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) : ℝ :=
  (rootLaw hx).avg (fun i => (rootLaw hx).avg (fun j =>
    μ.probEvent (fun T => d.sole i j T ∧ InducesTreeOn d.P T)))

theorem fixed_draw_reward (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hp : 0 < μ.probEvent (InducesTreeOn d.P)) (i j : RootLabel n) :
    (asLaw μ).avg (fun T => d.reward T i j) =
      d.s * (1 - d.b - d.ρ * repairs μ d.P d.U) *
        μ.probEvent (fun T => d.sole i j T ∧ InducesTreeOn d.P T) := by
  classical
  let J := fun T => d.sole i j T ∧ InducesTreeOn d.P T
  let I := fun T : Sample n => if J T.val then (1:ℝ) else 0
  have he (T : Sample n) : d.reward T i j =
      (d.s * (1 - d.b)) * I T -
        (d.s * d.ρ) * eventDeficit d.P d.U (d.sole i j) T := by
    unfold I J reward eventDeficit reduction
    by_cases h : InducesTreeOn d.P T.val <;> by_cases hs : d.exits T i j = 1 <;>
      simp [h, d.sole_iff i j T, hs]; ring
  have hi : (asLaw μ).avg I = μ.probEvent J := asLaw_event μ J
  rw [funext he, Law.avg_sub _ (fun T => d.s * (1-d.b) * I T)
      (fun T => d.s * d.ρ * eventDeficit d.P d.U (d.sole i j) T),
      Law.avg_smul _ _ I, hi, Law.avg_smul _ _ (eventDeficit d.P d.U (d.sole i j)),
      cond_deficit_factor μ hμ d.P d.U d.right hp _ (d.sole_outside i j)]
  unfold repairs J
  ring

/-- The exact factorization separates a proposal's probability from its
mean repair cost. It uses the conditional independence theorem at the
maximum-entropy limit. -/
theorem reward_factor (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (hp : 0 < μ.probEvent (InducesTreeOn d.P)) :
    splitMean hx (asLaw μ) d.reward =
      d.s * (1 - d.b - d.ρ * repairs μ d.P d.U) * d.probability hx μ := by
  rw [split_reverse, probability]
  simp_rw [d.fixed_draw_reward μ hμ hp]
  simp only [Law.avg_smul]

theorem mean_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (he : excess x d.P < 2) :
    TourAt c (3/2 * lpCost c x -
      d.s * (1 - d.b - d.ρ * repairs μ d.P d.U) * d.probability hx μ) := by
  have hp := tree_probability_pos hx μ d.P (d.left.mono d.sub) he
  rw [← d.reward_factor hx μ hμ hp]
  apply tour_from_sample_score hx μ
  intro T i j
  obtain ⟨v,w,hham,hb⟩ := d.sample_tour hn hc hx T i j
  exact ⟨v,w,hham,hb.trans (sub_le_sub_left (le_max_right _ _) _)⟩

end Candidate
end Trees
end Reservations.Exterior
namespace Reservations.Exterior.Trees
open TSPGap Finset
variable {n : ℕ} {x : Vec (n+1)}

theorem tree_cov {y : Edge n → ℝ} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (i j : Edge n) (hij : i ≠ j) :
    (asLaw μ).cov (Law.feature (flag n) i) (Law.feature (flag n) j) ≤ 0 := by
  have hnc := hμ.negCorrelation hij
  rw [← asLaw_event μ (fun T => i ∈ T ∧ j ∈ T), ← asLaw_event μ (fun T => i ∈ T),
      ← asLaw_event μ (fun T => j ∈ T)] at hnc
  have hf (e : Edge n) : Law.feature (flag n) e =
      (fun T : Sample n => if e ∈ T.val then (1:ℝ) else 0) := by
    funext T; by_cases h : e ∈ T.val <;> simp [Law.feature,flag,h]
  rw [hf i,hf j,Law.cov,sub_nonpos]
  have hid : (fun T : Sample n =>
      (if i ∈ T.val then (1:ℝ) else 0) * (if j ∈ T.val then 1 else 0)) =
      (fun T : Sample n => if i ∈ T.val ∧ j ∈ T.val then (1:ℝ) else 0) := by
    funext T
    by_cases hi : i ∈ T.val <;> by_cases hj : j ∈ T.val <;> simp [hi,hj]
  rw [hid]; exact hnc

/-- A second-moment singleton estimate for any set of internal-tree labels.
This does not use the stronger matrix certificate for competing children. -/
theorem singleton_probability {y : Edge n → ℝ} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (D : Finset (Edge n)) (hd : D ⊆ edgeFinset n) :
    (∑ e ∈ D, y e) * (1 - ∑ e ∈ D, y e) ≤
      μ.probEvent (fun T => (D ∩ T).card = 1) := by
  let q := asLaw μ
  let X := Law.feature (flag n)
  let N := fun T => ∑ e ∈ D, X e T
  have hm : q.avg N = ∑ e ∈ D, y e := by
    rw [show N = _ from rfl, q.avg_sum D X]
    exact sum_congr rfl fun e he => asLaw_marginal μ e (hd he)
  have hv : q.cov N N ≤ q.avg N := by
    rw [q.cov_sum D X N, q.avg_sum D X]
    apply sum_le_sum
    intro i hi
    rw [q.cov_comm (X i) N, q.cov_sum D X (X i), ← add_sum_erase _ _ hi]
    have off : ∑ j ∈ D.erase i, q.cov (X j) (X i) ≤ 0 :=
      sum_nonpos fun j hj => tree_cov μ hμ j i (mem_erase.mp hj).1
    have hdiag : q.cov (X i) (X i) ≤ q.avg (X i) := by
      have heq : (fun T => X i T * X i T) = X i := by
        funext T
        rcases Law.feature_binary (flag n) flag_binary i T with h | h <;> simp [X,h]
      rw [Law.cov,heq]
      exact sub_le_self _ (mul_self_nonneg _)
    linarith only [hdiag,off]
  let I := fun T : Sample n => if (D ∩ T.val).card = 1 then (1:ℝ) else 0
  have hp (T : Sample n) : 2 * N T - N T * N T ≤ I T := by
    have hcount : N T = ((D ∩ T.val).card : ℝ) := by
      unfold N X Law.feature flag
      simp only [apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one]
      rw [sum_boole,filter_mem_eq_inter]
    rw [hcount]
    unfold I
    split
    · rename_i h; rw [h]; norm_num
    · rename_i h
      by_cases hz : (D ∩ T.val).card = 0
      · rw [hz]; norm_num
      have h2 : (2:ℝ) ≤ (D ∩ T.val).card := by exact_mod_cast (by omega : 2 ≤ (D ∩ T.val).card)
      nlinarith
  have hmean := q.avg_mono hp
  rw [q.avg_sub (fun T => 2*N T) (fun T => N T * N T), q.avg_smul _ N] at hmean
  have hI : q.avg I = μ.probEvent (fun T => (D ∩ T).card = 1) :=
    asLaw_event μ (fun T => (D ∩ T).card = 1)
  rw [← hI, ← hm]
  unfold Law.cov at hv
  linarith only [hv,hmean]

end Reservations.Exterior.Trees
namespace Reservations.Exterior.Trees
open TSPGap Finset Exchange
variable {n : ℕ} {c x : Vec (n+1)}

/-- An unconditional union bound combines the singleton estimate on an
internal-tree label set with induced connectivity on the region. -/
theorem joint_singleton (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (P : Shore n) (hp : P.Nonempty)
    (D : Finset (Edge n)) (hd : D ⊆ edgeFinset n) :
    (∑ e ∈ D, internal x e) * (1 - ∑ e ∈ D, internal x e) - excess x P / 2 ≤
      μ.probEvent (fun T => (D ∩ T).card = 1 ∧ InducesTreeOn P T) := by
  classical
  have h : μ.probEvent (fun T => (D ∩ T).card = 1) + μ.probEvent (InducesTreeOn P) ≤
      1 + μ.probEvent (fun T => (D ∩ T).card = 1 ∧ InducesTreeOn P T) := by
    rw [probEvent_filter, probEvent_filter, probEvent_filter, sum_filter,
        sum_filter, sum_filter, ← μ.total, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro T _
    by_cases ha : (D ∩ T).card = 1 <;> by_cases hb : InducesTreeOn P T <;>
      simp [ha,hb,μ.prob_nonneg T]
  linarith only [h, singleton_probability μ hμ D hd, internal_probability hx μ P hp]

theorem Candidate.probability_nonneg (d : Candidate c x) (hx : x ∈ subtourLP (n+1))
    (μ : TreeDist n (internal x)) : 0 ≤ d.probability hx μ := by
  unfold Candidate.probability Law.avg
  refine sum_nonneg fun a _ => mul_nonneg ((rootLaw hx).nonneg _) ?_
  refine sum_nonneg fun b _ => mul_nonneg ((rootLaw hx).nonneg _) ?_
  exact sum_nonneg fun T _ => μ.prob_nonneg T

/-- One-region comparison with the entire cost of the repairs paid by the
two cut excesses and the exterior mass of the candidate. -/
theorem Candidate.excess_tour (d : Candidate c x) (hn : 2 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (he : excess x d.P < 2) :
    TourAt c (3/2 * lpCost c x -
      d.s * (1 - d.b - d.ρ * (1 - d.b + (excess x d.P + excess x d.U)/2)) *
        d.probability hx μ) := by
  obtain ⟨v,w,hw,hbound⟩ := d.mean_tour hn hc hx μ hμ he
  obtain ⟨_,hgain,heq⟩ := repair_mean hx μ hμ d.P d.U d.sub d.right he
  have hrep : repairs μ d.P d.U ≤ 1 - d.b + (excess x d.P + excess x d.U)/2 := by
    unfold Candidate.b
    linarith only [hgain,heq]
  refine ⟨v,w,hw,hbound.trans (sub_le_sub_left ?_ _)⟩
  apply mul_le_mul_of_nonneg_right _ (d.probability_nonneg hx μ)
  apply mul_le_mul_of_nonneg_left _ d.base
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hrep d.extra) _

end Reservations.Exterior.Trees
end
