import Shift.Components

/-! # Listing exactly the available ordered pairs and principal components -/

namespace Reservations.ShiftMachine
open Finset Bands.Region RecursiveTSP.Price.Exposure

abbrev Proposal := (Node × Node) × Nodes

def remove (A : Node) (L : Nodes) := L.filter (fun B => B != A)
def rest (L : Nodes) (p : Node × Node) := remove p.2 (remove p.1 L)
def build (q : Cells.Query) (L : Nodes) (p : Node × Node) (a : Node) : Proposal :=
  (p,gather q (rest L p) a)

def pairs (L : Nodes) := L.flatMap (fun U => L.map fun V => (U,V))
def triples (q : Cells.Query) (L : Nodes) :=
  (pairs L).flatMap fun p => (rest L p).map (build q L p)

def viable (q : Cells.Query) (r : Proposal) :=
  link q r.1.1 r.1.2 && touch q r.1.1 r.2 && touch q r.1.2 r.2

def proposals (q : Cells.Query) (L : Nodes) := (triples q L).filter (viable q)

def interpret (n : ℕ) (L : Nodes) (p : Proposal) : Step n :=
  ⟨family n L,decode n p.1.1,decode n p.1.2,family n p.2⟩

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {q : Cells.Query} {R : Bands.Region d} {L : Nodes} {U V A : Node}

lemma remove_family (hL : ValidNodes n L) (hU : Valid n U) :
    family n (remove U L) = (family n L).erase (decode n U) := by
  ext w
  rw [mem_erase,mem_family,mem_family]
  constructor
  · rintro ⟨W,hw,rfl⟩
    obtain ⟨hm,hne⟩ := List.mem_filter.mp hw
    exact ⟨fun he => (bne_iff_ne.mp hne) (decode_inj (hL _ hm) hU he),⟨W,hm,rfl⟩⟩
  · rintro ⟨hne,W,hw,rfl⟩
    exact ⟨W,List.mem_filter.mpr ⟨hw,bne_iff_ne.mpr (fun he => hne (congrArg _ he))⟩,rfl⟩

lemma rest_family (hL : ValidNodes n L) (hU : U ∈ L) (hV : V ∈ L) :
    family n (rest L (U,V)) =
      ((family n L).erase (decode n U)).erase (decode n V) := by
  have hs : ValidNodes n (remove U L) := fun _ h => hL _ (List.mem_filter.mp h).1
  exact (remove_family hs (hL _ hV)).trans (congrArg (fun s => s.erase (decode n V))
    (remove_family hL (hL _ hU)))

lemma rest_sublist (L : Nodes) (p : Node × Node) : (rest L p).Sublist L :=
  List.filter_sublist.trans List.filter_sublist

lemma valid_rest (hL : ValidNodes n L) (p : Node × Node) : ValidNodes n (rest L p) :=
  fun _ h => hL _ ((rest_sublist _ _).subset h)

lemma build_component (hq : Context q R) (hL : ValidNodes n L)
    (hU : U ∈ L) (hV : V ∈ L) (hA : A ∈ rest L (U,V)) :
    family n (gather q (rest L (U,V)) A) =
      component R.graph ((family n L).erase (decode n U)) (decode n V) (decode n A) := by
  ext w
  rw [gather_spec hq (valid_rest hL _) hA,rest_family hL hU hV,mem_component]

lemma pairs_iff {p : Node × Node} : p ∈ pairs L ↔ p.1 ∈ L ∧ p.2 ∈ L := by
  rcases p with ⟨u,v⟩
  simp [pairs,List.mem_flatMap,List.mem_map]

lemma triples_iff {p : Proposal} :
    p ∈ triples q L ↔ p.1.1 ∈ L ∧ p.1.2 ∈ L ∧
      ∃ a ∈ rest L p.1, gather q (rest L p.1) a = p.2 := by
  rcases p with ⟨⟨U,V⟩,C⟩
  rw [triples,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    obtain ⟨hp',rfl⟩ := Prod.mk.inj he
    subst p
    exact ⟨(pairs_iff.mp hp).1,(pairs_iff.mp hp).2,a,ha,rfl⟩
  · rintro ⟨hu,hv,a,ha,he⟩
    exact ⟨(U,V),pairs_iff.mpr ⟨hu,hv⟩,List.mem_map.mpr ⟨a,ha,Prod.ext rfl he⟩⟩

lemma viable_iff (hq : Context q R) (hL : ValidNodes n L)
    {p : Proposal} (hp : p ∈ triples q L) :
    viable q p = true ↔
      R.graph.Adj (decode n p.1.1) (decode n p.1.2) ∧
      (∃ b ∈ family n p.2,R.graph.Adj (decode n p.1.1) b) ∧
      (∃ b ∈ family n p.2,R.graph.Adj (decode n p.1.2) b) := by
  obtain ⟨hu,hv,a,ha,he⟩ := triples_iff.mp hp
  have hc : ValidNodes n p.2 := he ▸ valid_reach q (valid_rest hL _) ha _
  rw [viable,Bool.and_eq_true,Bool.and_eq_true,link_iff hq (hL _ hu) (hL _ hv),
    touch_iff hq (hL _ hu) hc,touch_iff hq (hL _ hv) hc,and_assoc]

theorem proposals_sound (hq : Context q R) (hL : ValidNodes n L)
    (hsub : family n L ⊆ R.children) {p : Proposal} (hp : p ∈ proposals q L) :
    (interpret n L p).Available R := by
  obtain ⟨hp,ht⟩ := List.mem_filter.mp hp
  obtain ⟨hlink,htu,htv⟩ := (viable_iff hq hL hp).mp ht
  obtain ⟨hu,hv,a,ha,he⟩ := triples_iff.mp hp
  refine ⟨hsub,decode_mem n hu,decode_mem n hv,hlink,⟨decode n a,?_,?_⟩,htu,htv⟩
  · change decode n a ∈ ((family n L).erase (decode n p.1.1)).erase (decode n p.1.2)
    rw [← rest_family hL hu hv]
    exact decode_mem n ha
  · exact (congrArg (family n) he.symm).trans (build_component hq hL hu hv ha)

theorem proposals_complete (hq : Context q R) (hL : ValidNodes n L)
    {s : Step n} (he : s.live = family n L) (hs : s.Available R) :
    ∃ p ∈ proposals q L, interpret n L p = s := by
  obtain ⟨U,hU,hue⟩ := mem_family.mp (he ▸ hs.left)
  obtain ⟨V,hV,hve⟩ := mem_family.mp (he ▸ hs.right)
  obtain ⟨a,ha,hC⟩ := hs.comp
  have ha' : a ∈ family n (rest L (U,V)) := by
    rw [rest_family hL hU hV,hue,hve,← he]
    exact ha
  obtain ⟨A,hA,hae⟩ := mem_family.mp ha'
  let p := build q L (U,V) A
  have ht : p ∈ triples q L := triples_iff.mpr ⟨hU,hV,A,hA,rfl⟩
  have hc : family n p.2 = s.C := by
    change family n (gather _ _ _) = _
    rw [build_component hq hL hU hV hA,hae,hue,hve,← he,hC]
  have hv : viable q p = true := by
    rw [viable_iff hq hL ht,hc]
    change R.graph.Adj (decode n U) (decode n V) ∧ _ ∧ _
    simp only [p,build,hue,hve]
    exact ⟨hs.adj,hs.touchU,hs.touchV⟩
  refine ⟨p,List.mem_filter.mpr ⟨ht,hv⟩,?_⟩
  change Step.mk (family n L) (decode n U) (decode n V) (family n p.2) = s
  rw [hc,hue,hve,← he]

end Reservations.ShiftMachine
