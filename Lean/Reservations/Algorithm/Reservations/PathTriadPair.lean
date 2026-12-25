import Reservations.PathTriadDebit

/-!
# Local mass comparison at a double failure
When neither failed edge exceeds unit mass, the signed sum of the
deficits is paid by the incidence and the actual attachment. If one
exceeds one, only the other edge can cost a positive amount.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.SingleLink
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {B : q.BlockTrees}

variable (L : q.SingleLink H T J U W)
include L

theorem contact_face (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ usable R.graph J U) : face x U V ≤ q.loss U + q.extra U + Column.f := by
  have hi := single_le_sum (s:= usable R.graph J U) (f:=surcharge x) (fun _ _ => surcharge_nn _) hv
  have hh := q.extra_le L.triad.rel.1 L.hu (mem_inter.mp hu).2
  linarith only [hi,hh,q.raw_deficit hx hq L.triad.rel.1 hu hv]

theorem pair_faces (hx : x ∈ subtourLP n) (hq : q.Full)
    (hd : 2 ≤ (H \ q.trialEdges T J).card) (hB : H = B.heavy J)
    (hc : B.completionCap J < 1) :
    (∑ e ∈ H \ q.trialEdges T J, (1-q.cap e)) ≤ q.loss U + q.extra U + B.completionCap J ∨
    ((∑ e ∈ H \ q.trialEdges T J, (1-q.cap e)) ≤ q.loss U + q.extra U + Column.f ∧
      ∃ e ∈ H \ q.trialEdges T J, 1 < Incidence.mass x q.U e) := by
  obtain ⟨hu,he⟩ := L.double hd
  have hc' : (H \ q.trialEdges T J).card = 2 :=
    le_antisymm (he.symm ▸ q.ordinary_small L.triad.rel.1 L.base L.hu (mem_inter.mp hu).2) hd
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp hc'
  have ha : a ∈ q.linksAt H U := he ▸ eq.symm ▸ mem_insert_self _ _
  have hb : b ∈ q.linksAt H U := he ▸ eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨V,hv,ha',hv'⟩ := q.linksAt_other (L.base.sub.trans inter_subset_right) ha
  obtain ⟨Z,hz,hb',hz'⟩ := q.linksAt_other (L.base.sub.trans inter_subset_right) hb
  have hn : V ≠ Z := by
    intro h
    apply ne
    apply Sym2.map.injective q.U_inj
    rw [hv',hz',h]
  have hV := q.basis_core L.triad.rel.1 L.base ha'
  have hZ := q.basis_core L.triad.rel.1 L.base hb'
  have hvz : usable R.graph J U = {V,Z} := by
    refine (eq_of_subset_of_card_le (insert_subset hV (singleton_subset_iff.mpr hZ)) ?_).symm
    rw [q.ordinary_degree (mem_filter.mp L.triad.rel.1).1 L.hu (mem_inter.mp hu).2,card_pair hn]
  rw [eq,sum_pair ne,cap,cap,q.oriented_mass hv',q.oriented_mass hz']
  by_cases h₁ : 1 < pairSum x U V
  · right
    rw [min_eq_left h₁.le,sub_self,zero_add]
    refine ⟨L.contact_face hx hq hu hZ,a,mem_insert_self _ _,?_⟩
    rwa [q.oriented_mass hv']
  by_cases h₂ : 1 < pairSum x U Z
  · right
    rw [min_eq_left h₂.le,sub_self,add_zero]
    refine ⟨L.contact_face hx hq hu hV,b,mem_insert_of_mem (mem_singleton_self _),?_⟩
    rwa [q.oriented_mass hz']
  left
  rw [min_eq_right (le_of_not_gt h₁),min_eq_right (le_of_not_gt h₂)]
  have hs := L.pair_confined hd
  rw [hvz] at hs
  have hw : W ∉ ({V,Z} : Finset _) := by
    rw [← hvz]
    exact fun h => disjoint_left.mp (mem_filter.mp L.iso).2 (usable_symm L.hu h) (mem_inter.mp hu).2
  have hcap : pairSum x U W ≤ B.completionCap J :=
    (min_le_iff.mp (L.link_cap hB)).resolve_left (not_le.mpr hc)
  have hh := sum_le_sum_of_subset_of_nonneg hs (f:=pairSum x U) (fun _ _ _ => pairSum_nonneg hx.1 _ _)
  rw [sum_insert hw,sum_pair hn] at hh
  have hl : q.loss U = cutSum x U - ∑ Z ∈ q.neighbors U, pairSum x U Z := rfl
  have hn' := R.child_excess hx (q.final_sub (q.ordinary_final (mem_inter.mp hu).2))
  linarith only [hh,hl,hn',hcap,q.extra_nn U]

end Reservations.Bands.Region.Schedule.SingleLink
#print axioms Reservations.Bands.Region.Schedule.SingleLink.pair_faces
