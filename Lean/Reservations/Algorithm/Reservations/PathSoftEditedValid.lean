import Reservations.PathSoftEdited

/-! # Section 6.3, simultaneous bypass and menu validity

A whole-child cut avoiding the selected labels and passing each reservation
must be trivial. First reconnect both sides without the edited child, then
use the edit rule to bring that child back.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

namespace SoftEdit
variable (D : SoftEdit z G p t)

theorem valid (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (odd : Odd (crossings U G))
    (he : e ∈ H) (hm : Sym2.map q.U e = s(U,p)) :
    q.BlockKit J G (D.kit l e) := by
  have base := z.jump.toBypass.valid tree a ho odd he hm
  refine ⟨⟨fun i hi => base.clean.1 i (D.edge_sub hi),?_⟩,?_,
    fun i hi => base.location i (D.edge_sub hi),?_,?_⟩
  · intro r hr
    rcases D.rule_mem.mp hr with rfl | ⟨V,hv,rfl⟩
    · exact tree.safe he
    exact D.r.safe {U} tree hv (D.after_ne hx tree a odd hv)
  · intro r hr
    rcases D.rule_mem.mp hr with rfl | ⟨V,hv,rfl⟩
    · change Odd (crossings U (G + (copies D.left l + {z.jump.link})))
      rw [crossed,crossed,D.quiet tree a,Route.quiet (G:={z.jump.link})
        (by simpa using z.jump.toBypass.isolated tree a.inside),zero_add,add_zero]
      exact odd
    change Odd (crossings V (G + (copies D.left l + {z.jump.link})))
    rw [crossed,D.unchanged hx tree a odd hv]
    exact (z.gain_info hx (D.positive _ hv)).2.1.add_odd odd_one
  · intro r hr
    rcases D.rule_mem.mp hr with rfl | ⟨V,hv,rfl⟩
    · exact ⟨a.inside,ho⟩
    exact ⟨D.b.member hv,D.b.ordinary _ hv⟩
  intro A hit ha
  have joined : See A z.route.a = See A z.route.b :=
    (ha _ (mem_erase.mp z.route.left).2).equal (ha _ (mem_erase.mp z.route.right).2)
      z.pair (hit.1 _ (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))))
  have other : ∀ i ∈ J.erase U, ∀ j ∈ J.erase U, See A i = See A j := by
    let M := fun V W => D.b.Admit V W ∧ W ≠ U
    have align : Soft.Aligned (q.indexed H) D.b.selected M :=
      (D.b.alignment hj tree).sub (fun _ _ _ h => h.1)
    refine Soft.restored z.route (mem_filter.mp hj).2 (q.indexed_le tree.sub) tree.connect
      a D.b.system D.b.free align (fun _ _ _ h => h.2) (fun _ hw => ⟨(D.off hx odd hw).1,(D.off hx odd hw).2.2.2⟩)
      joined ?_ ?_
    · intro i hi j hj edge h₁ h₂
      obtain ⟨e',he',hm'⟩ := OnTree.realizes edge
      have hk : e' ∈ D.left := by
        refine q.rest_mem.mpr ⟨D.r.keep he' hm' h₁ h₂,?_⟩
        rw [hm',Sym2.mem_iff]
        exact not_or.mpr ⟨(mem_erase.mp hi).1.symm,(mem_erase.mp hj).1.symm⟩
      exact tree.agree ha e' he' hm'
        (hit.1 _ (Multiset.mem_add.mpr (.inl (mem_copies.mpr ⟨e',hk,rfl⟩))))
    intro i hi
    have hh := hit.2 _ (D.rule_mem.mpr (.inr ⟨i,hi,rfl⟩))
    obtain ⟨V,hV,hadj,hn,hm,hv,he⟩ := D.r.target {U} tree hi (D.after_ne hx tree a odd hi) ha hh
    have h' : V ≠ U := fun eq => hv (mem_singleton.mpr eq)
    exact ⟨V,mem_erase.mpr ⟨h',hV⟩,hadj,hn,⟨hm,h'⟩,he⟩
  have han : l e ∈ offers U (q.neighbors U) := by
    have h' : p ∈ J := (mem_erase.mp a.flip.right.1).2
    exact mem_offers.mpr ⟨p,mem_filter.mpr ⟨q.blocks.sub _ tree.member h',a.flip.right.2⟩,
      tree.label_pair he hm⟩
  obtain ⟨i,hi,hn⟩ := (Bypass.rule q U (l e)).obtains (hit.2 _ (D.rule_mem.mpr (.inl rfl))) han
  obtain ⟨V,_,hv,adj,eq⟩ := q.see_offer tree.member a.inside ho ha (q.neighbors U) Subset.rfl hi hn
  have same (u) (hu : u ∈ J) : See A u = See A V := by
    by_cases h : u = U
    · exact h ▸ eq
    exact other _ (mem_erase.mpr ⟨h,hu⟩) _ (mem_erase.mpr ⟨adj.ne.symm,hv⟩)
  exact fun u hu v hv => (same _ hu).trans (same _ hv).symm

theorem saving (hc : IsMetric c) (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t) (odd : Odd (crossings U G)) (e) :
    Charge c c x (D.kit l e) + D.r.score {U} l ≤
      Charge c c x (z.jump.toBypass.kit l e) := by
  have hf := D.r.fees hc hx tree {U}
  rw [kit,Bypass.kit,Route.charge_eq,Route.charge_eq, cost_add,cost_add,cost_copies,
    cost_copies,Multiset.map_cons,Multiset.sum_cons,Multiset.map_singleton,
    Multiset.sum_singleton,Multiset.map_map,D.split hx tree a odd (fun i => c (l i))]
  change (∑ i ∈ D.left, c (l i)) + cost c {z.jump.link} +
    (Rule.fee c x (Bypass.rule q U (l e)) +
      ∑ V ∈ D.b.selected, Rule.fee c x (D.r.rule {U} l V)) + _ ≤ _
  linarith only [hf]

theorem credit (hc : IsMetric c) (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (odd : Odd (crossings U G))
    {b : Label q.final.card} (he : e ∈ H) (hb : b ∈ H)
    (ea : Sym2.map q.U e = s(U,p)) (eb : Sym2.map q.U b = s(U,t)) :
    Charge c c x (D.kit l e) +
      R.price*(1-(Column.theta:ℝ)-Column.rho) + D.r.score {U} l ≤
      ∑ i ∈ H, c (l i) := by
  linarith only [D.saving hc hx tree a odd e, z.jump.credit tree ho a.different he hb ea eb]

end SoftEdit
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.SoftEdit.valid

#print axioms Reservations.Bands.Region.Schedule.SoftEdit.credit
