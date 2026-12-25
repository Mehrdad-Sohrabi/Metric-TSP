import Reservations.PathSparsePacking

/-! # Sharp sparse reservations on both branches, in original units -/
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

namespace Mixed
variable (D : Mixed z G p t)

theorem pack_saving (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t) (odd : Odd (crossings U G)) (e) :
    Charge c c x (D.kit l e) + R.price*(∑ V ∈ D.b.selected, z.gain G p t V) ≤
      Charge c c x (z.jump.toBypass.kit l e) := by
  have hf : (∑ V ∈ D.b.selected, Rule.fee c x (D.menu l V)) +
      R.price*(∑ V ∈ D.b.selected, z.gain G p t V) ≤
        ∑ V ∈ D.b.selected, c (l (D.r.take V)) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ hv => D.fee hx tree a hv
  rw [kit,Bypass.kit,Route.charge_eq,Route.charge_eq, cost_add,cost_add,cost_copies,
    cost_copies,Multiset.map_cons,Multiset.sum_cons,Multiset.map_singleton,
    Multiset.sum_singleton,Multiset.map_map,D.split hx tree a odd (fun i => c (l i))]
  change (∑ i ∈ D.left, c (l i)) + cost c {z.jump.link} +
    (Rule.fee c x (Bypass.rule q U (l e)) +
      ∑ V ∈ D.b.selected, Rule.fee c x (D.menu l V)) + _ ≤ _
  linarith only [hf]

theorem pack_credit (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (odd : Odd (crossings U G))
    {b : Label q.final.card} (he : e ∈ H) (hb : b ∈ H)
    (ea : Sym2.map q.U e = s(U,p)) (eb : Sym2.map q.U b = s(U,t)) :
    Charge c c x (D.kit l e) +
      R.price*(1-(Column.theta:ℝ)-Column.rho + ∑ V ∈ D.b.selected, z.gain G p t V) ≤
      ∑ i ∈ H, c (l i) := by
  linarith only [D.pack_saving hx tree a odd e, z.jump.credit tree ho a.different he hb ea eb]

end Mixed

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem sparse_regular (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty) :
    ∃ D : P.Decision A G J,
      R.price*Packing.best R J (q.eligibleAt (q.portion P.tree J) J G) ≤ P.credit J D.kit := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  let w := q.eligibleAt (q.portion P.tree J) J G
  have pos (V) (_ : V ∈ J) (h : 0 < w V) : 0 < q.prize (q.portion P.tree J) J V := by
    unfold w eligibleAt at h
    split at h
    · exact h
    exact (lt_irrefl _ h).elim
  obtain ⟨_,b,hp,_,heq⟩ := Packing.realize hx hj tree w pos
  obtain ⟨r⟩ := b.release tree
  have he (V) (hv : V ∈ b.selected) : Even (crossings V G) := by
    by_contra hn'
    have h := hp V hv
    rw [show w V = 0 from ite_eq_right hn'] at h
    exact lt_irrefl _ h
  have hh : b.credit = Packing.best R J w := by
    rw [← heq]
    exact sum_congr rfl fun V hv =>
      (b.exactCredit V hv).symm.trans (ite_eq_left (he V hv)).symm
  refine ⟨P.uneditedChoice A G hb hn r.kept (r.valid tree hj he) rfl,?_⟩
  rw [← hh]
  exact le_sub_iff_add_le'.mpr (r.paid tree (fun _ => le_rfl))

theorem sparse_edited (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    (y : q.EditJump (q.portion P.tree J) J U) :
    ∃ D : P.Decision A G J, D.ends ≤ y.oddEnds G ∧
      R.price*(1-(Column.theta:ℝ)-Column.rho + Packing.best R J (y.gain G p t)) ≤
        P.credit J D.kit := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  obtain ⟨_,ho,odd,_⟩ := A.edited_test G hb hu
  obtain ⟨b,hb',eb⟩ := OnTree.realizes (a.matched tree.connect)
  obtain ⟨e,he,ea⟩ := OnTree.realizes (a.flip.matched tree.connect)
  obtain ⟨ok,k,hp,hv,heq⟩ := Packing.realize hx hj tree (y.gain G p t)
    (fun _ _ h => (y.gain_info hx h).2.2.1)
  obtain ⟨r⟩ := k.release tree
  let m : Mixed y G p t := ⟨ok,k,r,hp,hv⟩
  let M := P.mixedChoice A G hb hu m (m.valid hx hj tree a ho odd he ea)
  refine ⟨M,M.edited hb y ?_,?_⟩
  · intro i hi hn
    exact ite_eq_left ((mem_insert.mp hi).resolve_right (fun hh => hn (mem_inter.mp hh).2))
  rw [← heq]
  exact le_sub_iff_add_le'.mpr (m.pack_credit hx tree a ho odd he hb' ea eb)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.sparse_edited
#print axioms Reservations.Bands.Region.Schedule.PriceRun.sparse_regular
