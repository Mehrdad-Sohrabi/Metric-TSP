import Reservations.PathMixedValid

/-! # Section 6.3, exact label savings for the simultaneous edit -/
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

theorem fee (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t) (hv : V ∈ D.b.selected) :
    Rule.fee c x (D.menu l V) + R.price*z.gain G p t V ≤ c (l (D.r.take V)) := by
  have hi := D.b.system.interior V hv
  have hb : D.b.before V ∈ J := (mem_erase.mp hi.flip.right.1).2
  have hm : D.b.before V ∈ q.neighbors V :=
    mem_filter.mpr ⟨q.blocks.sub _ tree.member hb,hi.flip.right.2⟩
  have ht := q.trim_fee hx (q.blocks.sub _ tree.member a.inside)
    (q.blocks.sub _ tree.member hi.inside) hm
  have hs := tree.valid (D.r.link _ hv).1
  have nn : 0 ≤ c (l (D.r.take V)) := (d.positive R.level).le.trans hs
  have eq := (z.gain_info hx (D.positive _ hv)).2.2.2
  rw [D.b.exactCredit _ hv] at eq
  refine (add_le_add (mul_le_mul_of_nonneg_left ht nn)
    (mul_le_mul_of_nonneg_right hs (D.positive _ hv).le)).trans ?_
  rw [eq]
  exact le_of_eq (by ring)

theorem saving (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t) (odd : Odd (crossings U G)) (e) :
    Charge c c x (D.kit l e) + R.price*((∑ V ∈ J, z.gain G p t V)/3) ≤
      Charge c c x (z.jump.toBypass.kit l e) := by
  have hf : (∑ V ∈ D.b.selected, Rule.fee c x (D.menu l V)) +
      R.price*(∑ V ∈ D.b.selected, z.gain G p t V) ≤
        ∑ V ∈ D.b.selected, c (l (D.r.take V)) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ hv => D.fee hx tree a hv
  have hs : 0 ≤ R.price := (d.positive R.level).le
  have hg := mul_le_mul_of_nonneg_left (show (∑ V ∈ J, z.gain G p t V)/3 ≤
    ∑ V ∈ D.b.selected, z.gain G p t V by linarith only [D.value]) hs
  rw [kit,Bypass.kit,Route.charge_eq,Route.charge_eq, cost_add,cost_add,cost_copies,
    cost_copies,Multiset.map_cons,Multiset.sum_cons,Multiset.map_singleton,
    Multiset.sum_singleton,Multiset.map_map,D.split hx tree a odd (fun i => c (l i))]
  change (∑ i ∈ D.left, c (l i)) + cost c {z.jump.link} +
    (Rule.fee c x (Bypass.rule q U (l e)) +
      ∑ V ∈ D.b.selected, Rule.fee c x (D.menu l V)) + _ ≤ _
  linarith only [hf,hg]

theorem credit (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (odd : Odd (crossings U G))
    {b : Label q.final.card} (he : e ∈ H) (hb : b ∈ H)
    (ea : Sym2.map q.U e = s(U,p)) (eb : Sym2.map q.U b = s(U,t)) :
    Charge c c x (D.kit l e) +
      R.price*(1-(Column.theta:ℝ)-Column.rho + (∑ V ∈ J, z.gain G p t V)/3) ≤
      ∑ i ∈ H, c (l i) := by
  linarith only [D.saving hx tree a odd e, z.jump.credit tree ho a.different he hb ea eb]

end Mixed
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Mixed.credit
