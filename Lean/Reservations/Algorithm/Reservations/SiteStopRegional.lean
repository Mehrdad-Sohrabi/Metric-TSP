import Reservations.SiteStopOwner
import Reservations.SiteStopVirtual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The stopping inequality for the principal component and the actual paid ownership
-/
noncomputable section
namespace Reservations.Assembly.Stop
open Finset TSPGap Classical RecursiveTSP Grid Bands.Schedules Laminar Purchase Purchase.Offer
open Cover Twins
set_option maxHeartbeats 250000
set_option maxRecDepth 900
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {C : ChildTrees d} {T : Finset (Label n)}
  {hn : 0 < n} {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

variable {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

theorem region_floor (hs : HeadSpec hn C (T := T) (keep := keep) (htop := htop) (hsingle := hsingle) heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (rev : ReverseCover L C) {U : Piece n} (hsU : geometricStop L U) {root : Fin n}
    {q : ((Ret d hn keep htop hsingle)).Node} {X : Test (((Ret d hn keep htop hsingle)).Child q)} (ok : X.Valid (virtualAdj heads q))
    (j : Fin (Fintype.card C.Edge)) (b : Bool)
    (hown : q = (heads (Fin.castAdd (zeroEdges c T).card j)).owner)
    (hside : (heads (Fin.castAdd (zeroEdges c T).card j)).side b = U)
    (hw : ∀ v ∈ ((Ret d hn keep htop hsingle)).cells.expand X.outside, v ∉ ((Ret d hn keep htop hsingle)).cells.expand X.inside → v ∈ Family.lift U)
    (hB : (((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U).Nonempty)
    (hU : root ∉ U) (hLast : Fin.last n ∉ ((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U) :
    1 ≤ pairSum (splitPoint x root) (((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U)
      (Family.lift U ∪ (((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U))ᶜ := by
  let B := ((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U
  obtain ⟨i,hu,hz⟩ := hsU
  let R := L.site i
  have hc₀ {P : Piece n} (hp : P ∈ (L.step i).C) : P ∈ R.children :=
    (L.avail i).sub ((L.step i).rest_sub ((L.avail i).C_sub hp))
  have hd {P : Piece n} (hp : P ∈ (L.step i).C) : Disjoint P U := by
    apply R.children_disjoint (hc₀ hp) (L.removal_parent i hu)
    exact fun he => disjoint_left.mp (L.step i).disjoint_ends (he ▸ hu) ((L.avail i).C_sub hp)
  let k := fun e : ↥(C.tree R) => Fin.castAdd (zeroEdges c T).card
    (Fintype.equivFin C.Edge ⟨R,e⟩)
  have ho (e : ↥(C.tree R)) : (heads (k e)).owner = q :=
    (paid_region hs R j (b := b) (by rw [hside]; exact L.removal_parent i hu) e).trans hown.symm
  refine stop_floor rev i hu ⟨i,hu,hz⟩ hB hU hLast (disjoint_left.mpr
    fun _ hh hu => (mem_sdiff.mp hh).2 hu) ?_ ?_
  · intro P hp
    obtain ⟨e,he⟩ := incident C R (hc₀ hp)
    obtain ⟨b',hb⟩ : ∃ b', (heads (k e)).side b' = P := by
      rcases he with h|h
      · exact ⟨false,(hs.paid R e).1.trans h⟩
      exact ⟨true,(hs.paid R e).2.1.trans h⟩
    have ha := (side_value hs hT hc ok hw (k e) (ho e) b' (by rw [hb]; exact hd hp)).2
    rw [hb] at ha
    exact ha
  intro u v he hu hv
  let e : ↥(C.tree R) := ⟨s(u,v),he⟩
  have ends : s((heads (k e)).side false,(heads (k e)).side true) =
      s(R.childAt u,R.childAt v) := by
    rw [(show (heads (k e)).side false = (C.adj R e).U from (hs.paid R e).1),
      (show (heads (k e)).side true = (C.adj R e).V from (hs.paid R e).2.1)]
    exact congrArg (Sym2.map R.childAt) (C.ends_mk R e)
  have sideD (b : Bool) : Disjoint ((heads (k e)).side b) U := by
    rcases Sym2.eq_iff.mp ends with ⟨hf,ht⟩|⟨hf,ht⟩
    · cases b
      · rw [hf]; exact hd hu
      rw [ht]; exact hd hv
    cases b
    · rw [hf]; exact hd hv
    rw [ht]; exact hd hu
  have edge := headChild_adj hn heads (k e) (ho e)
  have step (b : Bool) := Disjoint.mono_left (headChild_inside hn heads (k e) (ho e) b) (sideD b)
  have eq : Family.lift ((heads (k e)).side false) ⊆ B ↔
      Family.lift ((heads (k e)).side true) ⊆ B :=
    ((side_value hs hT hc ok hw (k e) (ho e) false (sideD false)).1).trans
      (Iff.trans ⟨virtual_step ok hw edge (step true),
        virtual_step ok hw (virtualAdj_symm edge) (step false)⟩
        (side_value hs hT hc ok hw (k e) (ho e) true (sideD true)).1.symm)
  rcases Sym2.eq_iff.mp ends with ⟨hf,ht⟩|⟨hf,ht⟩
  · rw [hf,ht] at eq; exact eq
  rw [hf,ht] at eq; exact eq.symm
end Reservations.Assembly.Stop
