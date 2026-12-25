import Reservations.SoftTodayPurchase
import Reservations.SoftTodayTrim
import Reservations.PathSoftScore

/-!
# Identifying earned credit with the actual surviving score

The key for a successor is the released tree label. The minimum over
admissible edges, the prices of the selected labels, and the excluded
neighbors are therefore exactly those in the physical score.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
open Paths.Polygon.Problem (ρ ζ α)
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n) (I : q.Indexing)

include I in
theorem charge_selection (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hs : S.chords = q.ordinaryChords) (w : Piece n → ℝ)
    (h : ∀ i ∈ W, 0 < w i ∧ w i ≤ (A.blocks J hj).dirs.weight G i) :
    ∃ b : q.HardChoice (q.portion P.tree J) J, ∃ r : b.Release, b.selected ⊆ W ∧
      ∀ F : Finset (Piece n), (∀ j ∈ W, j ∉ F) → (∀ i ∈ b.selected, b.after i ∉ F) →
      (∀ i ∈ W, w i = P.survivor (J:=J) F i) →
      ζ*(∑ i ∈ W, w i) ≤ P.prior A G J + ((∑ e ∈ q.portion (q.F \ q.prescribedPool) J, Incidence.mass x q.U e *
          S.book.discount P.layers e) +
          α*(∑ e ∈ B.locked J, (1-q.cap e)*(ρ-min ρ (S.book.premium (P.labels e))))) +
        (∑ i ∈ b.selected, P.term r F i) := by
  obtain ⟨b,r,sub,pay⟩ := P.select_repair A G I hx hq hj hs w h
  refine ⟨b,r,sub,?_⟩
  intro F away after live
  refine (pay F away after).trans (add_le_add le_rfl (sum_le_sum fun i hi => ?_))
  have he := (b.system.interior _ hi).right.1
  have key := I.key_of (q.ordinary_final (b.ordinary _ hi))
    (q.blocks.sub _ (mem_filter.mp hj).1 (mem_erase.mp he).2) (r.link _ hi).2
  rw [Indexing.earned,live i (sub hi),b.charges_eq hi,Indexing.tag,key]
  exact le_rfl

theorem ordinary_charged (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hs : S.chords = q.ordinaryChords) :
    ∃ b : q.HardChoice (q.portion P.tree J) J, ∃ r : b.Release,
      (∀ i ∈ b.selected, Even (crossings i G)) ∧
      ζ*((A.blocks J hj).bill G).unblocked ≤ P.prior A G J + ((∑ e ∈ q.portion (q.F \ q.prescribedPool) J, Incidence.mass x q.U e *
          S.book.discount P.layers e) +
          α*(∑ e ∈ B.locked J, (1-q.cap e)*(ρ-min ρ (S.book.premium (P.labels e))))) +
        (∑ i ∈ b.selected, P.term r ∅ i) := by
  obtain ⟨I⟩ := Indexing.exists_of_block (mem_filter.mp hj).1
  let a := A.blocks J hj
  have hw (i) (hi : i ∈ a.live G) : 0 < a.dirs.weight G i ∧
      a.dirs.weight G i ≤ a.dirs.weight G i := ⟨(mem_filter.mp hi).2,le_rfl⟩
  obtain ⟨b,r,sub,pay⟩ := P.charge_selection A G I hx hq hj hs (a.dirs.weight G) hw
  refine ⟨b,r,fun i hi => (a.paid_test G I hx hj (hw i (sub hi)).1).1,?_⟩
  rw [(A.blocks J hj).live_total G hx hj]
  refine pay ∅ (fun _ _ => notMem_empty _) (fun _ _ => notMem_empty _) ?_
  intro i hi
  rw [survivor,sum_empty,sub_zero]
  exact (a.paid_test G I hx hj (hw i hi).1).2.2.1

theorem rerouted_charged (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hs : S.chords = q.ordinaryChords) {U p t : Piece n}
    (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    (y : q.EditJump (q.portion P.tree J) J U) :
    ∃ m : SoftEdit y G p t,
      ζ*(∑ i ∈ J, (A.blocks J hj).adjusted G y p t i) ≤ P.prior A G J + ((∑ e ∈ q.portion (q.F \ q.prescribedPool) J, Incidence.mass x q.U e *
          S.book.discount P.layers e) +
          α*(∑ e ∈ B.locked J, (1-q.cap e)*(ρ-min ρ (S.book.premium (P.labels e))))) +
        (∑ i ∈ m.b.selected, P.term m.r {U} i) := by
  have hb := (mem_filter.mp hj).1
  obtain ⟨I⟩ := Indexing.exists_of_block hb
  let tree := P.atTree hb
  obtain ⟨_,_,odd,_⟩ := A.edited_test G hb hu
  let v := A.blocks J hj
  have info (i) (hi : i ∈ v.remaining G y p t) :=
    v.adjusted_info G y I hx hj (p:=p) (t:=t) (V:=i) (mem_filter.mp hi).2
  have hw (i) (hi : i ∈ v.remaining G y p t) : 0 < v.adjusted G y p t i ∧
      v.adjusted G y p t i ≤ v.dirs.weight G i := ⟨(mem_filter.mp hi).2,(info i hi).2.1⟩
  obtain ⟨b,r,sub,pay⟩ := P.charge_selection A G I hx hq hj hs (v.adjusted G y p t) hw
  let m : SoftEdit y G p t := ⟨b,r,fun i hi => (info i (sub hi)).1⟩
  refine ⟨m,?_⟩
  rw [← (A.blocks J hj).remaining_sum G y p t]
  refine pay {U} ?_ (fun _ hi => m.after_ne hx tree a odd hi) ?_
  · intro i hi hn
    have even := (y.gain_info hx (info i hi).1).2.1
    exact Nat.not_even_iff_odd.mpr odd (mem_singleton.mp hn ▸ even)
  intro i hi
  have comm : q.bond q.F i U = q.bond q.F U i := by
    unfold bond
    rw [pairSum_comm x i U]
    by_cases h : (q.indexed q.F).Adj i U
    · rw [ite_eq_left h,ite_eq_left h.symm]
    rw [ite_eq_right h,ite_eq_right (fun h' => h h'.symm)]
  rw [survivor,sum_singleton,comm]
  exact (info i hi).2.2

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.ordinary_charged
#print axioms Reservations.Bands.Region.Schedule.PriceRun.rerouted_charged
