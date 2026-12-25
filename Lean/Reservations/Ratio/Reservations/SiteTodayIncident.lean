import Reservations.SiteTodaySpan
/-!
# Static incidence and auxiliary edges at the exchange price (§11)

The tree spokes of a piece through its triggering price are exactly
the core labels visible to the exchange there. Earlier rows do not
modify the auxiliary labels at any pending level.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 3400000
set_option maxRecDepth 8400
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K V : Piece n} {h : ℝ} {j : ℤ} {M N : Edges n}
  {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {e f : Edge L}

theorem Located.shared {V : Piece n} {t : ℝ} (z : Located L j t K)
    (y : Located L j t V) {a : Fin n} (hK : a ∈ K) (hV : a ∈ V) : K = V := by
  obtain ⟨u,rfl⟩ := z.root
  obtain ⟨v,rfl⟩ := y.root
  exact congrArg compVerts ((mem_compVerts.mp hK).symm.trans (mem_compVerts.mp hV))

theorem piece_at {t : ℝ} (w : Band d j t) (z : Located L j t K)
    (he : e ∈ (A j).P.contacts) (cross : (A j).label e ∈ cutEdges K) :
    part L t e.2 = K := by
  have point := (A j).point_spec he
  have hi := ((A j).P.mem_contacts.mp he).1
  have no := disjoint_left.mp ((A j).away w z hi) point.2.1
  have inside := ((mem_cutEdges_pair.mp cross).resolve_right (fun h => no h.1)).1
  have y : Located L j t (part L t e.2) :=
    (A j).locate (mem_image_of_mem _ he)
  have member := part_member w ((A j).level _ hi) ((A j).stays _ he)
      (show part L t e.2 = part L t e.2 from rfl)
  exact y.shared z (shore_sub (y.below w) member point.1) inside

theorem incident (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (s : AvailableLayer A hh j N M) (call : K ∈ (A j).due hh)
    (a : Label n) (ha : a ∈ cutEdges K) :
    a ∈ through (filterPrice A j) ((A j).instant hh K) M ↔
    ∃ i, a = (Board.physical call).tree i := by
  have ub := (Board.trigger call).2.1
  constructor
  · intro hg
    obtain ⟨mem,bound⟩ := Multiset.mem_filter.mp hg
    have seen : a ∈ (A j).P.contacts.image (A j).label := by
      by_contra off
      have p : (1:ℝ) ≤ (A j).instant hh K := by
        simpa only [filterPrice,off,and_false,ite_false] using bound
      linarith only [ub,hh.2,p]
    obtain ⟨e,he,rfl⟩ := mem_image.mp seen
    rw [eq_filter he] at bound
    have hf := (s.spokes e he (bound.trans_lt ub)).mp mem
    have eq := piece_at (A:=A) (window d j hh) (Board.at_location call) he ha
    obtain ⟨i,hi⟩ := Board.pin_anchor call (e:=e)
      (mem_filter.mpr ⟨mem_filter.mpr ⟨hf,eq⟩,bound⟩)
    exact ⟨i,hi.symm⟩
  rintro ⟨i,rfl⟩
  let z := ((A j).kept hh K).equivFin.symm i
  have hv := Board.kept_sub (A:=A j) (hh:=hh) (K:=K) z.property
  have he := Board.among hv
  have le : (A j).premium z ≤ (A j).instant hh K := (mem_filter.mp hv).2
  have mem := (s.spokes z he (le.trans_lt ub)).mpr (mem_filter.mp (mem_filter.mp z.property).1).1
  exact Multiset.mem_filter.mpr ⟨mem,(eq_filter he).trans_le le⟩

theorem avoids_aux {i j : ℤ} (hij : j ≤ i)
    (call : K ∈ (A i).due hh) {a : Label n} (ha : a ∈ (Board.physical call).spokes)
    (Z : Edges n) : a ∉ slab A h j Z := by
  intro hit
  obtain ⟨_,upper,_,free⟩ := Multiset.mem_filter.mp hit
  rcases hij.eq_or_lt with rfl|lt
  · exact free _ (Board.at_piece call) ((Board.physical call).crosses ha)
  obtain ⟨e,he,rfl⟩ := Board.decode (A:=A i) (hh:=hh) (K:=K) ha
  have cost := ((A i).point_spec (Board.among he)).2.2.2.1
  exact upper.not_ge ((d.monotone (Int.add_one_le_of_lt lt)).trans cost)
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.incident
#print axioms Reservations.Assembly.Discount.Cutoff.avoids_aux
