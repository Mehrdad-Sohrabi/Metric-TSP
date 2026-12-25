import CloudWallRanked
import Reservations.SpokeAdvancePriority

/-! The deterministic Kruskal test may be performed directly on the original cities.
Low-prefix labels represent movement inside a contracted vertex. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Board
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriorityRefund SimpleGraph
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {h : ℝ} {e f : Edge L} (A : Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204)
local notation "ℓ" => L.lowPrefix (ceiling d j h)
local notation "π" => position A h

include hh in
theorem position_point (he : e ∈ A.P.contacts) :
    position A h (A.point e).1 = .inl (part L (ceiling d j h) e.2) ∧
    position A h (A.point e).2 = .inr e.1 := by
  have site := (A.P.mem_contacts.mp he).1
  obtain ⟨hu,hv,_⟩ := A.point_spec he
  have away : ¬∃ i ∈ A.P.sites, (A.point e).1 ∈ A.P.B i :=
    fun ⟨_,hi,p⟩ => disjoint_left.mp (A.separate he hi) hu p
  exact ⟨by rw [position,dite_eq_right away,
      part_eq (window d j hh) (A.level _ site) (A.cell he) hu],
    position_site _ site hv⟩

theorem order_injective : Set.InjOn (A.data hh).order ↑(A.data hh).below := by
  intro a ha b hb eq
  have ea := A.cell (mem_filter.mp ha).1
  have eb := A.cell (mem_filter.mp hb).1
  have key : toLex (a.1.val,Incidence.pieceIndex a.2) =
      toLex (b.1.val,Incidence.pieceIndex b.2) := congrArg (fun x => (ofLex x).2) eq
  have same := Prod.mk.inj (congrArg ofLex key)
  refine Prod.ext (Fin.ext same.1) ?_
  exact Classical.byContradiction fun ne =>
    Incidence.pieceIndex_eq ea.nonempty eb.nonempty same.2 (ea.separate eb ne)

def lowerGraph (A : Board L j) (h : ℝ) (B : Finset (Edge L)) :=
  L.lowPrefix (ceiling d j h) ∪ B.image A.label

include hh in
theorem project_iff {B : Finset (Edge L)} (sub : B ⊆ A.P.contacts) (x y : Fin n) :
    (edgeGraph (A.lowerGraph h B)).Reachable x y ↔
      (forestGraph (fun a : Edge L => part L (ceiling d j h) a.2) Prod.fst B).Reachable
        (position A h x) (position A h y) := by
  let G := edgeGraph (A.lowerGraph h B)
  let F := forestGraph (fun a : Edge L => part L (ceiling d j h) a.2) Prod.fst B
  constructor
  · intro path
    obtain ⟨walk⟩ := path
    induction walk with
    | nil => exact Reachable.rfl
    | @cons a b c step _ ih =>
      refine Reachable.trans ?_ ih
      rcases mem_union.mp step.1 with lo|hi
      · rw [position_low A hh lo]
      obtain ⟨f,hf,eq⟩ := mem_image.mp hi
      obtain ⟨lu,rv⟩ := A.position_point hh (sub hf)
      have line : F.Adj (π (A.point f).1) (π (A.point f).2) := by
        rw [lu,rv]
        exact has_link hf
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact line.reachable
      exact line.symm.reachable
  intro path
  have closed {a b} (eq : π a = π b) : G.Reachable a b :=
    (position_closed A hh eq).mono (edgeGraph_mono subset_union_left)
  let P (z : Piece n ⊕ Fin L.m) : Prop := ∃ u, π u = z ∧ G.Reachable x u
  have link (f) (hf : f ∈ B) :
      P (.inl (part L (ceiling d j h) f.2)) ↔ P (.inr f.1) := by
    obtain ⟨lu,rv⟩ := A.position_point hh (sub hf)
    have r : G.Reachable (A.point f).1 (A.point f).2 := by
      by_cases eq : (A.point f).1 = (A.point f).2
      · rw [eq]
      exact (edgeGraph_adj.mpr ⟨mem_union_right _ (mem_image_of_mem A.label hf),eq⟩).reachable
    constructor
    · rintro ⟨u,hu,w⟩
      exact ⟨_,rv,(w.trans (closed (hu.trans lu.symm))).trans r⟩
    rintro ⟨u,hu,w⟩
    exact ⟨_,lu,(w.trans (closed (hu.trans rv.symm))).trans r.symm⟩
  obtain ⟨u,hu,w⟩ := (along_forest path P link).mp ⟨x,rfl,Reachable.rfl⟩
  exact w.trans (closed hu)

def earlier (A : Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (e : Edge L) :=
  (A.data hh).below.filter fun f => (A.data hh).order f < (A.data hh).order e

theorem physical_forest (he : e ∈ (A.data hh).below) :
    e ∈ (A.data hh).forest ↔ ¬ (edgeGraph (A.lowerGraph h (A.earlier hh e))).Reachable
        (A.point e).1 (A.point e).2 := by
  obtain ⟨l,r⟩ := A.position_point hh (mem_filter.mp he).1
  rw [A.project_iff hh (B:=A.earlier hh e) (fun _ hf => (mem_filter.mp (mem_filter.mp hf).1).1),
      l,r]
  exact (A.data hh).ranked.criterion (A.order_injective hh) he
end Reservations.Assembly.Discount.Cutoff.Board
#print axioms Reservations.Assembly.Discount.Cutoff.Board.physical_forest
