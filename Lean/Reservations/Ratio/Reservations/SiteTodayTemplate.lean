import Reservations.SiteTodaySlot
/-!
# The physical plan from a list of ordinary and piece labels (§11)

All joins in this construction refer to the projected initial graph.
They imply the unprojected joins for both kinds of attachments and
the ordinary reservation plan on the same multiset of edges.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Incidence Incidence.Plan Incidence.Plan.Interleaved MultilevelSchedule
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {f : Fin m → Fin L.m}

structure Template (L : d.Schedules hx) (f : Fin m → Fin L.m) (k : ℕ) where
  core : Edges n
  slot : ∀ i, Slot L (f i)
  child : Fin k → Piece n
  rest : Fin k → Piece n
  edge : Fin k → Label n
  pos : Fin k → ℕ
  showPiece : Fin k → Label n → Prop
  showOrd : Fin m → Label n → Prop

namespace Template
variable (D : Template L f k)
def first (i) := (D.slot i).mate
def second (i) := (D.slot i).link
def fixed := copies univ D.edge + copies univ D.first + copies univ D.second
def full := D.core + D.fixed
def ordinary (i : Fin m) :=
  copies (univ.filter fun j : Fin k => D.pos j ≤ i.val) D.edge +
  copies (Iio i) D.first + copies (Iio i) D.second
def frame (j : Fin k) :=
  copies (Iio j) D.edge +
  copies (univ.filter fun i : Fin m => i.val < D.pos j) D.first +
  copies (univ.filter fun i : Fin m => i.val < D.pos j) D.second

structure Connected : Prop where
  loopless : ∀ e ∈ D.core, ¬ e.IsDiag
  joined : (support D.full).Connected
  pieces : ∀ j, let M := project (D.showPiece j) D.core + D.frame j
    Joined M (D.child j) ∧ Joined M (D.rest j)
  parts : ∀ i, let M := project (D.showOrd i) D.core + D.ordinary i
    Joined M (D.slot i).U ∧ Joined M (D.slot i).V ∧ Joined M (D.slot i).C

structure Legal : Prop extends D.Connected where
  strict : StrictMono f
  monotone : Monotone D.pos
  links : ∀ j, Links (D.child j) (D.rest j) (D.edge j)
  separate : ∀ j, Disjoint (D.child j) (D.rest j)

theorem join_mono {M N : Edges n} {U : Piece n} (sub : ∀ a ∈ M, a ∈ N) (H : Joined M U) :
    Joined N U := fun _ h _ g => (H _ h _ g).mono (supp_le sub)

theorem extend {M X : Edges n} {U : Piece n} {p : Label n → Prop}
    (h : Joined (project p M + X) U) : Joined (M + X) U :=
  join_mono (fun _ ha => Multiset.mem_add.mpr ((Multiset.mem_add.mp ha).imp_left
    (fun h => (Multiset.mem_filter.mp h).1))) h

variable {D} (R : D.Legal)
theorem earlier_join {i : Fin m} {U : Piece n}
    (H : Joined (project (D.showOrd i) D.core + D.ordinary i) U) :
    Joined (before (D.core + copies univ D.edge) D.first D.second i) U := by
  simp only [RecursiveTSP.Pricing.before,add_assoc]
  refine join_mono ?_ (extend H)
  intro a ha
  simp only [ordinary,Multiset.mem_add,mem_copies,mem_univ,mem_filter,true_and] at ha ⊢
  rcases ha with h|((⟨i,_,eq⟩|h)|h)
  · exact .inl h
  · exact .inr (.inl ⟨i,eq⟩)
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr h))

def Legal.plan (R : D.Legal) : Plan n m where
  G := D.core + copies univ D.edge
  a := D.first
  b := D.second
  alt := fun i => (D.slot i).swap
  U := fun i => (D.slot i).U
  W := fun i => (D.slot i).V
  C := fun i => (D.slot i).C
  S := fun i => betweenEdges (D.slot i).U (D.slot i).C
  uv := fun i => (D.slot i).sep
  uc := fun i => (D.slot i).left
  wc := fun i => (D.slot i).right
  pair := fun i => (mem_filter.mp (D.slot i).pair).2
  second := fun i => (mem_filter.mp (D.slot i).second).2
  allowed := fun _ _ he => (mem_filter.mp he).2
  cheap := fun i => (D.slot i).repair
  earlier := by
    intro i j lt
    have sep := (D.slot i).safe (R.strict lt) (D.slot j).ends.mem.1
    exact ⟨sep.1,sep.2.1⟩
  parts := fun i =>
    ⟨earlier_join (R.parts i).1,earlier_join (R.parts i).2.1,earlier_join (R.parts i).2.2⟩
  loopless := by
    intro a ha
    rcases Multiset.mem_add.mp ha with h|h
    · exact R.loopless _ h
    obtain ⟨j,_,rfl⟩ := mem_copies.mp h
    obtain ⟨u,hu,v,hv,eq⟩ := R.links j
    rw [eq]
    exact fun h => disjoint_left.mp (R.separate j) hu ((Sym2.mk_isDiag_iff.mp h).symm ▸ hv)
  connected := by simpa only [full,fixed,add_assoc] using R.joined

def Legal.interleaved (R : D.Legal) : Interleaved R.plan k where
  core := D.core
  edge := D.edge
  U := D.child
  A := D.child
  B := D.rest
  S := fun i => betweenEdges (D.child i) (D.rest i)
  pos := D.pos
  mono := R.monotone
  base := rfl
  joined := by
    intro i
    simp only [add_assoc]
    have a := extend (R.pieces i).1
    have b := extend (R.pieces i).2
    simp only [frame,add_assoc] at a b
    exact ⟨a,b⟩
  parts := by
    intro i
    simp only [add_assoc]
    have a := extend (R.parts i).1
    have b := extend (R.parts i).2.1
    have c := extend (R.parts i).2.2
    simp only [ordinary,add_assoc] at a b c
    exact ⟨a,b,c⟩
  link := R.links
  allow := fun _ _ he => (mem_filter.mp he).2

theorem Legal.savings (R : D.Legal) :
    ordinarySavings R.plan x (Spokes.Windows.clipped d) = ∑ i, (D.slot i).saving := rfl

end Template
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Template.Legal.interleaved
#print axioms Reservations.Assembly.Discount.Cutoff.Template.Legal.savings
