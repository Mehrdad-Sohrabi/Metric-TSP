import PaperSecond
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Rule (ii) for the actual directions of the child trees

There is one common split for both directions of a given inner set.
Different admissible inner sets can use different splits. The input
direction lists are specific to each split of the wall.
-/
noncomputable section
namespace Reservations.Paper
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1600000

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)}
  (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
  (C : ChildTrees d) (L : d.Schedules (Near.feasible_gap hx))
  {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
  (r : Fin n) (K : Nodes) {A : Finset (Fin n)}

local notation "𝕗" => portionAt (T := T) C L (metric_gap hc) hK
local notation "ℙ" => (fun U => U ∈ readFamily n K)
local notation "𝕀" => flexDirs hn C 𝕗 r ℙ A

def recorded (j : Node × Node) (i : HeadTripod.Rows C) : Prop :=
  decode n j.1 = sideOf (paidAdj C i.1) i.2 ∧
  decode n j.2 = sideOf (paidAdj C i.1) (!i.2)

def RecordsSplit (S : WallSplit C A) (t : PieceRow) : Prop :=
  t.1 = (S.a.val,S.a'.val) ∧
  (∀ j ∈ t.2, ∃ i ∈ 𝕀 S.R S.a S.a', recorded C j i) ∧
  (∀ i ∈ 𝕀 S.R S.a S.a', ∃ j ∈ t.2, recorded C j i)

def FullTable (A : Finset (Fin n)) (P : List PieceRow) : Prop :=
  (∀ t ∈ P, ∃ S : WallSplit C A, RecordsSplit (T := T) hn hc hx C L hK r K S t) ∧
  (∀ S : WallSplit C A, ∃ t ∈ P, RecordsSplit (T := T) hn hc hx C L hK r K S t)

def MeetsSide (S : WallSplit C A) (B : Finset (Fin n)) (i : HeadTripod.Rows C) : Prop :=
  i ∈ 𝕀 S.R S.a S.a' ∧ sideOf (paidAdj C i.1) i.2 = A ∧
    sideOf (paidAdj C i.1) (!i.2) ⊆ B

local notation "𝕁" => MeetsSide (T := T) hn hc hx C L hK r K

theorem row_iff (S : WallSplit C A) (t : PieceRow)
    (ht : RecordsSplit (T := T) hn hc hx C L hK r K S t) (B : Finset (Fin n)) :
    RowFits n A B t ↔ ∃ i, 𝕁 S B i := by
  constructor
  · rintro ⟨j,hj,hA,hB⟩
    obtain ⟨i,hi,h,h'⟩ := ht.2.1 _ hj
    exact ⟨i,hi,h.symm.trans hA,h' ▸ hB⟩
  · rintro ⟨i,hi,hA,hB⟩
    obtain ⟨j,hj,h,h'⟩ := ht.2.2 _ hi
    exact ⟨j,hj,h.trans hA,h'.symm ▸ hB⟩

theorem two_sides (S : WallSplit C A) (I : Finset (Fin n)) {i j : HeadTripod.Rows C}
    (hi : 𝕁 S I i) (hj : 𝕁 S (A ∪ I)ᶜ j) : i ≠ j := by
  rintro rfl
  have ne : (sideOf (paidAdj C i.1) (!i.2)).Nonempty := by
    let p := paidAdj C i.1
    change (sideOf p (!i.2)).Nonempty
    rw [sideOf]
    split
    · exact (p.parent.mem_children.mp p.right).1.nonempty
    exact (p.parent.mem_children.mp p.left).1.nonempty
  obtain ⟨v,hv⟩ := ne
  exact mem_compl.mp (hj.2.2 hv) (mem_union_right _ (hi.2.2 hv))

theorem choices_iff (P : List PieceRow)
    (hp : FullTable (T := T) hn hc hx C L hK r K A P) (I : Finset (Fin n)) :
    ChoicesFor n A I P ↔
      ∃ S : WallSplit C A, ∃ i j, i ≠ j ∧ 𝕁 S I i ∧ 𝕁 S (A ∪ I)ᶜ j := by
  constructor
  · rintro ⟨t,ht,ha,hb⟩
    obtain ⟨S,hs⟩ := hp.1 _ ht
    obtain ⟨i,hi⟩ := (row_iff (T := T) hn hc hx C L hK r K S t hs I).mp ha
    obtain ⟨j,hj⟩ := (row_iff (T := T) hn hc hx C L hK r K S t hs _).mp hb
    exact ⟨S,i,j,two_sides (T := T) hn hc hx C L hK r K S I hi hj,hi,hj⟩
  · rintro ⟨S,i,j,_,hi,hj⟩
    obtain ⟨t,ht,hs⟩ := hp.2 S
    exact ⟨t,ht,(row_iff (T := T) hn hc hx C L hK r K S t hs I).mpr ⟨i,hi⟩,
      (row_iff (T := T) hn hc hx C L hK r K S t hs _).mpr ⟨j,hj⟩⟩

theorem second_spec (hl : xs.length = (edgePairs n).length) (hs : (s:ℝ) = d.u)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D : Node) (hd : (decode n D).Nonempty)
    (P : List PieceRow) (hp : FullTable (T := T) hn hc hx C L hK r K (decode n D) P)
    (Q : Nodes) (hq : CoversSides (edgeVec n xs) (decode n D) r Q) :
    (second (askSecond c xs s r K D P Q)).1 = true ↔
      ∀ I, Witness.admissible (d := d) hn r ℙ (decode n D) I →
        ∃ S : WallSplit C (decode n D), ∃ i j, i ≠ j ∧ 𝕁 S I i ∧ 𝕁 S (decode n D ∪ I)ᶜ j := by
  rw [second_iff hn hc hl hx hs r K hk D hd P Q hq]
  exact forall_congr' fun I => imp_congr_right fun _ =>
    choices_iff (T := T) hn hc hx C L hK r K P hp I

end Reservations.Paper
#print axioms Reservations.Paper.second_spec
