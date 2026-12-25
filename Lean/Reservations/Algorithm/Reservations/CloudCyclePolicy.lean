import Reservations.CloudCycleRows
import Reservations.HeadWitness
import Reservations.HeadLocal
import Reservations.CutRewrite
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Real predicates for the executable retention procedure

The child schedule used to count the remaining poles can differ from
the schedule carrying the original directions. The admissible-cut test
selects its two contacts after the cut is specified. Both possible
initial edges of the path between poles are tested. -/
noncomputable section
namespace Reservations.Laminar.WallAudit
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadTripod
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n}
  (L M : d.Schedules hx) (hc : IsMetric c) {K₀ : Finset (Label n)}
  (hK : IsKruskal (-c) K₀) (r : Fin n) (m : Finset (Fin n) → ℝ)
  (B : Finset (Fin n) → Prop) {D : Finset (Fin n)}

def poles (P : d.Region) := (remaining M P).filter fun i => 1/2 ≤ P.outer (P.kid i)

theorem poles_eq (P : d.Region) :
    (observed (T:=T) hn C M hc hK r B P).matrix.large = poles M P := by
  ext i
  simp only [HeadTripod.Cell.large,poles,mem_filter,observed_b]
  rfl

def selected (S : WallSplit C D) : Prop :=
  (poles M S.R).card = 2 → ∃ w, S.a ≠ w ∧ poles M S.R = {S.a,w} ∧
    ((edgeGraph (C.tree S.R)).deleteEdges {s(S.a,S.a')}).Reachable S.a' w

theorem selected_exists (P : d.Region) : ∃ S : WallSplit C P.P, selected C M S := by
  by_cases two : (poles M P).card = 2
  · obtain ⟨u,w,ne,eq⟩ := card_eq_two.mp two
    obtain ⟨v,adj,path⟩ := first_edge ((child_connected C P) u w) ne
    exact ⟨⟨P,rfl,u,v,(edgeGraph_adj.mp adj).1,adj.ne⟩,fun _ => ⟨w,ne,eq,path⟩⟩
  have count := P.two_children
  let u : Fin P.children.card := ⟨0,by omega⟩
  let w : Fin P.children.card := ⟨1,by omega⟩
  obtain ⟨v,adj,-⟩ := first_edge ((child_connected C P) u w)
    (show u ≠ w by simp [u,w])
  exact ⟨⟨P,rfl,u,v,(edgeGraph_adj.mp adj).1,adj.ne⟩,fun bad => (two bad).elim⟩

def enabled (off : Prop) (e : ℝ) (k : ℕ) (rem : Bool) (incoming z : ℝ) : Prop × Prop × Prop :=
  let regular := rem = true ∧ ((e < 2/5 ∧ 2 ≤ k) ∨ (2/5 ≤ e ∧ e ≤ 2))
  let activated := (¬ rem = true) ∧ e < 6/25 ∧ 2 ≤ k ∧ 3*e ≤ incoming
  let first := (off ∧ Retention.eta z < e) ∧ (regular ∨ activated)
  let high := (Column.y:ℝ) < e ∧ e < 2/5
  let second := first ∧ rem = true ∧ ((2/5 ≤ e ∧ e < 2) ∨ (high ∧ k = 3))
  let third := first ∧ k = 2 ∧ ((¬ rem = true) ∨ (e < 93/1000 ∨ high))
  (first,second,third)

local notation "𝕗" => portionAt (T:=T) C L hc hK

def first (D : Finset (Fin n)) : Prop :=
  ∃ S : WallSplit C D,
    1 + (cutSum x D - 2) < flexTotal hn C 𝕗 r B D S.R S.a S.a'

def fits (S : WallSplit C D) (A : Finset (Fin n)) (i : Rows C) : Prop :=
  i ∈ flexDirs hn C 𝕗 r B D S.R S.a S.a' ∧ sideOf (paidAdj C i.1) i.2 = D ∧
    sideOf (paidAdj C i.1) (!i.2) ⊆ A

def second (D : Finset (Fin n)) : Prop :=
  ∀ I, Witness.admissible (d:=d) hn r B D I →
    ∃ S : WallSplit C D, ∃ i j, i ≠ j ∧ fits (T:=T) hn C L hc hK r B S I i ∧
      fits (T:=T) hn C L hc hK r B S (D ∪ I)ᶜ j

def fires (S : WallSplit C D) (rem : Bool) (incoming : ℝ) : Prop :=
  let a := enabled (r ∉ D) (cutSum x D - 2) (poles M S.R).card rem incoming 0
  (a.1 ∧ first (T:=T) hn C L hc hK r B D) ∨
  (a.2.1 ∧ second (T:=T) hn C L hc hK r B D) ∨
  (a.2.2 ∧ Witness.stop (T:=T) hn C L hc hK r B S.R S.a S.a')

def wall : RetRule n := fun K D =>
  cutSum x D ≤ 4 ∧ ∃ S : WallSplit C D, selected C M S ∧
    fires (T:=T) hn C L M hc hK r (aboveKeep K D) S (decide (D ∉ M.removals)) (m D)

local notation "𝕨" => wall (T:=T) hn C L M hc hK r m

theorem local_wall : (𝕨).Local := by
  intro A A' D h
  unfold wall
  rw [aboveKeep_congr h]

private theorem chain_eq {F : Family n} {P Q : Finset (Fin n) → Prop}
    (h : ∀ E ∈ F.sets, P E ↔ Q E)
    (w : Finset (Fin n) → ℝ) (p : F.Node) :
    F.chain P w p = F.chain Q w p := by
  have eq : F.chainNext P w = F.chainNext Q w :=
    funext fun a => Family.chainNext_congr_keep (h _ a.property)
  simp only [Family.chain,Family.chainSeq,eq]

private theorem flex_eq {P Q : Finset (Fin n) → Prop}
    (h : ∀ E ∈ (ofBands d hn).sets, P E ↔ Q E) (D : Finset (Fin n))
    (R : d.Region) (u v : Fin R.children.card) :
    flexDirs hn C 𝕗 r P D R u v = flexDirs hn C 𝕗 r Q D R u v := by
  ext i
  rw [flexDirs,flexDirs,mem_filter,mem_filter]
  simp only [starOf,chain_eq h]

private theorem sides_eq {P Q : Finset (Fin n) → Prop}
    (h : ∀ E ∈ (ofBands d hn).sets, P E ↔ Q E) (D I : Finset (Fin n)) :
    Witness.admissible (d:=d) hn r P D I ↔ Witness.admissible (d:=d) hn r Q D I := by
  unfold Witness.admissible
  apply and_congr Iff.rfl
  apply and_congr _ Iff.rfl
  exact forall_congr' fun E => forall_congr' fun he => forall_congr' fun _ =>
    imp_congr_left (h E he)

theorem within_wall : (𝕨).Within (ofBands d hn).sets := by
  intro A A' D _ eq
  have hh : ∀ E ∈ (ofBands d hn).sets, aboveKeep A D E ↔ aboveKeep A' D E := by
    intro E he
    exact or_congr Iff.rfl (or_congr (and_congr_right fun lt => eq E he lt) Iff.rfl)
  simp only [wall,fires,first,second,fits,Witness.stop,Witness.shortfall,Witness.amount,flexTotal,flexIn,
    flex_eq (T:=T) hn C L hc hK r hh,sides_eq hn r hh]

end Reservations.Laminar.WallAudit
#print axioms Reservations.Laminar.WallAudit.within_wall
