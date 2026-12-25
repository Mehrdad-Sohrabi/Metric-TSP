import Reservations.SpokeAdvanceFloorTour
import Reservations.CloudJointTrees

/-! # A deterministic tree for the part outside a contact child

Place the old edges below the bottom of the window first. The remaining
edges are considered by price, with label numbers resolving ties. This
order spans every required sublevel in one pass. -/
noncomputable section
namespace Reservations.Paper.Cable.Mate
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

open scoped Classical
open Paths.Graphic Windows Bands
variable {n : ℕ} {c x : Vec n} {T : Labels n} {J : Piece n} {l r : ℝ}

def start (T : Labels n) (c : Vec n) (l : ℝ) (J : Piece n) :=
  T ∩ insideLow c l J

def tariff (T : Labels n) (c : Vec n) (l : ℝ) (J : Piece n) (e : Label n) : ℝ :=
  if e ∈ start T c l J then -1 else c e

def plant (T : Labels n) (c : Vec n) (l r : ℝ) (J : Piece n) :=
  Scan.select (Scan.refined (tariff T c l J)) Scan.ask (insideLow c r J)

theorem plant_spec (hx : x ∈ subtourLP n) (hc : IsMetric c)
    (hne : J.Nonempty) (hp : J ≠ univ) (hlr : l ≤ r)
    (hac : (edgeGraph T).IsAcyclic)
    (join : ∀ a ∈ J, ∀ b ∈ J, (edgeGraph (insideLow c r J)).Reachable a b) :
    let Z := plant T c l r J
    start T c l J ⊆ Z ∧ Z ⊆ insideLow c r J ∧ (edgeGraph Z).IsAcyclic ∧
      (∀ a ∈ J, ∀ b ∈ J, (edgeGraph Z).Reachable a b) ∧ Z.card + 1 = J.card ∧
      ∀ t, l ≤ t → t ≤ r →
        (∑ e ∈ insideLow c t J, x e) ≤ ((Z.filter (fun e => c e < t)).card : ℝ) := by
  intro Z
  let key := Scan.refined (tariff T c l J)
  have low {u v : ℝ} (h : u ≤ v) : insideLow c u J ⊆ insideLow c v J :=
    fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans_le h⟩
  have edge : insideLow c r J ⊆ TSPGap.edgeFinset n :=
    (filter_subset _ _).trans (insideEdges_subset J)
  obtain ⟨forest,span⟩ := Scan.selection key edge (Scan.refined_inj _).injOn Scan.ask Scan.correct
  change Paths.Graphic.Forest Z (insideLow c r J) at forest
  have weak {e f : Label n} (h : key f ≤ key e) :
      tariff T c l J f ≤ tariff T c l J e := by
    rcases Prod.Lex.le_iff.mp h with h|⟨h,_⟩
    · exact le_of_lt h
    exact le_of_eq h
  have first : Scan.Down key (insideLow c r J) (start T c l J) := by
    refine ⟨inter_subset_right.trans (low hlr),?_⟩
    intro e he f _ le
    by_contra miss
    have w := weak le
    rw [tariff,ite_eq_right miss,tariff,ite_eq_left he] at w
    linarith only [w,hc.nonneg f]
  have kept := forest.contains edge first.1 (span _ first)
    (isAcyclic_of_subset inter_subset_left hac)
  have reach : ∀ a ∈ J, ∀ b ∈ J, (edgeGraph Z).Reachable a b :=
    fun a ha b hb => by rw [forest.reach]; exact join a ha b hb
  have inside : Z ⊆ insideEdges J := forest.sub.trans (filter_subset _ _)
  refine ⟨kept,forest.sub,forest.acyclic,reach,
    card_spanning hne inside reach forest.acyclic,?_⟩
  intro t ht ht'
  have closed : Scan.Down key (insideLow c r J) (insideLow c t J) := by
    refine ⟨low ht',?_⟩
    intro e he f hf le
    by_cases hit : f ∈ start T c l J
    · exact low ht (mem_inter.mp hit).2
    refine mem_filter.mpr ⟨(mem_filter.mp hf).1,?_⟩
    have w := weak le
    rw [tariff,ite_eq_right hit,tariff] at w
    split at w
    · linarith only [w,hc.nonneg f]
    exact w.trans_lt (mem_filter.mp he).2
  have eq : Z ∩ insideLow c t J = Z.filter (fun e => c e < t) := by
    ext e
    exact ⟨fun h => mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2⟩,
      fun h => mem_inter.mpr ⟨(mem_filter.mp h).1,mem_filter.mpr
        ⟨inside (mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩⟩
  rw [←eq]
  exact spanning_mass hx hne hp (inter_subset_left.trans inside)
    (forest.acyclic.anti (edgeGraph_mono inter_subset_left)) (span _ closed)

end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.plant_spec

