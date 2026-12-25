import PaperCommon
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Counting the large remaining children

A child is large precisely when at least half a unit of the supplied LP
point goes from it to the exterior of its parent. The output retains the
actual list of large children, since two of them determine the pole path.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine
set_option maxHeartbeats 1100000

abbrev ChildInput := (Raw × Node) × Nodes
abbrev rawDEnc := encPair suppliedEncoding natEncoding
abbrev childInputEnc := encPair rawDEnc toursEncoding

def reachesHalf (p : Raw) (D V : Node) :=
  let n := Prim.cities (normalize p.1)
  decide (1/2 ≤ together p V (other n D []))

def largeList (p : ChildInput) := p.2.filter (reachesHalf p.1.1 p.1.2)

def largeCount (p : ChildInput) := (largeList p).length

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair other together

theorem reachesHalf_poly :
    ComputableInPolyTime (fun p : (Raw × Node) × Node => reachesHalf p.1.1 p.1.2 p.2)
      (encPair rawDEnc natEncoding) encBool := by
  have hp := fst rawDEnc natEncoding
  have hv := snd rawDEnc natEncoding
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp.fst'.fst')
  have ho := other_poly.comp (hn.prod (hp.snd'.prod (const [])))
  exact rat_le' (const (1/2)) (together_poly.comp (hp.fst'.prod (hv.prod ho)))

attribute [local irreducible] reachesHalf

theorem largeList_poly : ComputableInPolyTime largeList childInputEnc toursEncoding :=
  filterWith reachesHalf_poly (fst rawDEnc toursEncoding) (snd rawDEnc toursEncoding)

theorem largeCount_poly : ComputableInPolyTime largeCount childInputEnc encNat :=
  unary_to_binary.comp ((length_list natEncoding).comp largeList_poly)
end

open Finset TSPGap Laminar Laminar.HeadTripod
variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)}

theorem half_iff (c : Prices n) (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (D V : Node) (hv : decode n V ⊆ decode n D) :
    reachesHalf (input c,xs) D V = true ↔
      1/2 ≤ pairSum (edgeVec n xs) (decode n V) (decode n D)ᶜ := by
  have he : decode n (other n D []) = (decode n D)ᶜ := by rw [decode_other,decode_nil,union_empty]
  have h : Disjoint (decode n V) (decode n (other n D [])) := by
    rw [he]
    exact disjoint_left.mpr fun _ hi hj => mem_compl.mp hj (hv hi)
  simp only [reachesHalf,normalize_input,Prim.cities_correct,decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ),Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,together_eq c hl hx h,he]

open RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
variable (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
  (C : ChildTrees d) (L : d.Schedules (Near.feasible_gap hx))
  {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
  (r : Fin n) (K : Nodes) (R : d.Region)

local notation "𝔇" => observed (T := T) hn C L (metric_gap hc) hK r (fun U => U ∈ readFamily n K) R

theorem poles_spec (hl : xs.length = (edgePairs n).length)
    (D : Node) (hd : decode n D = R.P) (V : Nodes)
    (hv : family n V = (HeadTripod.remaining L R).image R.kid)
    (hu : (V.map (decode n)).Nodup) :
    let p := (((input c,xs),D),V)
    family n (largeList p) = (𝔇).matrix.large.image R.kid ∧ largeCount p = (𝔇).matrix.large.card := by
  have hit (i : Fin R.children.card) (v : Node) (he : decode n v = R.kid i) :
      reachesHalf (input c,xs) D v = true ↔ (1:ℝ)/2 ≤ (𝔇).matrix.b i := by
    have sub : decode n v ⊆ decode n D := by
      rw [hd,he]
      exact (R.mem_children.mp (R.kid_mem i)).2
    rw [half_iff c hl hx _ _ sub,he,hd,observed_b]
    rfl
  have eq : family n (largeList (((input c,xs),D),V)) = (𝔇).matrix.large.image R.kid := by
    ext A
    rw [mem_family,mem_image]
    constructor
    · rintro ⟨v,hv',rfl⟩
      obtain ⟨hV,hh⟩ := List.mem_filter.mp hv'
      obtain ⟨i,hi,he⟩ := mem_image.mp (hv ▸ decode_mem n hV)
      exact ⟨i,mem_filter.mpr ⟨hi,(hit i v he.symm).mp hh⟩,he⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hr,hh⟩ := mem_filter.mp hi
      have hV : R.kid i ∈ family n V := by
        rw [hv]
        exact mem_image.mpr ⟨i,hr,rfl⟩
      obtain ⟨v,hv',he⟩ := mem_family.mp hV
      exact ⟨v,List.mem_filter.mpr ⟨hv',(hit i v he).mpr hh⟩,he⟩
  refine ⟨eq,?_⟩
  have nd : ((largeList (((input c,xs),D),V)).map (decode n)).Nodup :=
    hu.sublist (List.filter_sublist.map _)
  rw [largeCount,← List.length_map (f := decode n),← List.toFinset_card_of_nodup nd]
  exact (congrArg Finset.card eq).trans (card_image_of_injective _ R.kid_inj)

end Reservations.Paper
#print axioms Reservations.Paper.poles_spec
