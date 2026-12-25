import PaperSide
import Reservations.HeadWitness
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The full admissibility test in §8

After checking the mass of the cut, reject a proposed inner set if it
leaves any retained strict ancestor, or splits an original cell outside D.
The retained list K can include extra walls decided farther up the tree.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine
set_option maxHeartbeats 2400000

abbrev Probe := SweepRoot × Nodes
abbrev probeEnc := encPair sweepRootEnc toursEncoding

def escapes (n : ℕ) (D I E : Node) :=
  within n D E && (!(within n E D) && !(within n I E))

def divides (n : ℕ) (D I A : Node) :=
  apart n A D && (!(within n A I) && !(within n A (other n D I)))

def admissible (p : Probe) (D I : Node) :=
  let m := p.1.1.1.1
  let n := Prim.cities (normalize m)
  side (m,p.1.1.2) p.1.2 D I &&
    (!(existsHit p.2 (escapes n D I)) &&
     !(existsHit (cellRows p.1.1.1) (divides n D I)))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair within apart other side cellRows

theorem escapes_poly :
    ComputableInPolyTime (fun p : (ℕ × Node × Node) × Node => escapes p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair npEnc natEncoding) encBool := by
  have hp := fst npEnc natEncoding
  have he := snd npEnc natEncoding
  have hn := hp.fst'
  have hd := hp.snd'.fst'
  have hi := hp.snd'.snd'
  have ha := within_poly.comp (hn.prod (hd.prod he))
  have hb := within_poly.comp (hn.prod (he.prod hd))
  have hc := within_poly.comp (hn.prod (hi.prod he))
  exact bool_and' ha (bool_and' (bool_not.comp hb) (bool_not.comp hc))

theorem divides_poly :
    ComputableInPolyTime (fun p : (ℕ × Node × Node) × Node => divides p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair npEnc natEncoding) encBool := by
  have hp := fst npEnc natEncoding
  have he := snd npEnc natEncoding
  have hn := hp.fst'
  have hd := hp.snd'.fst'
  have hi := hp.snd'.snd'
  have ha := apart_poly.comp (hn.prod (he.prod hd))
  have hb := within_poly.comp (hn.prod (he.prod hi))
  have hc := within_poly.comp (hn.prod (he.prod (other_poly.comp hp)))
  exact bool_and' ha (bool_and' (bool_not.comp hb) (bool_not.comp hc))

attribute [local irreducible] escapes divides

theorem admissible_poly :
    ComputableInPolyTime (fun q : Probe × Node × Node => admissible q.1 q.2.1 q.2.2)
      (encPair probeEnc pairEnc) encBool := by
  have hp := fst probeEnc pairEnc
  have hs := snd probeEnc pairEnc
  have hm := hp.fst'.fst'.fst'
  have hd := (hm.fst'.prod hp.fst'.fst'.snd').prod hp.fst'.snd'
  have hn := Prim.cities_poly.comp (normalize_poly.comp hm.fst')
  have ht := side_poly.comp (hd.prod hs)
  have hu := bool_not.comp (hit_poly escapes_poly (hn.prod hs) hp.snd')
  have hv := bool_not.comp (hit_poly divides_poly (hn.prod hs) (cellRows_poly.comp hm))
  exact bool_and' ht (bool_and' hu hv)
end

open Finset TSPGap Laminar
variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)}

theorem escape_iff (n : ℕ) (D I E : Node) :
    escapes n D I E = true ↔ decode n D ⊂ decode n E ∧ ¬ decode n I ⊆ decode n E := by
  simp only [escapes,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,within_iff]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem divides_iff (n : ℕ) (D I A : Node) :
    divides n D I A = true ↔ Disjoint (decode n A) (decode n D) ∧
      ¬ (decode n A ⊆ decode n I ∨ decode n A ⊆ (decode n D ∪ decode n I)ᶜ) := by
  simp only [divides,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,within_iff,
    apart_iff,decode_other,not_or]

theorem admissible_iff (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) (r : Fin n) (K : Nodes)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D I : Node) (hd : (decode n D).Nonempty) :
    admissible ((((input c,s),xs),r.val),K) D I = true ↔
      HeadTripod.Witness.admissible (d := d) hn r (· ∈ readFamily n K) (decode n D) (decode n I) := by
  simp only [admissible,normalize_input,Prim.cities_correct,Bool.and_eq_true,side_iff c hl hx,
    Bool.not_eq_true',← Bool.not_eq_true,existsHit_iff,escape_iff,divides_iff,
    HeadTripod.Witness.admissible]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h E _ hlt hkeep
      rcases (read_iff _ _).mp hkeep with rfl|⟨v,rfl⟩|⟨L,hL,rfl⟩
      · exact subset_univ _
      · obtain ⟨a,ha⟩ := hd
        have he := mem_singleton.mp (hlt.1 ha)
        exact False.elim (hlt.2 (singleton_subset_iff.mpr (he ▸ ha)))
      · exact Classical.byContradiction fun hbad => h ⟨L,hL,hlt,hbad⟩
    · rintro h ⟨A,hA,hlt,hbad⟩
      have hk' : decode n A ∈ readFamily n K := (read_iff _ _).mpr (.inr (.inr ⟨A,hA,rfl⟩))
      exact hbad (h _ (hk hk') hlt hk')
  · constructor
    · intro h A hA hdis
      rcases (mem_ofBands d hn).mp hA with ⟨i,hi⟩|ht|⟨v,rfl⟩
      · have ht : A ≠ univ := by
          intro he
          obtain ⟨v,hv⟩ := hd
          exact disjoint_left.mp hdis (he.symm ▸ mem_univ v) hv
        obtain ⟨L,hL,rfl⟩ := all_cells hc hs (cell_is_node hc hi) ht
        exact Classical.byContradiction fun hbad => h ⟨L,hL,hdis,hbad⟩
      · obtain ⟨v,hv⟩ := hd
        exact False.elim (disjoint_left.mp hdis (ht.symm ▸ mem_univ v) hv)
      · by_cases hv : v ∈ decode n I
        · exact .inl (singleton_subset_iff.mpr hv)
        exact .inr (singleton_subset_iff.mpr (mem_compl.mpr fun h =>
          (mem_union.mp h).elim (disjoint_singleton_left.mp hdis) hv))
    · rintro h ⟨A,hA,hdis,hbad⟩
      have hcell : decode n A ∈ (ofBands d hn).sets := by
        by_cases ht : decode n A = univ
        · exact ht.symm ▸ (ofBands d hn).top
        exact (mem_ofBands d hn).mpr (.inl (Bands.node_level (no_extra_cells hc hs hA) ht))
      exact hbad (h _ hcell hdis)

end Reservations.Paper
