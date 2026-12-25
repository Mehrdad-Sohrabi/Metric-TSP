import CloudSecondSamplerSize
import CloudCoverCanonicalSigns
import CloudCoverCompress
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Deterministic polynomial-time sampling and exact quotient joins
on the retained seeds. The partial population bound applies to every
encoded book, without a validity assumption. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 11300

namespace Select

def allowance (p : Book × Reduction) :=
  (jobsEnc (jobs p.1)).length + (matrixEnc (catalog p.1)).length

section
attribute [local irreducible] encBool encNat encUnary encList encPair encRat
    jobs catalog process initial paperPair

theorem sampler_poly {f : Compression} (hf : CompressionExact f) (ht : CompressionPoly f)
    (hg : CompressionGrowth f) :
    ComputableInPolyTime (fun p : Book × Reduction => sampler f p.1 p.2) baseEnc poolEnc := by
  obtain ⟨P,hp,hP⟩ := limit_of_growth hg
  have p := id' (encIn:=baseEnc)
  have c := catalog_poly.comp p.fst'
  have j := jobs_poly.comp p.fst'
  have b : PolyBounded (fun x => (baseEnc x).length) allowance :=
    j.polyBounded_length.add c.polyBounded_length
  have h := (space_poly hp).comp (g:=allowance) b
  refine foldlWith (step:=fun t : (Book × Reduction) × Matrix => process f t.1.1 t.1.2 t.2)
    (p.prod c) j (const initial) (process_poly ht) h ?_
  intro x i hi
  exact trace_size hf hP
    ((length_le_length_encList columnEnc (catalog x.1)).trans (Nat.le_add_left _ _))
    (Nat.le_add_right _ _) i hi

attribute [local irreducible] sampler

theorem outputs_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode)
    {f : Compression} (hf : CompressionExact f) (ht : CompressionPoly f)
    (hg : CompressionGrowth f) : SecondPoly (outputs solve f) := by
  have p := fst baseEnc seedMassEnc
  have s := (snd baseEnc seedMassEnc).fst'
  have a := p.snd'.prod s.fst'
  have b := (p.fst'.prod s.snd'.fst').prod s.snd'.snd'
  exact flatMapWith ((paperPair_poly hs).comp (a.prod b)) id' (sampler_poly hf ht hg)

end

end Select

theorem second_poly : SecondPoly (Select.outputs exactSolver compress) :=
  Select.outputs_poly solver_poly compress_exact compress_poly compress_growth

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.sampler_poly
#print axioms Reservations.Paper.Fair.Search.second_poly
