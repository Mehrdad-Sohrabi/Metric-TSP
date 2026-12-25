import CloudSecondAssembleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Contract of the exact small-support sampler. The mass scale
may change, but every binary moment has the same multiplier. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP
set_option maxHeartbeats 1800000
set_option maxRecDepth 9400

abbrev Seed := Flags × Bits × Bits
abbrev SeedMass := Seed × ℕ
abbrev TaggedSeed := SeedMass × List Bool
abbrev Compression := ℕ → List TaggedSeed → List SeedMass
abbrev seedEnc := encPair flagsEnc (encPair nodeCode nodeCode)
abbrev seedMassEnc := encPair seedEnc encNat
abbrev taggedSeedEnc := encPair seedMassEnc (encList encBool)
abbrev compressionEnc := encPair encUnary (encList taggedSeedEnc)

def CompressionPoly (f : Compression) : Prop :=
  ComputableInPolyTime (fun p : ℕ × List TaggedSeed => f p.1 p.2)
    compressionEnc (encList seedMassEnc)

def CompressionGrowth (f : Compression) : Prop :=
  ∃ P : ℕ → ℕ, PolyBounded id P ∧ ∀ (n M : ℕ) (L : List TaggedSeed),
    (∀ x ∈ L, (encNat x.1.2).length ≤ M) →
    ∀ y ∈ f n L, (encNat y.2).length ≤ M + P (n + L.length)

noncomputable section
def mass (v : List SeedMass) : ℝ := (v.map fun x => (x.2:ℝ)).sum

def moment (t : Seed → ℕ → Bool) (i : ℕ) (v : List SeedMass) : ℝ :=
  (v.map fun x => if t x.1 i then (x.2:ℝ) else 0).sum

structure CompressionExact (f : Compression) : Prop where
  short : ∀ n L, (f n L).length ≤ n+1
  kept : ∀ n L, ∀ y ∈ f n L, ∃ x ∈ L, y.1 = x.1.1
  exact : ∀ n L (t : Seed → ℕ → Bool),
    (∀ x ∈ L, x.2.length = n) →
    (∀ x ∈ L, ∀ i < n, x.2.getD i false = t x.1.1 i) →
    ∃ a : ℝ, 0 < a ∧ mass (f n L) = a * mass (L.map Prod.fst) ∧
      ∀ i < n, moment t i (f n L) = a * moment t i (L.map Prod.fst)
end

end Reservations.Paper.Fair.Search
