import CloudCoverCompressionGrowth
import CloudDirectionStepTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The whole elimination loop is polynomial time. All reachable
tables retain original seeds and observation vectors, and the additive
mass bound controls the only part that can grow. -/
namespace Reservations.Paper.Fair.Search.Reduce
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400

variable {d : Direction} {n : ℕ} {L : Table}

def space (P : ℕ → ℕ) (a : ℕ) := a * (2*(a + 2*(a + a*(P a+1))) + 1)

theorem space_poly {P : ℕ → ℕ} (hp : PolyBounded id P) :
    PolyBounded id (space P) := by
  have h := PolyBounded.self.add (PolyBounded.self.mul (hp.add (.const 1)))
  have l := PolyBounded.self.add ((PolyBounded.const 2).mul h)
  exact PolyBounded.self.mul (((PolyBounded.const 2).mul l).add (.const 1))

theorem trace_size {P : ℕ → ℕ} (hd : DirectionExact d) (hP : MatrixBound d P)
    (k : ℕ) (hk : k ≤ L.length) :
    (tableEnc ((step d n)^[k] L)).length ≤ space P (compressionEnc (n,L)).length := by
  let a := (compressionEnc (n,L)).length
  have h₀ : (tableEnc L).length ≤ a := length_le_encPair_right encUnary tableEnc (n,L)
  have h₁ : n + L.length ≤ a := by
    have h := length_le_length_encList taggedSeedEnc L
    simp only [a,compressionEnc,length_encPair,unary_size]
    omega
  have h₂ : ∀ x ∈ L, (taggedSeedEnc x).length ≤ a :=
    fun x hx => (member_size _ hx).trans h₀
  have hm : Bounded L a := by
    intro x hx
    have e := h₂ x hx
    simp only [taggedSeedEnc,seedMassEnc,length_encPair] at e
    omega
  have h₃ := trace_growth hd hP h₁ hm k
  have h₄ : ∀ x ∈ (step d n)^[k] L,
      (taggedSeedEnc x).length ≤ a + 2*(a + a*(P a+1)) := by
    intro x hx
    obtain ⟨y,hy,he,hf⟩ := trace_from hx
    have htag := h₂ _ hy
    have price := h₃ _ hx
    have km := Nat.mul_le_mul_right (P a+1) (by omega : k ≤ a)
    simp only [taggedSeedEnc,seedMassEnc,length_encPair,he,hf] at htag ⊢
    omega
  have h₅ : ((step d n)^[k] L).length ≤ a := (trace_length k).trans (by omega)
  exact (list_size _ _ h₄).trans (Nat.mul_le_mul_right _ h₅)

section
attribute [local irreducible] encUnary encNat encList encPair step

theorem run_poly (hd : DirectionExact d) (ht : DirectionPoly d) :
    ComputableInPolyTime (fun p : ℕ × Table => run d p.1 p.2) compressionEnc tableEnc := by
  obtain ⟨P,hp,hP⟩ := direction_bound ht
  have i := snd encUnary tableEnc
  have b := PolyBounded.of_polynomiallyBounded (fun x => (compressionEnc x).length)
    (space_poly hp).polynomiallyBounded
  exact iterateWith (step:=step d) (fst encUnary tableEnc)
    ((length_list taggedSeedEnc).comp i) i (step_poly ht) b
    (fun _ k hk => trace_size hd hP k hk)

attribute [local irreducible] run

theorem compress_poly (hd : DirectionExact d) (ht : DirectionPoly d) :
    CompressionPoly (compress d) :=
  (ComputableInPolyTime.map (id' (encIn:=taggedSeedEnc)).fst').comp (run_poly hd ht)

end
end Reservations.Paper.Fair.Search.Reduce
#print axioms Reservations.Paper.Fair.Search.Reduce.compress_poly
