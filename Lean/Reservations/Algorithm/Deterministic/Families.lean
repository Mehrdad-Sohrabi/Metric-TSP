module

public import Deterministic.Candidates
public import Deterministic.FiniteLaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! ## Uniform enumeration of trials with optional conditional exposure -/

@[expose] public section

namespace Reservations
open MetricTSP Turing Turing.MultiTapeTM

abbrev Data := List ℕ × List ℚ
abbrev dataEncoding := encPair natEncoding vectorEncoding

/-- Concatenate the candidates from a fixed family of procedures. -/
def collect (gs : List Generator) (p : Data) : Menu := gs.flatMap (fun g => g p)

theorem collect_time (gs : List Generator) (ht : ∀ g ∈ gs, GenerationTime g) :
    GenerationTime (collect gs) :=
  ComputableInPolyTime.flatMapConst gs (f := fun p g => g p) ht

/-- To certify the whole family, it suffices to prove validity procedure by
procedure and find one winning procedure for each positive-cost instance. -/
theorem collect_good {n : ℕ} {c : Fin n → Fin n → ℕ} {x : Sym2 (Fin n) → ℝ}
    {gs : List Generator} {p : Data} (hv : ∀ g ∈ gs, Valid n (g p))
    (hw : 0 < lpCost (symCost c) x → ∃ g ∈ gs, GoodMenu c x (g p)) :
    GoodMenu c x (collect gs p) := by
  constructor
  · intro e he
    obtain ⟨g, hg, hmem⟩ := List.mem_flatMap.mp he
    exact hv g hg e hmem
  · intro hp
    obtain ⟨g, hg, hgood⟩ := hw hp
    obtain ⟨e, he, hm⟩ := hgood.2 hp
    exact ⟨e, List.mem_flatMap.mpr ⟨g, hg, he⟩, hm⟩

variable {ι : Type}

/-- The trial labels can encode cutoffs, orientations or other parameters.
One call to the exposure routine is made for each label. Setting the count
to zero implements trials that need no conditional decisions. -/
def trials (labels : Data → List ι) (F : Exposure.Score (Data × ι))
    (count : Data × ι → ℕ) (build : (Data × ι) × List Bool → Menu) : Generator :=
  fun p => (labels p).flatMap fun i => build ((p, i), Exposure.run F count (p, i))

theorem trials_time {e : ι ↪ List Bool} {labels : Data → List ι}
    {F : Exposure.Score (Data × ι)} {count : Data × ι → ℕ}
    {build : (Data × ι) × List Bool → Menu}
    (hl : ComputableInPolyTime labels dataEncoding (encList e))
    (hf : ComputableInPolyTime F (encPair (encPair dataEncoding e) encBits)
      Exposure.statsEncoding)
    (hk : ComputableInPolyTime count (encPair dataEncoding e) encUnary)
    (hb : ComputableInPolyTime build (encPair (encPair dataEncoding e) encBits) menuEncoding) :
    GenerationTime (trials labels F count build) := by
  have hr := Exposure.run_poly hf hk
  have ht := hb.comp (ComputableInPolyTime.id'.prod hr)
  exact ComputableInPolyTime.flatMapWith ht ComputableInPolyTime.id' hl

end Reservations
