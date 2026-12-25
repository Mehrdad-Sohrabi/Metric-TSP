import CloudSecondWitness
import CloudSecondCommon
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Building and using the selective pass from the reduced projection, a list
of optional witness coin outcomes, and the mask and designation words. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

set_option linter.unusedSectionVars false

abbrev Flags := List (ℕ × Bool)
def localClauses (p : Book) (π : Reduction) (f : Flags) (a : Owner) (b : Bool) :=
  commonClauses p a ++
    ((witnessWords p π a b (f.contains (a.1.1,b))) ++ agreements p π a b).map (fun u => [u])

def bindClauses (p : Book) (π : Reduction) (f : Flags) (a : Owner) (b : Bool) : Sheet :=
  (localClauses p π f a b).map fun us => ((a.1.1,b),us)

def assemble (p : Book) (π : Reduction) (f : Flags) : Sheet :=
  p.2.1.2.flatMap fun a => bindClauses p π f a true ++ bindClauses p π f a false

def paperPair (solve : JoinSolver) (π : Reduction) (f : Flags) (p : Book) (v d : Bits) :=
  selectivePair solve (assemble p π f) p v d

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {j : J} {b : Bool} {π : Reduction} {δ : D.Descending} {ω : TrialWords J} {f : Flags}

def Flashes (f : Flags) (own : J → Owner) (ω : TrialWords J) :=
  ∀ j b, f.contains ((own j).1.1,b) = true ↔ TrialWords.includeExtra ω j b

namespace Reads
section
variable (h : Reads p D e B edge w r row own)
include h

theorem coin_id {i j : J} (he : (own i).1.1 = (own j).1.1) : i = j := by
  rw [h.coin,h.coin] at he
  exact e.injective (Fin.ext (Nat.add_left_cancel he))

theorem assemble_mem (π : Reduction) (f : Flags) (j : J) (b : Bool) (U : Rows) :
    (((own j).1.1,b),U) ∈ assemble p π f ↔ U ∈ localClauses p π f (own j) b := by
  simp only [assemble,List.mem_flatMap,h.owner_mem,List.mem_append,bindClauses,List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,⟨V,hv,⟨he,rfl⟩,rfl⟩|⟨V,hv,⟨he,rfl⟩,rfl⟩⟩ <;>
      obtain rfl := h.coin_id he <;> exact hv
  intro hu
  refine ⟨_,⟨j,rfl⟩,?_⟩
  cases b
  · exact .inr ⟨_,hu,⟨rfl,rfl⟩,rfl⟩
  exact .inl ⟨_,hu,⟨rfl,rfl⟩,rfl⟩

variable (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i)) (hh : D.Distinct)
    (hπ : Reflects π D own δ) (hf : Flashes f own ω)
include hc hb hh hπ hf

theorem assemble_spec : Expresses (assemble p π f) D own (δ.tests hh ω) := by
  intro j b
  have hw := h.witnessWords_eq hc hb hh hπ (hf j b)
  have ha := h.agreements_iff hb hπ j b
  simp only [h.assemble_mem,localClauses,List.mem_append,List.mem_map]
  constructor
  · intro H hg
    rcases hg with he | ⟨a,ha,rfl⟩ | ⟨c,hm,rfl⟩
    · obtain ⟨U,hu,hhw⟩ := h.commonClauses_complete hc hb hh he
      exact ⟨U,.inl hu,hhw⟩
    · exact ⟨_,.inr ⟨_,.inl ((hw.2 _).mpr ⟨a,ha,rfl⟩),rfl⟩,Words.singleton (hw.1 _ ha)⟩
    have hm' : D.mark j + c ∈ (δ.red j b).image (fun c => D.mark j + c) :=
      mem_image.mpr ⟨c,hm,rfl⟩
    exact ⟨_,.inr ⟨_,.inr ((ha.2 _).mpr ⟨_,hm',rfl⟩),rfl⟩,Words.singleton (ha.1 _ hm')⟩
  rintro U (hu | ⟨u,hu|hu,rfl⟩)
  · obtain ⟨H,he,hhw⟩ := h.commonClauses_sound hc hb hh hu
    exact ⟨H,.inl he,hhw⟩
  · obtain ⟨a,hm,rfl⟩ := (hw.2 _).mp hu
    exact ⟨{a},.inr (.inl ⟨a,hm,rfl⟩),Words.singleton (hw.1 _ hm)⟩
  obtain ⟨a,hm,rfl⟩ := (ha.2 _).mp hu
  obtain ⟨c,hm',rfl⟩ := mem_image.mp hm
  exact ⟨{_},.inr (.inr ⟨c,hm',rfl⟩),Words.singleton (ha.1 _ hm)⟩
end

variable {solve : JoinSolver} {u : I → ℝ} {t m₀ : J → ℝ}
    {v d : Bits} {x : Mask A} {s : J → Bool}

theorem paperPair_spec (h : Reads p D e B edge (D.ordinary u r t) m₀ row own)
    (hs : Solves solve) (hg : Cographic G edge D.raw)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i)) (hh : D.Distinct)
    (hπ : Reflects π D own δ) (hf : Flashes f own ω)
    (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1)
    (hsd : ∀ j, d.contains (own j).1.1 = s j) :
    ∃ z ∈ paperPair solve π f p v d, ∃ y : Mask A, Encoded D row z y ∧
      D.evaluation u r t m₀ (selectionPrice (D.LR (D.paperRule (δ.tests hh ω)) x s D.n) x) ≤
        D.val u r t m₀ y :=
  h.selectivePair_spec hs hg hc hb hx hsd (h.assemble_spec hc hb hh hπ hf) ((δ.scan hh).sound ω)

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.paperPair_spec
