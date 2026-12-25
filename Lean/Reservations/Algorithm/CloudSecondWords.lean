import CloudSecondSheet
import CloudSecondOccurrences
import CloudCoverCanonicalProjection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Encoding of sets of witnesses by lists of coordinate words.  The order
and multiplicity of equal rows do not affect membership or inclusion. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

set_option linter.unusedSectionVars false

def insideRows (s t : Rows) := s.all (fun a => t.contains a)
def sameRows (s t : Rows) := insideRows s t && insideRows t s

def reductions (π : Reduction) (j : Owner) (b : Bool) :=
  (π.filter fun a => a.1 == (j.1.1,b)).map Prod.snd

def agreements (p : Book) (π : Reduction) (j : Owner) (b : Bool) :=
  (reductions π j b).map (xorBits p.1.1 (markWord p.1.1 j))

def wordIsSlot (p : Book) (u : Bits) :=
  p.2.1.2.any fun i => [true,false].any fun b => u == slotWord i b

def requiredSlots (p : Book) (π : Reduction) (j : Owner) (b : Bool) :=
  (agreements p π j b).filter (wordIsSlot p)

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {a b : A} {U V : Rows} {H K : Finset A} {π : Reduction} {δ : D.Descending}

namespace Words

theorem singleton (ha : D.Below D.n a) : Words D {a} [queryAt D D.n a] := by
  constructor
  · simpa using ha
  simp

theorem cons (ha : D.Below D.n a) (h : Words D H U) :
    Words D (insert a H) (queryAt D D.n a :: U) := by
  constructor
  · intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ha
    exact h.1 _ hb
  intro u
  simp only [List.mem_cons,h.2,mem_insert]
  constructor
  · rintro (rfl|⟨c,hc,e⟩)
    · exact ⟨a,.inl rfl,rfl⟩
    exact ⟨c,.inr hc,e⟩
  rintro ⟨c,(rfl|hc),e⟩
  · exact .inl e
  exact .inr ⟨c,hc,e⟩

theorem duo (ha : D.Below D.n a) (hb : D.Below D.n b) :
    Words D {a,b} [queryAt D D.n a,queryAt D D.n b] :=
  cons ha (singleton hb)

theorem mem (hc : D.Coordinates) (h : Words D H U) (ha : D.Below D.n a) :
    queryAt D D.n a ∈ U ↔ a ∈ H := by
  rw [h.2]
  constructor
  · rintro ⟨b,hb,e⟩
    exact ((query_eq_iff hc ha (h.1 _ hb)).mp e).symm ▸ hb
  exact fun hh => ⟨_,hh,rfl⟩

theorem inside (hc : D.Coordinates) (h : Words D H U) (g : Words D K V) :
    insideRows U V = true ↔ H ⊆ K := by
  simp only [insideRows,List.all_eq_true,List.contains_iff_mem]
  constructor
  · intro sub a ha
    exact (g.mem hc (h.1 _ ha)).mp (sub _ ((h.2 _).mpr ⟨a,ha,rfl⟩))
  intro sub u hu
  obtain ⟨a,ha,rfl⟩ := (h.2 _).mp hu
  exact (g.2 _).mpr ⟨a,sub ha,rfl⟩

theorem same (hc : D.Coordinates) (h : Words D H U) (g : Words D K V) :
    sameRows U V = true ↔ H = K := by
  rw [sameRows,Bool.and_eq_true,h.inside hc g,g.inside hc h]
  exact ⟨fun s => Subset.antisymm s.1 s.2,fun e => ⟨e.subset,e.symm.subset⟩⟩

end Words

theorem reductions_iff (hπ : Reflects π D own δ) (j : J) (b : Bool) :
    Words D (δ.red j b) (reductions π (own j) b) := by
  constructor
  · intro a ha
    obtain ⟨i,d,_,rfl⟩ := δ.slots j b a ha
    exact fun t ht => (D.top i d).1 t ((D.bound i).trans_le ht)
  intro u
  rw [← hπ]
  simp only [reductions,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨k,w⟩,⟨hw,he⟩,rfl⟩
    rw [← he]
    exact hw
  exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

namespace Reads
variable (h : Reads p D e B edge w r row own)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hc : D.Coordinates)
include h hb

theorem agreements_iff (hπ : Reflects π D own δ) (j : J) (b : Bool) :
    Words D ((δ.red j b).image fun c => D.mark j + c) (agreements p π (own j) b) := by
  have rd := reductions_iff hπ j b
  constructor
  · intro a ha
    obtain ⟨c,hm,rfl⟩ := mem_image.mp ha
    exact below_sum (D.mark_below j) (rd.1 _ hm)
  intro u
  rw [agreements,List.mem_map,h.markWord_eq hb,h.width]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨c,hm,rfl⟩ := (rd.2 _).mp hv
    exact ⟨_,mem_image.mpr ⟨_,hm,rfl⟩,query_sum (D.mark_below j) (rd.1 c hm)⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨c,hm,rfl⟩ := mem_image.mp ha
  exact ⟨_,(rd.2 _).mpr ⟨c,hm,rfl⟩,query_sum (D.mark_below j) (rd.1 c hm)⟩

include hc

theorem wordIsSlot_iff (ha : D.Below D.n a) :
    wordIsSlot p (queryAt D D.n a) = true ↔ ∃ k d, a = D.value k d := by
  simp only [wordIsSlot,List.any_eq_true,h.owner_mem,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,b,_,he⟩
    rw [h.slotWord_eq] at he
    exact ⟨i,b,(query_eq_iff hc ha (below_value hb _ _)).mp he⟩
  rintro ⟨i,b,rfl⟩
  exact ⟨_,⟨i,rfl⟩,b,by cases b <;> simp,(h.slotWord_eq _ _).symm⟩

theorem requiredSlots_iff (hπ : Reflects π D own δ) (j : J) (b : Bool) :
    Words D (D.forcedW (δ.red j b) j) (requiredSlots p π (own j) b) := by
  have hw := h.agreements_iff hb hπ j b
  have test (a : A) : a ∈ D.forcedW (δ.red j b) j ↔
      a ∈ (δ.red j b).image (fun c => D.mark j + c) ∧ ∃ k e, a = D.value k e := by
    rw [D.mem_forcedW,mem_image]
  constructor
  · intro a ha
    exact hw.1 _ ((test _).mp ha).1
  intro u
  rw [requiredSlots,List.mem_filter,hw.2]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hs⟩
    exact ⟨a,(test _).mpr ⟨ha,(h.wordIsSlot_iff hb hc (hw.1 _ ha)).mp hs⟩,rfl⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨ha,hs⟩ := (test _).mp ha
  exact ⟨⟨a,ha,rfl⟩,(h.wordIsSlot_iff hb hc (hw.1 _ ha)).mpr hs⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.requiredSlots_iff
