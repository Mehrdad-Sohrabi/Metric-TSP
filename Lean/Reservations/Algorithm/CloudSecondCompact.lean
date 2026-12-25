import CloudSecondProbes
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A table of Boolean moments suffices to preserve all observable prices. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select

theorem compression_shares {f : Compression} (hf : CompressionExact f) (p : Book) (π : Reduction)
    (M : Matrix) (L : Pool) (hm : 0 < mass L) :
    0 < mass (compress f p π M L) ∧
    ∀ q ∈ M, shares (compress f p π M L) L (fun s => entry p π s q) := by
  let t := fun s i => (M.map (entry p π s)).getD i false
  let R := L.map (tagSeed p π M)
  have he : R.map Prod.fst = L := by simp [R,tagSeed,Function.comp_def]
  obtain ⟨a,ha,hu,hs⟩ := hf.exact M.length R t
    (by rintro x hx; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx; simp [tagSeed])
    (by rintro x hx; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx; intros; rfl)
  rw [he] at hu
  rw [he] at hs
  refine ⟨hu.symm ▸ mul_pos ha hm,fun q hq => ?_⟩
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hq
  have eq (s : Seed) : entry p π s M[i] = t s i := by
    simp [t,List.getD,hi]
  unfold shares mean compress
  change _ / mass (f M.length R) = _
  simp only [eq,total_gate,hu]
  field_simp
  exact hs i hi

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {π : Reduction} {C : Source D} {f : Compression}
def distribution (D : System I J A) (own : J → Owner) (L : Pool) : Mean J A :=
  fun g => mean L (fun s => g (unpack D own s))

def catalog (p : Book) := columns (probes p widthLimit) lengthLimit

theorem compact
    (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hπ : Reflects π D own C.δ)
    (hf : CompressionExact f) {L : Pool} (hm : 0 < mass L) {k : ℕ} {g : Price J A}
    (hg : Knows C k lengthLimit g) :
    distribution D own (compress f p π (catalog p) L) g = distribution D own L g := by
  obtain ⟨U,hU,ho,hd⟩ := hg
  refine share_functions (read := fun s => C.read (unpack D own s)) (ok:=Valid D k)
    ?_ _ U hU ho (fun _ _ he => hd _ _ he)
  intro q hq hq'
  let Q : Column := q.map fun a => (code D own a.1,a.2)
  have hQ : Q ∈ catalog p := by
    apply mem_columns (by simpa [Q] using hq)
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact code_mem h hb (hq' a ha)
  have eq : matchesAll (fun s => C.read (unpack D own s)) q =
      fun s => entry p π s Q := by
    funext s
    simp only [matchesAll,entry,Q,List.all_map,Function.comp_def]
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    rw [observe_code h hc hb hπ (hq' a ha)]
  rw [eq]
  exact (compression_shares hf p π (catalog p) L hm).2 _ hQ

end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.compact

