import CloudKeepOpenReady
import CloudBlockOpening
import CloudFlexWalkContrib
import CloudFlexRise
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering the opening sequence from unordered location records -/
namespace Reservations.Paper.Basis.Pairs
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Laminar
open Bands Region Region.Step Region.Schedule Schedules Grid Route Residual Paths.Pairs
open Paper.Cable Flex Flex.Measure SmallCut MetricTSP ScanPrice
set_option maxHeartbeats 2300000
set_option maxRecDepth 10600

abbrev Calendar := (ℕ × ℕ) × List Location
abbrev Opening := (Rate × ScanPrice.Ledger) × ℕ × List Location

def moment (z : ℕ × ℕ) (p : Location) :=
  z.2 - (distinctCells z.1 (liveAt p)).length

def slot (z : Calendar) (k : ℕ) := z.2.filter fun p => decide (moment z.1 p = k)

def times (z : Calendar) := (List.range (z.1.2+1)).filter fun k => !(slot z k).isEmpty

def firstAt (z : Calendar) (k : ℕ) := (slot z k).headD (([],[]),[],[])

def book (z : Calendar) := (times z).map (firstAt z)

def prepare (z : Opening) :=
  (book ((z.1.1.1.1,z.2.1),z.2.2)).map (ticket z.1.1 z.1.2)

noncomputable section
open scoped Classical
variable {n m : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {R : d.Region} {cs xs : List ℚ} {s : ℚ}
    {P : List Location} {M : ScanPrice.Ledger} {q : Region.Schedule R R.children}

local notation "v₀" => ((n,cs,xs),s)
local notation "Z₀" => ((n,m),P)

private theorem live_count (n : ℕ) (K : Cells) :
    (distinctCells n K).length = (reads n K).card := by
  have nd := distinct_spec n K [] (by simp)
  have same : ((distinctCells n K).map (members n)).toFinset = reads n K := by
    ext U
    simp only [reads,List.mem_toFinset,distinctCells,nd.2,List.map_nil,List.not_mem_nil,or_false]
  rw [← same,distinctCells,List.toFinset_card_of_nodup nd.1,List.length_map]

theorem unique (w : R.children.card ≤ m) {u v : Region.Step n}
    (hu : u ∈ q.steps) (hv : v ∈ q.steps)
    (he : m - u.live.card = m - v.live.card) : u = v := by
  have u' := (card_le_card (q.initial _ hu)).trans w
  have v' := (card_le_card (q.initial _ hv)).trans w
  by_contra ne
  rcases q.order u hu v hv ne with sub|sub
  · have lt := (card_le_card sub).trans_lt
      (card_lt_card (rest_strict (q.selected _ hu).toAvailable))
    omega
  have lt := (card_le_card sub).trans_lt
    (card_lt_card (rest_strict (q.selected _ hv).toAvailable))
  omega

theorem appears (all : StepsFor q P) {t} (ht : t ∈ q.steps) :
    m - t.live.card ∈ times Z₀ := by
  obtain ⟨p,hp,h⟩ := all.complete t ht
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)),?_⟩
  have hit : p ∈ slot Z₀ (m - t.live.card) := by
    exact List.mem_filter.mpr ⟨hp,decide_eq_true (by
      rw [moment,live_count,reads,h.liveAt_eq (q.selected _ ht).toAvailable])⟩
  rw [Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff]
  exact List.ne_nil_of_mem hit

theorem locate (all : StepsFor q P) (k) (hk : k ∈ times Z₀) :
    ∃ t ∈ q.steps, AtStep t (firstAt Z₀ k) ∧ m - t.live.card = k := by
  have ne := (List.mem_filter.mp hk).2
  rw [Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff] at ne
  have hit : firstAt Z₀ k ∈ slot Z₀ k := by
    unfold firstAt
    cases eq : slot Z₀ k with
    | nil => exact (ne eq).elim
    | cons => simp
  obtain ⟨hp,eq⟩ := List.mem_filter.mp hit
  obtain ⟨t,ht,hp'⟩ := all.sound _ hp
  refine ⟨_,ht,hp',?_⟩
  rw [decide_eq_true_eq,moment,live_count,reads,hp'.liveAt_eq (q.selected _ ht).toAvailable] at eq
  exact eq

theorem prepare_spec (w : R.children.card ≤ m) (all : StepsFor (L.localPlan R) P)
    (h : Context R cs xs s) (hm : LedgerFor (L.quoted (Grid.PriceFamily.paperChords L) R) s M) :
    Packed L R (prepare ((v₀,M),m,P)) := by
  let : Nonempty (Region.Step n) := ⟨⟨∅,∅,∅,∅⟩⟩
  choose! t ht info eq using locate (m:=m) all
  let label := fun r : Region.Step n => ticket v₀ M (firstAt Z₀ (m - r.live.card))
  have order : (times Z₀).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have back (r) (hr : r ∈ (L.localPlan R).steps) :
      t (m - r.live.card) = r := unique w (ht _ (appears all hr)) hr (eq _ (appears all hr))
  refine ⟨(times Z₀).map t,label,?_,?_,?_,?_,?_⟩
  · apply List.Nodup.map_on _ (order.imp (fun {_ _} h => ne_of_lt h))
    intro a ha b hb e
    exact (eq a ha).symm.trans (by rw [e,eq _ hb])
  · ext r
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ht k hk
    exact fun hr => ⟨_,appears all hr,back _ hr⟩
  · rw [List.pairwise_map]
    apply order.imp_of_mem
    intro a b ha hb lt
    have := (eq a ha).trans_lt (lt.trans_eq (eq b hb).symm)
    omega
  · rw [prepare,book,List.map_map,List.map_map]
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp_apply,label,eq k hk]
  intro r hr
  have here := info _ (appears all hr)
  rw [back r hr] at here
  exact ready h here ((L.localPlan R).selected _ hr).toAvailable hm

end
end Reservations.Paper.Basis.Pairs
#print axioms Reservations.Paper.Basis.Pairs.prepare_spec
