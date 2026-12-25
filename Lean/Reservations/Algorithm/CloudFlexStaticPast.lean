import CloudFlexStaticTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reconstruct the compressed marker clock by comparing prices -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1250000
set_option maxRecDepth 9500

def earlier (l b : Line) := decide (b.1.1.2.1 < l.1.1.2.1)
def clock (A : List Line) (l : Line) := (A.filter (earlier l)).length
def entry (A : List Line) (l : Line) : MarkerBuild.Past :=
  (clock A l,l.1.2.2.1,l.1.2.2.2.1)
def past (r : Rule) := r.2.map (entry r.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)} {i : Fin L.m}
  {r : Rule} {a : Fin L.m → Line} {l : Line}

theorem clock_eq (ok : ∀ j, At W code j (a j).1) (f : At W code i l.1) :
    clock ((List.finRange L.m).map a) l = Orient.Timed.bandNum L i := by
  rw [clock,List.filter_map,List.length_map,
    ←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),Orient.Timed.bandNum]
  apply congrArg Finset.card
  ext j
  simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,mem_filter,mem_univ,true_and,
    Function.comp_apply,earlier,decide_eq_true_eq]
  rw [← Rat.cast_lt (K:=ℝ),(ok j).price,f.price,topPrice,topPrice,d.strict_price.lt_iff_lt,
    add_lt_add_iff_right]

theorem Book.clock (h : Book W code S r) (f : At W code i l.1) :
    OldRows.clock r.2 l = Orient.Timed.bandNum L i := by
  obtain ⟨a,eq,ok⟩ := h.listing
  rw [eq]
  exact clock_eq (fun j => (ok j).1) f

theorem Book.past (h : Book W code S r) :
    ∃ old : Fin L.m → MarkerBuild.Past, OldRows.past r = (List.finRange L.m).map old ∧
      (∀ i, (old i).1 = Orient.Timed.bandNum L i) ∧
      (∀ i, Names (W.plan.a i) (old i).2.1) ∧
      (∀ i, Names (W.plan.b i) (old i).2.2) := by
  obtain ⟨a,eq,ok⟩ := h.listing
  refine ⟨fun j => entry r.2 (a j),?_,fun i => h.clock (ok i).1,fun i => (ok i).1.link,
    fun i => (ok i).1.mate⟩
  rw [OldRows.past,eq,List.map_map]
  rfl
end

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool

theorem earlier_poly : ComputableInPolyTime (fun p : Line × Line => earlier p.1 p.2)
    (encPair lineCode lineCode) encBool :=
  rat_lt' (snd lineCode lineCode).fst'.fst'.snd'.fst' (fst lineCode lineCode).fst'.fst'.snd'.fst'

theorem clock_poly : ComputableInPolyTime (fun p : List Line × Line => clock p.1 p.2)
    (encPair listCode lineCode) encNat :=
  unary_to_binary.comp ((length_list lineCode).comp
    (filterWith earlier_poly (snd listCode lineCode) (fst listCode lineCode)))

theorem entry_poly : ComputableInPolyTime (fun p : List Line × Line => entry p.1 p.2)
    (encPair listCode lineCode) MarkerBuild.pastCode := by
  have x := (snd listCode lineCode).fst'.snd'.snd'
  exact clock_poly.prod (x.fst'.prod x.snd'.fst')

theorem past_poly : ComputableInPolyTime past ruleCode (encList MarkerBuild.pastCode) :=
  mapWith entry_poly (snd nodeCode listCode) (snd nodeCode listCode)

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Book.past
#print axioms Reservations.Paper.Cable.OldRows.past_poly

