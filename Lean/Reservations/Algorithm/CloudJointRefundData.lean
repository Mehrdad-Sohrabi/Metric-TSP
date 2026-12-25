import CloudJointRefundDecision
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Rational input for the ordered completion

Only the levels of selected sites are enumerated. Multiple sites
at the same price are harmless since the output is a membership table. -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 840000
set_option maxRecDepth 10500
open PriorityRefund OldRows

abbrev Input := ((Program × ℚ) × Forest) × List (ℚ × Index)

def selected (a : Program) (s : Sample) : Bool :=
  Due.selected ((OldRows.arranged a.2).getD s.1.1.1 default)

def sites (a : Program) := (OldRows.sequence a.2).filter (selected a)

def hits (a : Program) (s : Sample) (e : Index) :=
  decide (price s ≤ amount a e) && decide (amount a e < s.1.2.1)

def early (b : Input) (s : Sample) (e : Index) :=
  decide (time b.1.1.1 e = 0) && decide (amount b.1.1.1 e < Due.limit (price s) b.1.1.2)

def relevant (b : Input) (s : Sample) (e : Index) :=
  hits b.1.1.1 s e && !(early b s e)

def cut (b : Input) (s : Sample) :=
  (mirror b.1.1.1.1.2).filter (relevant b s)

def omitted (b : Input) (s : Sample) :=
  mirror ((b.2.filter fun z => decide (z.1 = price s)).map Prod.snd)

def eligible (b : Input) (s : Sample) :=
  keepBase (cut b s) (omitted b s)

def query (b : Input) (s : Sample) (e : Index) : Tree :=
  let a := b.1.1.1
  let init := OldRows.lower a.1.1 (OldRows.sequence a.2) s (Due.limit (price s) b.1.1.2)
  (Market.vertices a.1.1.1,
    (init ++ current b.1.2 s) ++ (eligible b s).filter (precedes a e))

def accept (b : Input) (s : Sample) (e : Index) : Bool :=
  !((layer (query b s e) (e.1,e.1) e.1 (query b s e).1.length).contains e.2)

def kept (b : Input) (s : Sample) := (eligible b s).filter (accept b s)
def missed (b : Input) (s : Sample) := keepBase (cut b s) (kept b s)
def rejects (b : Input) := (sites b.1.1.1).flatMap (missed b)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {u v : Fin (n+1)} {e : Index}

variable {rx : RationalData x} {b : Input}
attribute [local irreducible] Assembly.Discount.levels Assembly.Discount.activeSpokes Assembly.Discount.Cutoff.discard PriorityRefund.band


structure Ready (W : Realized L T) (rx : RationalData x)
    (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (b : Input) : Prop where
  good : Good W b.1.1.1
  sim : Due.Simulates d (Assembly.Discount.levels L rx) h b.1.1.2
  listed : Listed (Assembly.Discount.levels L rx) A hh b.1.2
  excluded : ∀ j ∈ Assembly.Discount.levels L rx, ∀ p : ℚ, (p:ℝ) = d.s j →
    ∀ u v : Fin (n+1), s(u,v) ∈ PriorityRefund.band L h T j →
      ((u.val,v.val) ∈ mirror ((b.2.filter fun z => decide (z.1 = p)).map Prod.snd) ↔
        discard (Assembly.Discount.levels L rx) A h s(u,v))

attribute [local irreducible] Due.selected OldRows.arranged OldRows.sequence hits early rank price time amount Due.limit

theorem selected_iff (ok : Good W a) (rx : RationalData x) (hs : At W (OldRows.code L) i s) :
    selected a s = true ↔ i ∈ Assembly.Discount.activeSpokes L rx := by
  have ord : Due.Ordered L (OldRows.arranged a.2) := ⟨ok.table.arranged⟩
  rw [selected,hs.rank,Due.Valid.selected_iff (ord.atIndex i) rx]

theorem sites_spec (ok : Good W a) (rx : RationalData x) :
    (∀ s ∈ sites a, ∃ i : Fin L.m, (L.site i).level ∈ (Assembly.Discount.levels L rx) ∧ At W (OldRows.code L) i s) ∧
    (∀ j ∈ (Assembly.Discount.levels L rx), ∃ i : Fin L.m, ∃ s ∈ sites a,
      (L.site i).level = j ∧ At W (OldRows.code L) i s) := by
  unfold Assembly.Discount.levels
  obtain ⟨g,eq,hg⟩ := ok.table.listing.listing
  constructor
  · intro s hs
    obtain ⟨hit,sel⟩ := List.mem_filter.mp hs
    rw [eq] at hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact ⟨i,mem_image_of_mem _ ((selected_iff ok rx (hg i)).mp sel),hg i⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  refine ⟨i,g i,List.mem_filter.mpr ⟨?_,(selected_iff ok rx (hg i)).mpr hi⟩,rfl,hg i⟩
  rw [eq]
  exact List.mem_map_of_mem (List.mem_finRange _)

theorem hits_iff (ok : Good W a) (hs : At W (OldRows.code L) i s) (u v : Fin (n+1)) :
    hits a s (u.val,v.val) = true ↔ d.band s(u,v) = d.s (L.site i).level := by
  rw [hits,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,←Rat.cast_le (K:=ℝ),
    ←Rat.cast_lt (K:=ℝ),amount_eq ok,price_eq hs,hs.price,d.band_eq]
  rfl

namespace Ready
variable (ok : Ready W rx A hh b) (hs : At W (OldRows.code L) i s)
    (hj : (L.site i).level ∈ (Assembly.Discount.levels L rx))

include ok hs hj

theorem early_iff (ne : u ≠ v) :
    early b s (u.val,v.val) = true ↔ L.stage s(u,v) = 0 ∧
      c s(u,v) < ceiling d (L.site i).level h := by
  rw [early,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,time_eq ok.good ne,
    ←Rat.cast_lt (K:=ℝ),amount_eq ok.good,←(ok.sim _ hj _ (price_eq hs) s(u,v)).1]

theorem cut_spec (hT : Bands.Greedy L.priorityKey T) :
    Records (PriorityRefund.band L h T (L.site i).level) (cut b s) := by
  intro u v
  rw [cut,List.mem_filter,ok.good.tree.treeRecords u v,PriorityRefund.band,mem_filter]
  refine and_congr_right fun he => ?_
  have ne : u ≠ v := by simpa [TSPGap.edgeFinset] using subset_edgeFinset_of_isSpanningTree hT.tree he
  rw [relevant,Bool.and_eq_true,hits_iff ok.good hs,Bool.not_eq_true',←Bool.not_eq_true,
    ok.early_iff hs hj ne,not_and,not_lt]

theorem eligible_spec (hT : Bands.Greedy L.priorityKey T) :
    Records (PriorityRefund.available L h T (discard ((Assembly.Discount.levels L rx)) A h) (L.site i).level) (eligible b s) := by
  intro u v
  rw [eligible,keepBase,List.mem_filter,ok.cut_spec hs hj hT u v,
    PriorityRefund.available,mem_filter]
  refine and_congr_right fun he => ?_
  rw [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,omitted,
    ok.excluded _ hj _ (price_eq hs) u v he]

end Ready
end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.Ready.eligible_spec
