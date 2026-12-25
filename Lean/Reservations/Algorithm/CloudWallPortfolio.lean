import CloudWallSurplus
import CloudWallSite
import CloudWallBooked
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading every site cap from one ordered schedule -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Flex Flex.Measure
open Cable Cable.OldRows Manuscript.Sparse.Shore
set_option maxHeartbeats 2150000
set_option maxRecDepth 10500

abbrev Portfolio := (Vectors × Rows) × List Sample × List Evaluation

def quoteAt (p : Portfolio) (s : Sample) (g : Evaluation) :=
  let v := p.1.1
  let amount := surplus p.2.1 s g.1.2 p.1.2 v
  amounts (quotation v s g.1.2)
    (trialRate g,primaryExcess g + secondaryExcess g,amount)

def rowAt (p : Portfolio) (s : Sample) : View :=
  let g := p.2.2.getD s.1.1.1 default
  (g,lower p.1.1 p.2.1 s (threshold g))

def ledger (p : Portfolio) (s : Sample) : Record :=
  let v := rowAt p s
  record p.2.2 v (twin p.2.2 v.1) (quoteAt p s v.1)

def amountAt (p : Portfolio) (s : Sample) := price (ledger p s)

def active (p : Portfolio) (s : Sample) := decide (0 < amountAt p s)

def loose (p : Portfolio) (s : Sample) := active p s && !(focused (rowAt p s))

def pickIds (p : Portfolio) (test : Portfolio → Sample → Bool) :=
  (p.2.1.filter (test p)).map fun s => s.1.1.1

def positiveIds (p : Portfolio) := pickIds p active

def looseIds (p : Portfolio) := pickIds p loose

def prices (p : Portfolio) := p.2.1.map (amountAt p)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {i : Fin L.m}
  {G : List Evaluation} {s : Sample} {g : Evaluation} {p : Portfolio}

structure Ready (W : Realized L T) (code : ℤ ↪ ℕ) (p : Portfolio) : Prop where
  size : p.1.1.1 = n+1
  cost : edgeVec (n+1) p.1.1.2.1 = c
  value : edgeVec (n+1) p.1.1.2.2 = x
  tree : Records T p.1.2
  listing : Listing W code p.2.1
  order : Ordered L p.2.2
  owner : FirstOwner L

theorem Ordered.summaries (ord : Ordered L G) : Summaries L G := by
  obtain ⟨m,rfl,snap⟩ := ord.covers
  constructor
  · intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨i,snap i⟩
  intro i
  exact ⟨_,List.mem_map_of_mem (List.mem_finRange i),snap i⟩

theorem Ordered.atIndex (ord : Ordered L G) (i : Fin L.m) :
    Snapshot L i (G.getD i.val default) := by
  obtain ⟨m,rfl,snap⟩ := ord.covers
  simpa [List.getD_eq_getElem?_getD,i.isLt] using snap i

namespace Ready
variable (h : Ready W code p)
include h

theorem row (f : At W code i s) : Viewed L i (rowAt p s) := by
  have hg : Snapshot L i (rowAt p s).1 := by
    simp only [rowAt,f.rank]
    exact h.order.atIndex i
  exact ⟨hg,h.listing.lower f h.size h.cost (Early.base_band L i) (Valid.threshold_eq hg)⟩

theorem spec (f : At W code i s) : Represents W i (ledger p s) := by
  have hg := (h.row f).site
  have pr : ((rowAt p s).1.1.2:ℝ) = L.price i := hg.ctx.level
  have q := f.quotation h.size h.cost pr
  have b := h.listing.surplus_eq f h.size h.cost h.value pr h.tree
  exact record_spec (h.row f) h.order (twin_iff hg h.order.summaries h.owner)
    pr q.pairPrice_eq (q.balance_eq hg.trialRate_eq (Valid.exBoth hg) b)

theorem amount (f : At W code i s) : (amountAt p s:ℝ) = capDue W i :=
  (h.spec f).price_eq

theorem prices_spec : ∀ i : Fin L.m, ((prices p).getD i.val 0:ℝ) = capDue W i := by
  intro i
  obtain ⟨m,eq,hm⟩ := h.listing.listing
  simp [prices,eq,List.getD_eq_getElem?_getD,i.isLt,h.amount (hm i)]

theorem ids (test : Portfolio → Sample → Bool) (P : Fin L.m → Prop)
    (iff : ∀ j b, At W code j b → (test p b = true ↔ P j)) :
    i.val ∈ pickIds p test ↔ P i := by
  obtain ⟨m,eq,hm⟩ := h.listing.listing
  rw [pickIds,eq,List.mem_map]
  constructor
  · rintro ⟨b,hb,rank⟩
    obtain ⟨ha,ok⟩ := List.mem_filter.mp hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    have ji : j = i := Fin.ext ((hm j).rank.symm.trans rank)
    exact ji ▸ (iff j _ (hm j)).mp ok
  intro hi
  exact ⟨m i,List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_finRange i),
    (iff i _ (hm i)).mpr hi⟩,(hm i).rank⟩

theorem active_iff (f : At W code i s) : active p s = true ↔ 0 < capDue W i := by
  rw [active,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,h.amount f]

theorem positive_iff : i.val ∈ positiveIds p ↔ 0 < capDue W i :=
  h.ids active (fun i => 0 < capDue W i) fun _ _ f => h.active_iff f

theorem loose_iff : i.val ∈ looseIds p ↔ 0 < capDue W i ∧ ¬Focused L i := by
  refine h.ids loose (fun i => 0 < capDue W i ∧ ¬Focused L i) ?_
  intro j b f
  rw [loose,Bool.and_eq_true,h.active_iff f,Bool.not_eq_true',← Bool.not_eq_true,
    (h.row f).focused_iff]
end Ready
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Ready.prices_spec
#print axioms Reservations.Paper.Due.Ready.positive_iff
#print axioms Reservations.Paper.Due.Ready.loose_iff
