import CloudWallEditTime
import Reservations.SiteTodayOrder
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Sort the calls exactly by decreasing level, increasing instant and least city.
The rank of a call is the number of strictly earlier calls. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
set_option maxHeartbeats 1450000
set_option maxRecDepth 11500
set_option quotPrecheck false

def sooner (n : ℕ) (a b : Entry) :=
  decide (a.1.1.1 < b.1.1.1) || (decide (b.1.1.1 = a.1.1.1) &&
    (decide (b.1.2.1 < a.1.2.1) || (decide (b.1.2.1 = a.1.2.1) &&
      decide (cityMin n b.2.1.2 < cityMin n a.2.1.2))))

def slot (n : ℕ) (C : List Entry) (a : Entry) := (C.filter (sooner n a)).length

def nth (n : ℕ) (C : List Entry) (i : ℕ) :=
  (C.filter fun a => decide (slot n C a = i)).getD 0 default

def agenda (b : Trial) (E : List Entry) :=
  let C := calls b E
  (List.range C.length).map (nth b.1.1.1.1 C)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {J : Finset ℤ}
  {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204} {A : ∀ j, Board L j}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T} {E C : List Entry} {b : Trial}

local notation "ℱ" => family J A hh hc hT
local notation "σ" => sequence J A hh hc hT
local notation "keyOf" => stableKey J A hh hc hT
local notation "tag" => Assigned J A hh hc hT
local notation "ℓ" => Fintype.card (family J A hh hc hT).Index
variable {a u : Entry} {r s : (family J A hh hc hT).Index}

theorem Assigned.leads (v : (tag) a r) : Leads (A r.1.val) hh r.2.val a := v

theorem Assigned.city (v : (tag) a r) :
    cityMin (n+1) a.2.1.2 = Incidence.pieceIndex r.2.val := by
  have eq : members (n+1) a.2.1.2 = r.2.val := v.leads.desc.2
  have ne := (Board.at_location (called J A hh hc hT r)).nonempty
  rw [cityMin_eq _ _ (eq.symm ▸ ne),eq]

theorem Assigned.cost (v : (tag) a r) : (a.1.1.1:ℝ) = d.s r.1.val := v.leads.desc.1

theorem sooner_iff (v : (tag) a r) (w : (tag) u s) :
    sooner (n+1) a u = true ↔ keyOf s < keyOf r := by
  have m : (u.1.2.1:ℝ) = (networks J A hh hc hT).atTime s :=
    w.leads.time.trans (on_time J A hh hc hT s).symm
  have t : (a.1.2.1:ℝ) = (networks J A hh hc hT).atTime r :=
    v.leads.time.trans (on_time J A hh hc hT r).symm
  simp only [sooner,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,v.city,w.city,
    stableKey,Assembly.Discount.Cutoff.key,Prod.Lex.lt_iff,ofLex_toLex,neg_lt_neg_iff,neg_inj,
    ←m,←t,Rat.cast_lt]
  have lev : a.1.1.1 < u.1.1.1 ↔ r.1.val < s.1.val := by
    rw [←Rat.cast_lt (K:=ℝ),v.cost,w.cost,d.strict_price.lt_iff_lt]
  have eq : u.1.1.1 = a.1.1.1 ↔ s.1.val = r.1.val := by
    rw [←Rat.cast_inj (α:=ℝ),v.cost,w.cost,d.strict_price.injective.eq_iff]
  rw [lev,eq]
  have hEq (x y : ℤ × ℝ) : toLex x = toLex y ↔ x = y :=
    ⟨fun h => congrArg (fun z : ℤ ×ₗ ℝ => ofLex z) h,congrArg toLex⟩
  simp only [hEq,Prod.mk.injEq,neg_inj,Rat.cast_inj]
  tauto

theorem strictOrder : StrictMono (fun i => keyOf (σ i)) :=
  (stable_sorted J A hh hc hT).strictMono_of_injective
    ((stableKey_inj J A hh hc hT).comp (σ).injective)

theorem Matches.slot_eq (m : Matches C univ (tag)) {i : Fin (ℓ)} (v : (tag) a (σ i)) :
    slot (n+1) C a = i.val := by
  have ok := m.select (sooner (n+1) a) (fun s => keyOf s < keyOf (σ i))
    (fun _ _ _ _ w => sooner_iff v w)
  rw [slot,ok.length_eq,←Fin.card_Iio i,←card_map (f:=(σ).toEmbedding)]
  apply congrArg Finset.card
  ext s
  obtain ⟨k,rfl⟩ := (σ).surjective s
  rw [mem_map]
  simp only [mem_filter,mem_univ,true_and,mem_Iio,Equiv.toEmbedding_apply,
    Equiv.apply_eq_iff_eq,exists_eq_right]
  exact (strictOrder (J:=J) (A:=A) (hh:=hh) (hc:=hc) (hT:=hT)).lt_iff_lt

theorem Matches.nth_spec (m : Matches C univ (tag)) (i : Fin (ℓ)) :
    (tag) (nth (n+1) C i.val) (σ i) := by
  obtain ⟨a,ha,v⟩ := m.complete (σ i) (mem_univ _)
  have seen : a ∈ C.filter (fun a => decide (slot (n+1) C a = i.val)) :=
    List.mem_filter.mpr ⟨ha,decide_eq_true (m.slot_eq v)⟩
  obtain ⟨hit,eq⟩ := List.mem_filter.mp (Receipt.head_mem default _ seen)
  obtain ⟨r,_,w⟩ := m.sound _ hit
  obtain ⟨k,rfl⟩ := (σ).surjective r
  rw [decide_eq_true_eq,m.slot_eq w] at eq
  exact (Fin.ext eq) ▸ w

theorem Stock.agenda_spec (stock : Stock J A hh E)
    (ok : OldRows.Good W b.1) (sim : Simulates d J h b.2)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) :
    ∃ g : Fin (Fintype.card (family J A hh hc hT).Index) → Entry,
      agenda b E = (List.finRange _).map g ∧
      ∀ i, Assigned J A hh hc hT (g i) (sequence J A hh hc hT i) := by
  have m := stock.calls_match ok sim hc hT
  refine ⟨fun i => nth (n+1) (calls b E) i.val,?_,m.nth_spec⟩
  simp only [agenda,ok.count,m.length_eq,card_univ]
  apply List.ext_getElem
  · simp
  intro j hj hk
  simp
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.agenda_spec
