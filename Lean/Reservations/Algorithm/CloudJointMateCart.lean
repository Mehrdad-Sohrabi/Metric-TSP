import CloudJointSheetsTable
import CloudJointDistrictSpec
import Reservations.SpokeAdvanceClassCount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recomputing the quotient at each spoke level

Only the forest records at the current band's price are appended to
the ordinary pre-exchange graph. We mirror each label to allow lookup
by either ordered pair while preserving the original forest list. -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

abbrev Contact := ℚ × ℕ × Flex.Index
abbrev Forest := List Contact

def sameLevel (s : OldRows.Sample) (v : Contact) :=
  decide (Column.mu * v.1 = s.1.2.1)

def current (Y : Forest) (s : OldRows.Sample) : Rows :=
  (Y.filter (sameLevel s)).flatMap fun v => [v.2.2,v.2.2.swap]

def prior (a : OldRows.Program) (Y : Forest) (s : OldRows.Sample) :=
  OldRows.prior a.1.1 (OldRows.sequence a.2) s ++ current Y s

def district (a : OldRows.Program) (Y : Forest) (s : OldRows.Sample) : Market.District :=
  ((a.1.1,s.1.2.1,s.2.1.1),s.2.1.2.1,prior a Y s)

def buy (a : OldRows.Program) (Y : Forest) (s : OldRows.Sample) : Market.Sale :=
  Market.purchaseIn (district a Y s)

def all (a : OldRows.Program) (Y : Forest) :=
  (OldRows.sequence a.2).map fun s => (s,buy a Y s)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {Y : Forest}

structure Listed (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (Y : Forest) : Prop where
  sound : ∀ a ∈ Y, ∃ j ∈ J, (a.1:ℝ) = d.s j ∧ ∃ e ∈ ((A j).data hh).forest,
    e.1.val = a.2.1 ∧ Names ((A j).label e) a.2.2
  complete : ∀ j ∈ J, ∀ e ∈ ((A j).data hh).forest, ∃ a ∈ Y,
    (a.1:ℝ) = d.s j ∧ e.1.val = a.2.1 ∧ Names ((A j).label e) a.2.2

def cart (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (W : Realized L T) :
    Quotient.Cart J A hh W where
  take := fun i => Quotient.Listing.chosenSlot W (Quotient.classes J A hh i)
  more := fun i => Quotient.Listing.chosenExtras W (Quotient.classes J A hh i)
  paid := fun i => Quotient.Listing.purchased W (Quotient.classes J A hh i)

theorem level_iff (hs : OldRows.At W (OldRows.code L) i s)
    {v : Contact} {j : ℤ} (price : (v.1:ℝ) = d.s j) :
    sameLevel s v = true ↔ j = (L.site i).level := by
  rw [sameLevel,decide_eq_true_eq,← Rat.cast_inj (α:=ℝ),Rat.cast_mul,price,hs.price,topPrice]
  have up (k : ℤ) : (Column.mu:ℝ) * d.s k = d.s (k+1) := by rw [d.upper]
  rw [up,d.strict_price.injective.eq_iff,add_left_inj]

theorem named_iff {e : Label (n+1)} {p : Index} (nm : Names e p) (u v : Fin (n+1)) :
    (u.val,v.val) ∈ [p,p.swap] ↔ s(u,v) = e := by
  obtain ⟨x,y,rfl,rfl⟩ := nm
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Prod.swap_prod_mk,
    ← Fin.ext_iff,Sym2.eq_iff]

theorem prior_spec (ok : OldRows.Good W a) (list : Listed J A hh Y)
    (hs : OldRows.At W (OldRows.code L) i s) :
    Records (Quotient.prior J A hh i) (prior a Y s) := by
  intro u v
  rw [prior,List.mem_append,ok.table.listing.prior hs ok.count ok.cost,Quotient.prior,mem_union]
  refine or_congr_right ?_
  rw [current,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,hit⟩
    obtain ⟨hp,act⟩ := List.mem_filter.mp hp
    obtain ⟨j,hj,price,e,he,_,nm⟩ := list.sound _ hp
    have eq := (level_iff hs price).mp act
    subst j
    rw [ite_eq_left hj]
    exact mem_image.mpr ⟨e,he,((named_iff nm u v).mp hit).symm⟩
  split
  next hj =>
    intro edge
    obtain ⟨e,he,eq⟩ := mem_image.mp edge
    obtain ⟨p,hp,price,_,nm⟩ := list.complete _ hj e he
    exact ⟨p,List.mem_filter.mpr ⟨hp,(level_iff hs price).mpr rfl⟩,(named_iff nm u v).mpr eq.symm⟩
  simp

theorem prior_valid :
    Quotient.prior J A hh i ⊆ TSPGap.edgeFinset (n+1) := by
  refine union_subset (filter_subset _ _) ?_
  split
  · intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    have mem := (mem_filter.mp (((A _).data hh).kruskal.sub hu)).1
    exact cutEdges_subset_edgeFinset'' _ ((A _).cuts mem)
  exact empty_subset _

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.prior_spec
#print axioms Reservations.Paper.Cable.Mate.prior_valid
