import Reservations.CloudWallKeys
import Reservations.SiteTodayComplete
/-!
# Ordering exchanges from outer levels to inner levels (§11)

Sort higher bands before lower bands and use the first triggering
price inside each level. No possible choice on a later row can cross
a previously tested child. The premium filter for another level
ignores every such change.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 3200000
set_option maxRecDepth 9200
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "ℛ" => row J A hh hc hT

def key (r : (ℱ).Index) : ℤ ×ₗ ℝ := toLex (-r.1.val, (ℬ).atTime r)

def stableKey (r : (ℱ).Index) : (ℤ ×ₗ ℝ) ×ₗ ℕ :=
  toLex (key J A hh hc hT r, Incidence.pieceIndex r.2.val)

theorem stableKey_inj : Function.Injective (stableKey J A hh hc hT) := by
  intro r s eq
  have lev : -r.1.val = -s.1.val :=
    congrArg (fun z : (ℤ ×ₗ ℝ) ×ₗ ℕ => (ofLex (ofLex z).1).1) eq
  have idx : Incidence.pieceIndex r.2.val = Incidence.pieceIndex s.2.val :=
    congrArg (fun z : (ℤ ×ₗ ℝ) ×ₗ ℕ => (ofLex z).2) eq
  have hr := Board.at_location (called J A hh hc hT r)
  have hs := Board.at_location (called J A hh hc hT s)
  have touch := Incidence.pieceIndex_eq hr.nonempty hs.nonempty idx
  obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp touch
  rcases r with ⟨j,K⟩
  rcases s with ⟨k,U⟩
  have same : j = k := Subtype.ext (neg_injective lev)
  subst k
  have eq' : K = U := Subtype.ext
    ((hr.span hT (window d j hh) hu).symm.trans (hs.span hT (window d j hh) hv))
  subst U
  rfl

def sequence : Fin (Fintype.card (ℱ).Index) ≃ (ℱ).Index :=
  let e := (Fintype.equivFin (ℱ).Index).symm
  (Tuple.sort (fun i => stableKey J A hh hc hT (e i))).trans e

local notation "σ" => sequence J A hh hc hT

theorem stable_sorted : Monotone (fun r => stableKey J A hh hc hT (σ r)) :=
  Tuple.monotone_sort (fun r => stableKey J A hh hc hT ((Fintype.equivFin (ℱ).Index).symm r))

theorem ordered {i k : Fin (Fintype.card (ℱ).Index)} (lt : i < k) :
    (σ k).1.val < (σ i).1.val ∨
    ((σ k).1.val = (σ i).1.val ∧ (ℬ).atTime (σ i) ≤ (ℬ).atTime (σ k)) := by
  have m := stable_sorted J A hh hc hT lt.le
  rw [Prod.Lex.le_iff] at m
  have hm : key J A hh hc hT (σ i) ≤ key J A hh hc hT (σ k) :=
    m.elim le_of_lt (fun a => a.1.le)
  simp only [key,Prod.Lex.le_iff,ofLex_toLex,neg_lt_neg_iff,neg_inj] at hm
  exact hm.imp_right (fun h => ⟨h.1.symm,h.2⟩)

theorem interval (r : (ℱ).Index) {a : Label n} (ha : a ∈ (ℛ r).spokes) :
    d.band a = d.s r.1 := by
  obtain ⟨e,he,rfl⟩ := Board.decode (A:=A r.1) (hh:=hh) (K:=r.2.val) ha
  exact d.band_eq.mpr ((A r.1).point_spec (Board.among he)).2.2.2

theorem no_shared_piece (r s : (ℱ).Index) (ne : r ≠ s) (same : r.1.val = s.1.val)
    {a : Label n} (ha : a ∈ (ℛ r).spokes) :
    ∀ v ∈ a, v ∉ s.2.val := by
  have diff : r.2.val ≠ s.2.val := by
    intro eq
    obtain ⟨ri,rK⟩ := r
    obtain ⟨si,sK⟩ := s
    have id : ri = si := Subtype.ext same
    subst si
    exact ne (by rw [show rK = sK from Subtype.ext eq])
  have z := Board.at_location (called J A hh hc hT s)
  have z' : Located L r.1 (ceiling d r.1 h) s.2.val := by rw [same];exact z
  exact Board.avoid_piece (called J A hh hc hT r) z' diff ha

theorem same_away (r s : (ℱ).Index) (ne : r ≠ s) (same : r.1.val = s.1.val)
    {a : Label n} (ha : a ∈ (ℛ r).spokes) {U : Piece n} (sub : U ⊆ s.2.val) :
    a ∉ cutEdges U := by
  intro hcut
  obtain ⟨p,hp,q,_,eq⟩ := mem_cutEdges_iff''.mp hcut
  exact no_shared_piece J A hh hc hT r s ne same ha p
    (by rw [eq]; exact Sym2.mem_mk_left _ _) (sub hp)

theorem earlier {i k : Fin (Fintype.card (ℱ).Index)} (lt : i < k)
    {a : Label n} (ha : a ∈ (ℛ (σ k)).spokes) :
    a ∉ cutEdges ((ℱ).child (σ i).1 (σ i).2) := by
  have p := good J A hh hc hT (σ i)
  rcases ordered J A hh hc hT lt with low|⟨same,_⟩
  · exact p.cell.no_cut ((interval J A hh hc hT (σ k) ha).trans_lt (d.strict_price low))
  exact same_away J A hh hc hT _ _ ((σ).injective.ne lt.ne') same ha p.subset

/-- Prices outside the current band lie above the whole exchange window. -/
def filterPrice (A : ∀ j, Board L j) (j : ℤ) (a : Label n) :=
  if d.band a = d.s j ∧ a ∈ (A j).P.contacts.image (A j).label then
    Bands.surcharge (d.s j) (c a) else 1

theorem low (r : (ℱ).Index) {a : Label n} (ha : a ∈ (ℛ r).spokes) :
    filterPrice A r.1 a ≤ (ℬ).atTime r := by
  have interval' := interval J A hh hc hT r ha
  rw [on_time]
  obtain ⟨e,he,rfl⟩ := Board.decode (A:=A r.1) (hh:=hh) (K:=r.2.val) ha
  have z := Board.among he
  rw [filterPrice,ite_eq_left (And.intro interval' (mem_image_of_mem _ z))]
  have q := (A r.1).level _ ((A r.1).P.mem_contacts.mp z).1
  have hp := (mem_filter.mp he).2
  change Bands.surcharge (L.price e.1) _ ≤ _ at hp
  rw [Bands.Schedules.price,q] at hp
  rwa [((A r.1).point_spec z).2.2.1]

theorem isolated (r s : (ℱ).Index) (ne : r.1.val ≠ s.1.val)
    {a : Label n} (ha : a ∈ (ℛ r).spokes) :
    (ℬ).atTime s < filterPrice A s.1 a := by
  have diff : d.band a ≠ d.s s.1 := by
    rw [interval J A hh hc hT r ha]
    exact fun e => ne (d.strict_price.injective e)
  rw [filterPrice,ite_eq_right (fun h => diff h.1),on_time]
  exact (Board.trigger (called J A hh hc hT s)).2.1.trans_le (hh.2.trans (by norm_num))

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.earlier
#print axioms Reservations.Assembly.Discount.Cutoff.isolated

#print axioms Reservations.Assembly.Discount.Cutoff.stableKey_inj
