import Reservations.CloudWallKeys
import Reservations.SpokeNetwork
import Reservations.SpokeSeven
import Reservations.SwitchFunds

/-!
# Assembling one spoke experiment from site data

An `Experiment` (`SpokeSeven.lean`) at a cutoff `h` consists of a scheduled
network, the rows tying its contacts to the actual sites, a spoke plan whose
switches follow the network's schedule, and the omission counts. This file
builds the network and the rows from the site data with no further choices:

* `SiteContacts`: the selected sites of one price class, their two members, the
  charged final children of the large member and the charged weights;
* `SiteContacts.data`: the contact data at a cutoff, given the pieces of the
  final children (one contact per site and charged child; the far endpoint of a
  spoke is its site, the premium is the contact premium);
* `SiteContacts.rows`: the rows of `SpokeRows`, with `cover`, `exact` and
  `price` by construction;
* `SiteContacts.experiment`: an experiment from these and a spoke plan whose
  switch prices are the network's switch times.

The sites, the children and the weights do not depend on the cutoff, so all
experiments built from one `SiteContacts` have the same sites and the same
row weights (`experiment_sites`, `experiment_weight`), as `spoke_comparison`
requires. The bridge `PieceBudget.Setting.forbidden_eq_out` identifies the
forbidden mass of a switch reservation at a child `v` of a piece, with the rest
of the piece as allowed endpoints, with `b_v`; so a good contact satisfies the
`bad` field of `Scheduled`.
-/
noncomputable section
namespace Reservations.Spokes
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Bands Bands.Schedules

variable {n : ℕ} {c x w : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx}

/-- The selected sites of one price class `u`, their members, the charged final
children of the large member, and the charged weights. -/
structure SiteContacts (L : d.Schedules hx) (u : ℝ) where
  sites : Finset (Fin L.m)
  A : Fin L.m → Piece n
  B : Fin L.m → Piece n
  children : Fin L.m → Finset (Piece n)
  wt : Fin L.m → Piece n → ℝ
  ends : ∀ i ∈ sites, L.Ends i (A i) (B i)
  high : ∀ i ∈ sites, 0.61 ≤ (L.trial i).z
  sub : ∀ i ∈ sites, children i ⊆ (L.step i).rest
  adjacent : ∀ i ∈ sites, ∀ V ∈ children i, (L.contactEdges i (B i) V).Nonempty
  cap : ∀ i ∈ sites, ∀ V ∈ children i, wt i V ≤ (L.site i).link (B i) V
  nonneg : ∀ i ∈ sites, ∀ V ∈ children i, 0 ≤ wt i V
  same : ∀ i ∈ sites, L.adjustedUnit i = u

namespace SiteContacts
variable {u : ℝ} (P : SiteContacts L u)

/-- One contact per site and charged child. -/
def contacts : Finset (Fin L.m × Piece n) :=
  P.sites.biUnion fun i => (P.children i).image (Prod.mk i)

theorem mem_contacts {a : Fin L.m × Piece n} :
    a ∈ P.contacts ↔ a.1 ∈ P.sites ∧ a.2 ∈ P.children a.1 := by
  unfold contacts
  simp only [mem_biUnion,mem_image]
  constructor
  · rintro ⟨i,hi,V,hV,rfl⟩
    exact ⟨hi,hV⟩
  · rintro ⟨hi,hV⟩
    exact ⟨a.1,hi,a.2,hV,rfl⟩

/-- The contact data at cutoff `h`, given the pieces of the final children
(`part V` is the piece containing the child `V`) and a loss at each piece. -/
def data (h : ℝ) (hh : 0 ≤ h) (pieces : Finset (Piece n)) (part : Piece n → Piece n)
    (loss : Piece n → ℝ) (parent : ∀ a ∈ P.contacts, part a.2 ∈ pieces)
    (loss_nn : ∀ K ∈ pieces, 0 ≤ loss K) :
    ContactData (Fin L.m × Piece n) (Piece n) (Fin L.m) h where
  key := fun a => toLex (a.1.val,Incidence.pieceIndex a.2)
  contacts := P.contacts
  pieces := pieces
  part := fun a => part a.2
  site := fun a => a.1
  v := fun a => P.wt a.1 a.2
  premium := fun a => L.contactPremium a.1 (P.B a.1) a.2
  loss := loss
  width := hh
  parent := parent
  weights := fun _ ha => P.nonneg _ (P.mem_contacts.mp ha).1 _ (P.mem_contacts.mp ha).2
  nonnegative := fun _ _ => Bands.Schedules.surcharge_nn _ _
  loss_nn := loss_nn

variable {h : ℝ} {hh : 0 ≤ h} {pieces : Finset (Piece n)} {part : Piece n → Piece n}
  {loss : Piece n → ℝ} {parent : ∀ a ∈ P.contacts, part a.2 ∈ pieces}
  {loss_nn : ∀ K ∈ pieces, 0 ≤ loss K}

/-- The rows of the network: `cover`, `exact` and `price` hold by construction. -/
def rows : Rows L (P.data h hh pieces part loss parent loss_nn).network u where
  sites := P.sites
  A := P.A
  B := P.B
  children := P.children
  cover := fun a ha => (P.mem_contacts.mp ha).1
  exact := by
    intro i hi
    ext a
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨ha,rfl⟩
      exact ⟨a.2,(P.mem_contacts.mp ha).2,rfl⟩
    · rintro ⟨V,hV,rfl⟩
      exact ⟨P.mem_contacts.mpr ⟨hi,hV⟩,rfl⟩
  ends := P.ends
  high := P.high
  sub := P.sub
  adjacent := P.adjacent
  price := fun _ _ _ _ => rfl
  cap := P.cap
  same := P.same

theorem rows_sites : (P.rows (h := h) (hh := hh) (pieces := pieces) (part := part)
    (loss := loss) (parent := parent) (loss_nn := loss_nn)).sites = P.sites := rfl

theorem rows_weight (i : Fin L.m) : (P.rows (h := h) (hh := hh) (pieces := pieces) (part := part)
    (loss := loss) (parent := parent) (loss_nn := loss_nn)).weight i =
    ∑ V ∈ P.children i, P.wt i V := rfl

/-- The total loss of the network is the sum of the losses at the pieces. -/
theorem lost_eq : (P.data h hh pieces part loss parent loss_nn).network.lost =
    ∑ K ∈ pieces, loss K := rfl

end SiteContacts

/-- One experiment at cutoff `h` and price class `scale s`: the scheduled network
of the site contacts, their rows, and a spoke plan whose switch prices are the
network's switch times, with every switch at unit `scale s` and level `h`. -/
def SiteContacts.experiment {s h : ℝ} (P : SiteContacts L (scale s)) (hh : 0 ≤ h)
    (pieces : Finset (Piece n)) (part : Piece n → Piece n) (loss : Piece n → ℝ)
    (parent : ∀ a ∈ P.contacts, part a.2 ∈ pieces) (loss_nn : ∀ K ∈ pieces, 0 ≤ loss K)
    {m : ℕ}
    (S : Grid.SpokePlan x w m (P.data h hh pieces part loss parent loss_nn).base.called.card)
    (time : S.s = (P.data h hh pieces part loss parent loss_nn).network.time)
    (price : ∀ j, S.unit j = scale s) (level : ∀ j, S.h j = h)
    (removed represented : ℕ)
    (count : removed + represented = (P.data h hh pieces part loss parent loss_nn).forest.card)
    (smaller : represented ≤ P.sites.card)
    (bounded : (P.data h hh pieces part loss parent loss_nn).network.Bounded) :
    Experiment L w s h where
  k := (P.data h hh pieces part loss parent loss_nn).base.called.card
  m := m
  N := (P.data h hh pieces part loss parent loss_nn).network
  R := P.rows
  S := S
  removed := removed
  represented := represented
  count := count
  smaller := smaller
  time := time
  timely := (P.data h hh pieces part loss parent loss_nn).timely
  bounded := bounded
  price := price
  level := level

section Same
variable {s h : ℝ} (P : SiteContacts L (scale s)) {hh : 0 ≤ h}
  {pieces : Finset (Piece n)} {part : Piece n → Piece n} {loss : Piece n → ℝ}
  {parent : ∀ a ∈ P.contacts, part a.2 ∈ pieces} {loss_nn : ∀ K ∈ pieces, 0 ≤ loss K} {m : ℕ}
  {S : Grid.SpokePlan x w m (P.data h hh pieces part loss parent loss_nn).base.called.card}
  {time : S.s = (P.data h hh pieces part loss parent loss_nn).network.time}
  {price : ∀ j, S.unit j = scale s} {level : ∀ j, S.h j = h} {removed represented : ℕ}
  {count : removed + represented = (P.data h hh pieces part loss parent loss_nn).forest.card}
  {smaller : represented ≤ P.sites.card}
  {bounded : (P.data h hh pieces part loss parent loss_nn).network.Bounded}

/-- All experiments of one site-contact family have the same sites. -/
theorem experiment_sites : (P.experiment hh pieces part loss parent loss_nn S time price level
    removed represented count smaller bounded).R.sites = P.sites := rfl

/-- All experiments of one site-contact family have the same row weights. -/
theorem experiment_weight (i : Fin L.m) : (P.experiment hh pieces part loss parent loss_nn S time
    price level removed represented count smaller bounded).R.weight i =
    ∑ V ∈ P.children i, P.wt i V := rfl

/-- The loss of an experiment is the sum of the piece losses. -/
theorem experiment_lost : (P.experiment hh pieces part loss parent loss_nn S time price level
    removed represented count smaller bounded).N.lost = ∑ K ∈ pieces, loss K := rfl

/-- The `loss` input of `spoke_comparison`: with the piece losses `L_K` of piece
settings whose charged children are disjoint and lie in `Y`, the loss of the
experiment is at most `1.10 ∑_K D_K + 0.55 ∑_{v ∈ Y} (e(v) - 0.045)₊`. -/
theorem experiment_loss_bound (St : Piece n → PieceBudget.Setting n x)
    (Yk : Piece n → Finset (Piece n)) (Y : Finset (Piece n))
    (hloss : loss = fun K => (St K).loss (Yk K))
    (sub : ∀ K ∈ pieces, Yk K ⊆ Y)
    (dis : ∀ K ∈ pieces, ∀ K' ∈ pieces, K ≠ K' → Disjoint (Yk K) (Yk K')) :
    (P.experiment hh pieces part loss parent loss_nn S time price level
      removed represented count smaller bounded).N.lost ≤
      1.10 * ∑ K ∈ pieces, (St K).D +
        0.55 * ∑ v ∈ Y, max (PieceBudget.excess x v - 0.045) 0 := by
  rw [experiment_lost]
  subst hloss
  exact PieceBudget.lost_bound pieces St Yk Y sub dis

end Same

/-! ### The forbidden mass of a switch reservation -/

namespace PieceBudget.Setting
variable {x : Sym2 (Fin n) → ℝ} (S : PieceBudget.Setting n x)

/-- At a child `v` of a piece, with the rest of the piece as allowed endpoints, the
mass leaving `v` outside the allowed labels is `b_v`. -/
theorem forbidden_eq_out {v : Finset (Fin n)} (hv : v ∈ S.K) :
    ∑ e ∈ cutEdges v \ betweenEdges v (PieceBudget.cities (S.K.erase v)), x e = S.out v := by
  set B := PieceBudget.cities (S.K.erase v) with hB
  set R := (PieceBudget.cities S.K)ᶜ with hR
  have hc : vᶜ = R ∪ B := by
    have h := S.compl_cities (P := {v}) (singleton_subset_iff.mpr hv)
    rwa [show PieceBudget.cities {v} = v by simp [PieceBudget.cities],
      sdiff_singleton_eq_erase] at h
  have vK : v ⊆ PieceBudget.cities S.K := subset_biUnion_of_mem id hv
  have dvR : Disjoint v R := disjoint_left.mpr fun a ha haR => mem_compl.mp haR (vK ha)
  have dvB : Disjoint v B := by
    refine disjoint_left.mpr fun a ha haB => ?_
    obtain ⟨w,hw,haw⟩ := PieceBudget.mem_cities.mp haB
    exact disjoint_left.mp (S.disjoint v hv w (mem_erase.mp hw).2 (fun e => (mem_erase.mp hw).1 e.symm))
      ha haw
  have eq : cutEdges v \ betweenEdges v B = betweenEdges v R := by
    rw [cutEdges_eq_betweenEdges,hc]
    ext e
    simp only [mem_sdiff,betweenEdges,mem_filter,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨⟨a,ha,b,hb,rfl⟩,hn⟩
      rcases hb with hb|hb
      · exact ⟨a,ha,b,hb,rfl⟩
      · exact (hn ⟨a,ha,b,hb,rfl⟩).elim
    · rintro ⟨a,ha,r,hr,rfl⟩
      refine ⟨⟨a,ha,r,.inl hr,rfl⟩,?_⟩
      rintro ⟨a',ha',b,hb,e⟩
      have dRB : Disjoint R B := disjoint_left.mpr fun c hcR hcB =>
        mem_compl.mp hcR (PieceBudget.cities_mono (erase_subset v S.K) hcB)
      rcases Sym2.eq_iff.mp e with ⟨_,e2⟩|⟨e1,_⟩
      · exact disjoint_left.mp dRB hr (by rw [e2]; exact hb)
      · exact disjoint_left.mp dvB ha (by rw [e1]; exact hb)
  rw [eq,sum_betweenEdges x dvR]
  rfl

end PieceBudget.Setting

end Reservations.Spokes
