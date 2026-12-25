import Reservations.SiteTodayGeometry
import Reservations.SpokeExperiment
/-!
# Charging and scheduling actual contacts over the full price interval (§11)

The positions and weights are fixed before the cutoff. The underlying
piece is computed from the low prefix, including for a high-premium
contact. Only strictly cheap contacts are eligible for a switch.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {K U V : Piece n} {t h : ℝ}

abbrev Edge (L : d.Schedules hx) := Fin L.m × Piece n

theorem window (d : Bands c x) (j : ℤ) (hh : h ∈ Set.Ioc 0 0.07204) :
    Band d j (ceiling d j h) :=
  ⟨(Windows.floor_ge d j).trans_lt (lt_mul_of_one_lt_right
      (Windows.floor_pos d j) (by linarith only [hh.1])),
    (Windows.inside_band d j hh.2).le⟩

def fibre (L : d.Schedules hx) (t : ℝ) (Z : Finset (Edge L)) (K : Piece n) :=
  Z.filter fun z => part L t z.2 = K

def Located.chart (z : Located L j t K) (w : Band d j t) :=
  setting hx d j t K (z.below w) (z.proper w)

theorem Located.ne (z : Located L j t K) (w : Band d j t) :
    (z.chart w).K.Nonempty := z.nonempty.image _

/-- Conditions verified directly on the physical sites by the incidence bounds. -/
structure Board (L : d.Schedules hx) (j : ℤ) where
  P : SiteContacts L (Windows.floorPrice d j)
  level : ∀ i ∈ P.sites, (L.site i).level = j
  stays : ∀ e ∈ P.contacts, e.2 ∈ (L.localPlan (L.site e.1)).final
  excess : ∀ e ∈ P.contacts, cutSum x e.2 - 2 < 0.283
  supply : ∀ {t} (w : Band d j t) K (z : Located L j t K),
    ∀ V ∈ (fibre L t P.contacts K).image Prod.snd,
      0.30 ≤ (z.chart w).demand V ∧
      (∑ e ∈ (fibre L t P.contacts K).filter (fun e => e.2 = V), P.wt e.1 e.2) ≤
        min ((z.chart w).demand V) 0.367

namespace Board
variable (A : Board L j) (w : Band d j t) {e : Edge L}

def pieces (t : ℝ) := A.P.contacts.image (fun e => part L t e.2)
def edges (t : ℝ) := fibre L t A.P.contacts
def children (t : ℝ) (K : Piece n) := (A.edges t K).image Prod.snd
def amount (e : Edge L) := A.P.wt e.1 e.2
def premium (e : Edge L) := L.contactPremium e.1 (A.P.B e.1) e.2

theorem exists_edge (hK : K ∈ A.pieces t) : (A.edges t K).Nonempty := by
  obtain ⟨e,he,heq⟩ := mem_image.mp hK
  exact ⟨e,mem_filter.mpr ⟨he,heq⟩⟩

theorem locate (hK : K ∈ A.pieces t) : Located L j t K := by
  obtain ⟨e,he,heq⟩ := mem_image.mp hK
  exact ⟨e.1,e.2,A.level _ (A.P.mem_contacts.mp he).1,A.stays _ he,heq⟩

theorem child_sub (w : Band d j t) (K : Piece n) :
    A.children t K ⊆ shores d j K := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  obtain ⟨he,eq⟩ := mem_filter.mp he
  exact part_member w (A.level _ (A.P.mem_contacts.mp he).1) (A.stays _ he) eq

theorem weight_nn (he : e ∈ A.P.contacts) : 0 ≤ A.amount e :=
  A.P.nonneg _ (A.P.mem_contacts.mp he).1 _ (A.P.mem_contacts.mp he).2

theorem unique_child {K' : Piece n} (ne : K ≠ K') :
    Disjoint (A.children t K) (A.children t K') := by
  refine disjoint_left.mpr fun V hv hu => ne ?_
  obtain ⟨a,ha,ea⟩ := mem_image.mp hv
  obtain ⟨b,hb,eb⟩ := mem_image.mp hu
  exact (mem_filter.mp ha).2.symm.trans
    ((congrArg (part L t) (ea.trans eb.symm)).trans (mem_filter.mp hb).2)

def loss (w : Band d j t) (K : Piece n) :=
  if z : Located L j t K then (z.chart w).loss (A.children t K) else 0

def deficit (L : d.Schedules hx) (w : Band d j t) (K : Piece n) :=
  if z : Located L j t K then (z.chart w).D else 0

def reserve := ∑ V ∈ A.P.contacts.image Prod.snd, max (PieceBudget.excess x V - 0.045) 0

def burden (w : Band d j t) := ∑ K ∈ A.pieces t, deficit L w K

theorem reserve_nn : 0 ≤ A.reserve := sum_nonneg fun _ _ => le_max_right _ _

theorem burden_nn (w : Band d j t) : 0 ≤ A.burden w := by
  refine sum_nonneg fun K hK => ?_
  rw [deficit,dite_eq_left (A.locate hK)]
  exact Setting.D_nn hx ((A.locate hK).ne w)

theorem loss_eq (w : Band d j t) (z : Located L j t K) :
    A.loss w K = (z.chart w).loss (A.children t K) := dite_eq_left z

theorem loss_nn (w : Band d j t) (K : Piece n) (hK : K ∈ A.pieces t) :
    0 ≤ A.loss w K := by
  rw [A.loss_eq w (A.locate hK)]
  exact Setting.loss_nn hx ((A.locate hK).ne w) _

theorem total_loss (w : Band d j t) :
    (∑ K ∈ A.pieces t, A.loss w K) ≤ 1.10*A.burden w + 0.55*A.reserve := by
  let f := fun V => max (PieceBudget.excess x V - 0.045) 0
  have neq : ∀ K ∈ A.pieces t, A.loss w K =
      1.10*deficit L w K + 0.55*∑ V ∈ A.children t K, f V := by
    intro K hK
    rw [A.loss_eq w (A.locate hK),deficit,dite_eq_left (A.locate hK)]
    rfl
  have sub : (A.pieces t).biUnion (A.children t) ⊆ A.P.contacts.image Prod.snd := by
    intro V hv
    obtain ⟨K,_,h⟩ := mem_biUnion.mp hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_filter.mp he).1
  rw [sum_congr rfl neq,sum_add_distrib,←mul_sum,←mul_sum,
      ←sum_biUnion (fun _ _ _ _ h => A.unique_child h)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _)) (by norm_num))

theorem paid (w : Band d j t) (K : Piece n) (hK : K ∈ A.pieces t) :
    (∑ e ∈ A.edges t K, A.amount e) ≤ 2 + A.loss w K := by
  have z := A.locate hK
  rw [A.loss_eq w z,← sum_fiberwise_of_maps_to (s := A.edges t K)
    (t := A.children t K) (g := Prod.snd) (fun e he => mem_image_of_mem _ he)]
  exact (z.chart w).total_bound hx (z.ne w) (A.child_sub w K) _
    (fun V hv => (A.supply w K z V hv).2.trans (min_le_left _ _))

theorem no_good (w : Band d j t) (z : Located L j t K)
    {B : Finset (Edge L)} (sub : B ⊆ A.edges t K)
    (bad : ∀ e ∈ B, ¬ (z.chart w).Good e.2) :
    ∑ e ∈ B, A.amount e ≤ 0.734 + A.loss w K := by
  let Y := B.image Prod.snd
  have hs : Y ⊆ A.children t K := image_mono _ sub
  let S := z.chart w
  let f := fun V => ∑ e ∈ B.filter (fun e => e.2 = V), A.amount e
  have low (V) (hv : V ∈ Y) := A.supply w K z V (hs hv)
  have hf (V) (hv : V ∈ Y) : f V ≤ min (S.demand V) 0.367 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
      (fun e he _ => A.weight_nn (mem_filter.mp (mem_filter.mp he).1).1)).trans (low V hv).2
  have h := S.piece_budget hx (z.ne w) z.connected (hs.trans (A.child_sub w K)) f
    (fun V hv => (hf V hv).trans (min_le_left _ _))
    (fun V hv => (hf V hv).trans (min_le_right _ _))
    (fun V hv => (low V hv).1)
    (by intro V hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; exact bad e he)
  rw [← sum_fiberwise_of_maps_to (s := B) (t := Y) (g := Prod.snd)
    (fun i hi => mem_image_of_mem _ hi), A.loss_eq w z]
  have more := sum_le_sum_of_subset_of_nonneg
    (f := fun V => max (PieceBudget.excess x V - 0.045) 0) hs
    (fun _ _ _ => le_max_right _ _)
  unfold Setting.loss
  refine h.trans ?_
  dsimp only [S] at *
  linarith only [more]

variable (hh : h ∈ Set.Ioc 0 0.07204)

def data (hh : h ∈ Set.Ioc 0 0.07204) :=
  A.P.data h hh.1.le (A.pieces (ceiling d j h)) (part L (ceiling d j h))
    (A.loss (window d j hh)) (fun _ he => mem_image_of_mem _ he) (A.loss_nn _)

def rows (hh : h ∈ Set.Ioc 0 0.07204) :
    Rows L (A.data hh).network (Windows.floorPrice d j) :=
  A.P.rows

theorem bounded (hh : h ∈ Set.Ioc 0 0.07204) : (A.data hh).network.Bounded :=
  by
    intro K hK
    refine le_trans ?_ (A.paid (window d j hh) K hK)
    apply le_of_eq
    refine sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [edges,fibre,mem_filter]
    rfl

theorem lost (hh : h ∈ Set.Ioc 0 0.07204) :
    (A.data hh).network.lost ≤ 1.10*A.burden (window d j hh) + 0.55*A.reserve :=
  A.total_loss _

end Board
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Board.bounded
#print axioms Reservations.Assembly.Discount.Cutoff.Board.lost
