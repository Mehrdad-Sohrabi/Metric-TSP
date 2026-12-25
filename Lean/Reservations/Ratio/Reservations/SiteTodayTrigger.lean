import Reservations.SiteTodayLabels
/-!
# Scheduled contacts through the triggering price (§11)

The triggering inequality refers to the contact mass and the degree
of the original Kruskal forest through the same price, including ties.
Here we pass to finite sets of actual physical labels.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Board
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} (A : Board L j)
  {K U V : Piece n} {h : ℝ} {e f : Edge L}

def due (hh : h ∈ Set.Ioc 0 0.07204) := (A.data hh).base.called
def instant (hh : h ∈ Set.Ioc 0 0.07204) (K : Piece n) := (A.data hh).base.first K
def available (hh : h ∈ Set.Ioc 0 0.07204) (K : Piece n) :=
  (A.edges (ceiling d j h) K).filter (fun e => A.premium e ≤ A.instant hh K)
def kept (hh : h ∈ Set.Ioc 0 0.07204) (K : Piece n) :=
  ((A.data hh).forest.filter fun e => part L (ceiling d j h) e.2 = K).filter
    (fun e => A.premium e ≤ A.instant hh K)

variable {A} {hh : h ∈ Set.Ioc 0 0.07204} (call : K ∈ A.due hh)
include call in
theorem at_piece : K ∈ A.pieces (ceiling d j h) := (mem_filter.mp call).1

include call in
theorem at_location : Located L j (ceiling d j h) K := A.locate (at_piece call)

theorem kept_sub : A.kept hh K ⊆ A.available hh K := by
  intro e he
  obtain ⟨hg,hu⟩ := mem_filter.mp he
  obtain ⟨hf,eq⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ((A.data hh).kruskal.sub hf)).1,eq⟩,hu⟩

theorem among (he : e ∈ A.available hh K) : e ∈ A.P.contacts :=
  (mem_filter.mp (mem_filter.mp he).1).1

theorem piece_of (he : e ∈ A.available hh K) : part L (ceiling d j h) e.2 = K :=
  (mem_filter.mp (mem_filter.mp he).1).2

theorem child_of (he : e ∈ A.available hh K) : e.2 ∈ shores d j K :=
  A.child_sub (window d j hh) K (mem_image_of_mem _ (mem_filter.mp he).1)

include call in
theorem trigger :
    0 ≤ A.instant hh K ∧ A.instant hh K < h ∧ 0 < (A.kept hh K).card ∧
    0.734*((A.kept hh K).card:ℝ) + A.loss (window d j hh) K <
      ∑ e ∈ A.available hh K, A.amount e := by
  obtain ⟨e,he,hk,eq,hlt,big⟩ := (A.data hh).base.found call
  refine ⟨((A.data hh).nonnegative e he).trans_eq eq.symm,hlt,?_,?_⟩
  · obtain ⟨f,hf,fe,fl⟩ := (A.data hh).spans e he (eq ▸ hlt)
    exact card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨hf,fe.trans hk⟩,fl.trans_eq eq.symm⟩⟩
  have left : (A.data hh).base.degreeAt K (A.instant hh K) = ((A.kept hh K).card:ℝ) := by
    rw [Network.degreeAt,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    refine congrArg (fun S : Finset (Edge L) => (S.card : ℝ)) ?_
    ext a
    simp only [kept,mem_filter]
    rfl
  have right : (A.data hh).base.through K (A.instant hh K) =
      ∑ e ∈ A.available hh K, A.amount e := by
    rw [Network.through,←sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [available,edges,fibre,mem_filter]
    rfl
  rw [← left,← right]
  exact big

variable [NeZero n]

def batch (A : Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (K : Piece n) :=
  (A.available hh K).image A.label

theorem decode {a : Label n} (ha : a ∈ A.batch hh K) :
    ∃ e ∈ A.available hh K, A.label e = a := mem_image.mp ha

theorem through_sum :
    ∑ a ∈ A.batch hh K, A.read A.amount a = ∑ e ∈ A.available hh K, A.amount e := by
  rw [batch,sum_image (fun _ he _ hf => A.identified (among he) (among hf))]
  exact sum_congr rfl fun e he => A.read_label _ (among he)

theorem within (he : e ∈ A.available hh K) : (A.point e).1 ∈ K :=
  shore_sub ((A.locate (mem_image.mpr ⟨e,among he,piece_of he⟩)).below
    (window d j hh)) (child_of he) (A.point_spec (among he)).1

theorem outside (he : e ∈ A.available hh K) : (A.point e).2 ∉ K :=
  disjoint_left.mp (A.away (window d j hh) (A.locate (mem_image.mpr ⟨e,among he,piece_of he⟩))
    (A.P.mem_contacts.mp (among he)).1) (A.point_spec (among he)).2.1

theorem window_price {a : Label n} (ha : a ∈ A.batch hh K) :
    Windows.clipped d a ∈ Set.Icc (Windows.floorPrice d j)
      (Windows.floorPrice d j * (1 + A.instant hh K)) := by
  obtain ⟨e,he,rfl⟩ := decode ha
  rw [A.exact_price (among he)]
  exact ⟨le_mul_of_one_le_right (Windows.floor_pos _ _).le
    (le_add_of_nonneg_right (surcharge_nn _ _)),
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mem_filter.mp he).2) (Windows.floor_pos _ _).le⟩

include call in
theorem per_child (v : Fin n) :
    (∑ a ∈ (A.batch hh K).filter (fun a => A.mark a = v), A.read A.amount a) ≤ 0.367 := by
  let Z := (A.available hh K).filter (fun e => A.mark (A.label e) = v)
  have eq : (A.batch hh K).filter (fun a => A.mark a = v) = Z.image A.label := by
    rw [batch,filter_image]
  have act {e} (he : e ∈ Z) := among (mem_filter.mp he).1
  rw [eq,sum_image (fun _ he _ hf => A.identified (act he) (act hf))]
  have eq' : ∑ e ∈ Z, A.read A.amount (A.label e) = ∑ e ∈ Z, A.amount e :=
    sum_congr rfl fun e he => A.read_label _ (act he)
  rw [eq']
  rcases Z.eq_empty_or_nonempty with h|⟨e,he⟩
  · rw [h,sum_empty];norm_num
  have sub : Z ⊆ (A.edges (ceiling d j h) K).filter (fun a => a.2 = e.2) := by
    intro f hf
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hf).1).1,
      (A.mark_eq (act hf) (act he)).mp ((mem_filter.mp hf).2.trans (mem_filter.mp he).2.symm)⟩
  have mem := mem_image_of_mem Prod.snd (mem_filter.mp (sub he)).1
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ hf _ =>
    A.weight_nn (mem_filter.mp (mem_filter.mp hf).1).1)).trans
      ((A.supply (window d j hh) K (at_location call) e.2 mem).2.trans (min_le_right _ _))

include call in
theorem bad_set {B : Labels n} (sub : B ⊆ A.batch hh K)
    (bad : ∀ a ∈ B, ¬ ((at_location call).chart (window d j hh)).Good (vertex d j (A.mark a))) :
    ∑ a ∈ B, A.read A.amount a ≤ 0.734 + A.loss (window d j hh) K := by
  let Z := (A.available hh K).filter fun e => A.label e ∈ B
  have act {e} (he : e ∈ Z) := among (mem_filter.mp he).1
  have eq : B = Z.image A.label := by
    ext b
    constructor
    · intro hb
      obtain ⟨e,he,rfl⟩ := decode (sub hb)
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hb⟩,rfl⟩
    intro hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp he).2
  rw [eq,sum_image (fun _ he _ hf => A.identified (act he) (act hf))]
  refine le_trans (le_of_eq (sum_congr rfl (fun e he => A.read_label A.amount (act he)))) ?_
  apply A.no_good (window d j hh) (at_location call)
    ((filter_subset _ _).trans (filter_subset _ _))
  intro e he
  have no := bad _ (mem_filter.mp he).2
  rwa [A.mark_label (act he)] at no

end Reservations.Assembly.Discount.Cutoff.Board
#print axioms Reservations.Assembly.Discount.Cutoff.Board.trigger
#print axioms Reservations.Assembly.Discount.Cutoff.Board.bad_set
