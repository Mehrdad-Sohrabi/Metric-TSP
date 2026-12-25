import Reservations.PathSoftOffer

/-!
# §6.7. Alternate tracked labels on the same block

The carrier argument counts only the untracked forest. A block may
therefore replace its tracked labels provided their full descendant
fees are deducted. All witnesses below use the same earlier edges,
the same blocked vertices and the same untracked forest conditions
as the original answer.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

structure Alternative (J : Finset (Piece n)) where
  kit : Kit n
  keep : Edges n
  free : Labels q.final.card
  index : Label q.final.card → Label n
  valid : q.BlockKit J G kit
  split : kit.1 = keep + copies free index
  sub : free ⊆ q.blockEdges J
  forest : (edgeGraph free).IsAcyclic
  belongs : ∀ e ∈ free, index e ∈ Paths.Search.labels q.U e
  active : (J ∩ A.edits G).Nonempty → free.Nonempty
  change : (free \ P.stopped).Nonempty → (J ∩ A.edits G).Nonempty
  single : (free \ P.stopped).card ≤ 1

namespace Alternative
variable {P A G} (D : P.Alternative A G J)

def earned :=
  P.credit J D.kit + (∑ i ∈ q.portion P.tree J, P.surchargeAt i) -
    cost (fun b => R.price*S.tracking b) D.keep

def ends := A.endCharge G (copies D.free D.index)

def ofDecision (z : P.Decision A G J) : P.Alternative A G J :=
  ⟨z.kit,copies z.pay P.labels,z.free,z.index,z.valid,z.split,z.sub,z.forest,z.belongs,
    z.active,z.change,z.single⟩

def tracked (no : ¬(J ∩ A.edits G).Nonempty) {K : Kit n} (hk : q.BlockKit J G K) :
    P.Alternative A G J where
  kit := K
  keep := K.1
  free := ∅
  index := P.labels
  valid := hk
  split := by simp [copies_as_sum]
  sub := empty_subset _
  forest := isAcyclic_of_subset (empty_subset _) P.search.forest
  belongs := fun _ h => (notMem_empty _ h).elim
  active := fun h => (no h).elim
  change := by simp
  single := by simp

end Alternative

/-- A bid must pay every end, the soft score and the base strategy. -/
def accepts (J : Finset (Piece n)) (z : ℝ) :=
  ∃ D : P.Alternative A G J, R.price*P.improved A G J ≤ D.earned ∧
    R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends + z ≤ D.earned

theorem accepts_kit (hx : x ∈ subtourLP n) (no : ¬(J ∩ A.edits G).Nonempty)
    {K : Kit n} (hk : q.BlockKit J G K) {z : ℝ} (hz : 0 ≤ z)
    (price : Charge c c x K + cost (fun b => R.price*S.tracking b) K.1 +
        R.price*P.bestOffer A G J + z ≤
      ∑ i ∈ q.portion P.tree J, (c (P.labels i) + P.surchargeAt i)) :
    P.accepts A G J z := by
  have he : (Alternative.tracked (P:=P) no hk).ends = 0 := by
    simp [Alternative.ends,Alternative.tracked,copies_as_sum]
  have better : P.improved A G J ≤ P.bestOffer A G J := by
    rw [← P.no_edit A G hx no]
    exact (P.offer_le A G (.inl rfl)).trans (P.physical_le A G (.inl rfl))
  have price' : R.price*P.bestOffer A G J + z ≤ (Alternative.tracked (P:=P) no hk).earned := by
    rw [sum_add_distrib] at price
    simp only [Alternative.earned,Alternative.tracked,credit]
    linarith only [price]
  refine ⟨Alternative.tracked no hk,?_,by rw [he,mul_zero,add_zero]; exact price'⟩
  exact ((mul_le_mul_of_nonneg_left better (show 0 ≤ R.price from (d.positive _).le)).trans
    (le_add_of_nonneg_right hz)).trans price'

theorem accepts_tree (hx : x ∈ subtourLP n) (no : ¬(J ∩ A.edits G).Nonempty)
    {l : Label q.final.card → Label n} (tree : q.OnTree H J l) {z : ℝ} (hz : 0 ≤ z)
    (price : (∑ i ∈ H, (c (l i) + R.price*S.tracking (l i))) +
        R.price*P.bestOffer A G J + z ≤
      ∑ i ∈ q.portion P.tree J, (c (P.labels i) + P.surchargeAt i)) :
    P.accepts A G J z := by
  apply P.accepts_kit A G hx no (OnTree.plain tree G) hz
  simp only [charge_no_test,cost_copies,← sum_add_distrib]
  exact price

/-- The amount a fully tracked alternative earns after paying the soft score.
A negative value gives no benefit over the original response. -/
def treeSaving (J : Finset (Piece n))
    (w : Labels q.final.card × (Label q.final.card → Label n)) :=
  (∑ i ∈ q.portion P.tree J, (c (P.labels i) + P.surchargeAt i)) -
    ((∑ i ∈ w.1, (c (w.2 i) + R.price*S.tracking (w.2 i))) + R.price*P.bestOffer A G J)

def treeOffers (J : Finset (Piece n)) :=
  ((univ : Finset (Labels q.final.card × (Label q.final.card → Label n))).filter
    fun w => ¬(J ∩ A.edits G).Nonempty ∧ q.OnTree w.1 J w.2).image (P.treeSaving A G J)

def cash (J) := (insert 0 (P.treeOffers A G J)).max' (insert_nonempty _ _)

theorem cash_nn (J) : 0 ≤ P.cash A G J := le_max' _ _ (mem_insert_self _ _)

theorem cash_ge (no : ¬(J ∩ A.edits G).Nonempty)
    {l : Label q.final.card → Label n} (tree : q.OnTree H J l) :
    P.treeSaving A G J (H,l) ≤ P.cash A G J :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ _,no,tree⟩)))

theorem cash_exists (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) : P.accepts A G J (P.cash A G J) := by
  have h : P.cash A G J ∈ insert 0 (P.treeOffers A G J) := max'_mem _ _
  rcases mem_insert.mp h with zero|other
  · obtain ⟨D,hD,hE⟩ := P.respond_soft A G hc hx hq ha hj
    rw [zero]
    exact ⟨Alternative.ofDecision D,hD,by rw [add_zero]; exact hE⟩
  obtain ⟨⟨H,l⟩,valid,eq⟩ := mem_image.mp other
  obtain ⟨_,no,tree⟩ := mem_filter.mp valid
  apply P.accepts_tree A G hx no tree (P.cash_nn A G J)
  rw [← eq,treeSaving]
  dsimp only
  exact le_of_eq (by ring)

/-- The final bid may exceed the charge for this block. All profitable
fully tracked trees enter the comparison even when its charge is zero. -/
def extraBid (J : Finset (Piece n)) (z : ℝ) :=
  if P.accepts A G J z then max (P.cash A G J) z else P.cash A G J

theorem extraBid_cash (J) (z) : P.cash A G J ≤ P.extraBid A G J z := by
  rw [extraBid]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem extraBid_nn (J) (z) : 0 ≤ P.extraBid A G J z :=
  (P.cash_nn A G J).trans (P.extraBid_cash A G J z)

theorem bid_exists (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) (z : ℝ) : P.accepts A G J (P.extraBid A G J z) := by
  have plain := P.cash_exists A G hc hx hq ha hj
  rw [extraBid]
  split
  next h =>
    rcases le_or_gt z (P.cash A G J) with hl|hr
    · rwa [max_eq_left hl]
    rwa [max_eq_right hr.le]
  exact plain

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.accepts_tree
