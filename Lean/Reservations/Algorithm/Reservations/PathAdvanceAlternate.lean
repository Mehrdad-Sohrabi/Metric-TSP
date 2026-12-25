import Reservations.PathAdvanceReserve
import Reservations.PathAdvanceLeaf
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

def replacementPrice (_P : PriceRun S B) (b : Label n) :=
  c b + R.price*S.tracking b

def currentPrice (i) := c (P.labels i) + P.surchargeAt i

theorem accepts_replacement {E : Labels q.final.card} {z : ℝ} (hz : 0 ≤ z) (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (no : ¬(J ∩ A.edits G).Nonempty) (he : E ⊆ q.portion P.tree J)
    {k : Edges n} {r : Rule n}
    (valid : q.BlockKit J G (copies E P.labels + k,{r}))
    (price : cost P.replacementPrice k + Rule.fee c x r +
        R.price*P.bestOffer A G J + z ≤
      ∑ i ∈ q.portion P.tree J \ E, P.currentPrice i) :
    P.accepts A G J z := by
  let D : P.Alternative A G J := {
    kit := (copies E P.labels + k,{r})
    keep := copies (E \ P.stopped) P.labels + k
    free := E ∩ P.stopped
    index := P.labels
    valid := valid
    split := by
      rw [add_right_comm,split_copies]
    sub := inter_subset_left.trans (he.trans inter_subset_right)
    forest := isAcyclic_of_subset (inter_subset_left.trans he) (P.atTree hj).forest.acyclic
    belongs := fun _ h => (P.atTree hj).label _ (he (mem_inter.mp h).1)
    active := fun h => False.elim (no h)
    change := fun ⟨_,h⟩ => False.elim ((mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp h).1).2)
    single := card_le_one.mpr fun _ h => False.elim
      ((mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp h).1).2)
  }
  have quiet : D.ends = 0 := by
    refine sum_eq_zero fun V hv => Nat.cast_eq_zero.mpr (Route.quiet fun i hi => ?_)
    obtain ⟨e,hm,rfl⟩ := mem_copies.mp hi
    exact P.quiet A G hv (mem_inter.mp hm).2 (D.belongs _ hm)
  have pay : cost (fun b => R.price*S.tracking b) (copies (E \ P.stopped) P.labels) ≤
      ∑ i ∈ E, P.surchargeAt i := by
    rw [cost_copies]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show E \ P.stopped ⊆ E from sdiff_subset) (fun i _ _ => P.surchargeAt_nn i))
    exact sum_le_sum fun i hi => (P.surchargeAt_eq
      (mem_inter.mp (he (mem_sdiff.mp hi).1)).1 (mem_sdiff.mp hi).2).ge
  have cost_eq (k : Edges n) : cost P.replacementPrice k = cost c k + cost (fun b => R.price*S.tracking b) k := by
    induction k using Multiset.induction_on with
    | empty => simp [cost]
    | @cons a k ih =>
      simp only [cost,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      rw [replacementPrice,ih]
      ring
  have cover : R.price*P.bestOffer A G J + z ≤ D.earned := by
    rw [cost_eq,sum_sdiff_eq_sub he] at price
    simp only [currentPrice,sum_add_distrib] at price
    simp only [D,Alternative.earned,credit,Route.charge_eq,cost_add,
      Multiset.map_singleton,Multiset.sum_singleton]
    rw [cost_copies]
    linarith only [price,pay]
  have better : P.improved A G J ≤ P.bestOffer A G J := by
    rw [← P.no_edit A G hx no]
    exact (P.offer_le A G (.inl rfl)).trans (P.physical_le A G (.inl rfl))
  refine ⟨D,?_,by rw [quiet,mul_zero,add_zero]; exact cover⟩
  exact ((mul_le_mul_of_nonneg_left better (show 0 ≤ R.price from (d.positive _).le)).trans
    (le_add_of_nonneg_right hz)).trans cover


end Reservations.Bands.Region.Schedule.PriceRun
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {T : Labels q.final.card}
  {U V : Piece n}
theorem strand_adj (he : (q.indexed T).Adj U V) :
    q.strand U V ∈ T ∧ Sym2.map q.U (q.strand U V) = s(U,V) := by
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  rw [q.strand_eq]
  exact ⟨(edgeGraph_adj.mp h).1,rfl⟩

namespace PriceRun
variable {J : Finset (Piece n)} {H : Labels q.final.card}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

/-- For a pendant with owner U, buy two new links and reserve the old
link to W. The price test only uses the links incident to U. -/
def fundedFork (J : Finset (Piece n)) (z : ℝ) (U W : Piece n)
    (b m : Label n) (M : Labels n) : Prop :=
  cost P.replacementPrice ({b}+{m}) + Rule.fee c x ⟨U,M,P.labels (q.strand U W)⟩ +
    R.price*P.bestOffer A G J + z ≤
    ∑ i ∈ q.portion P.tree J \ q.restEdges (q.portion P.tree J) U, P.currentPrice i

/-- The only non-tree comparison needed by the shortfall proofs.
Each fork is indexed by six cells and two labels. -/
def forkBid (J : Finset (Piece n)) (z : ℝ) : Prop :=
  0 ≤ z ∧ ¬(J ∩ A.edits G).Nonempty ∧
  ∃ U W V Y X Z b m, q.Fork (q.portion P.tree J) J U W V Y X Z ∧ b ∈ betweenEdges V W ∧
    ((Even (crossings U G) ∧ m ∈ betweenEdges U Z ∧
      P.fundedFork A G J z U W b m (offers U ((q.neighbors U).erase Z))) ∨
     (Odd (crossings U G) ∧ m ∈ betweenEdges Y W ∧
      P.fundedFork A G J z U W b m (offers U (q.neighbors U))))

def offered (J : Finset (Piece n)) (z : ℝ) := z ≤ P.cash A G J ∨ P.forkBid A G J z

theorem fork_accepts (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) {z : ℝ}
    (h : P.forkBid A G J z) : P.accepts A G J z := by
  obtain ⟨hz,no,U,W,V,Y,X,Z,b,m,f,hb,h⟩ := h
  have hr := (P.atTree hj).label_pair (strand_adj f.tip).1 (strand_adj f.tip).2
  rcases h with ⟨par,hm,price⟩|⟨par,hm,price⟩
  · exact P.accepts_replacement A G hz hx hj no (filter_subset _ _)
      (f.even_reserve (P.atTree hj) par hb hm hr) price
  exact P.accepts_replacement A G hz hx hj no (filter_subset _ _)
    (f.odd_reserve (P.atTree hj) par hb hm hr) price

theorem offered_tree (_hx : x ∈ subtourLP n) (no : ¬(J ∩ A.edits G).Nonempty)
    {l : Label q.final.card → Label n} (tree : q.OnTree H J l) {z : ℝ} (_hz : 0 ≤ z)
    (price : (∑ i ∈ H, (c (l i) + R.price*S.tracking (l i))) +
        R.price*P.bestOffer A G J + z ≤
      ∑ i ∈ q.portion P.tree J, (c (P.labels i) + P.surchargeAt i)) :
    P.offered A G J z := by
  refine Or.inl (le_trans ?_ (P.cash_ge A G no tree))
  rw [treeSaving]
  exact le_sub_iff_add_le'.mpr price

/-- The final bid may exceed the charge for this block. All profitable
fully tracked trees enter the comparison even when its charge is zero. -/
def extraBid (J : Finset (Piece n)) (z : ℝ) :=
  if P.offered A G J z then max (P.cash A G J) z else P.cash A G J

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
    rw [max_eq_right hr.le]
    exact P.fork_accepts A G hx hj (h.resolve_left hr.not_ge)
  exact plain

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.accepts_tree
