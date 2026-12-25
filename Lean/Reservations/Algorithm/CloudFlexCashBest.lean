import CloudKeepQuoteBuy
import Reservations.PathAdvanceAlternate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# One fully tracked minimum tree in every block

The edge order is the negative of the least tracked cost between two
children. A single maximal forest selected by this order restricts to a
minimum forest in every block, even when the edge order takes negative
values. The winning labels then minimize the actual printed charge.
-/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Paths.Search Bands Region.Schedule SmallCut Flex Flex.Measure
set_option maxHeartbeats 2150000
set_option maxRecDepth 10500

def fee (w : Lot) (a : Index) :=
  first w.1 a + w.1.1.2 * retained w.1.1.2 w.2.1 a
def choice (w : Lot) := winner w.1 (fee w)
def value (w : Lot) := fee w (choice w)

noncomputable section
open scoped Classical
variable {n m : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {J : Finset (Piece n)} {e : Label q.final.card}
    {T Y : Labels q.final.card} {l k : Label q.final.card → Label n}
    {w : Lot}

def charge (S : q.PriceSeed) (b : Label n) := c b + R.price * S.tracking b

def least (S : q.PriceSeed) (e : Label q.final.card) :=
  if h : e ∈ q.F then ((labels q.U e).image (charge S)).min'
    ((S.book.exists_label e h).image _) else 0

def score (S : q.PriceSeed) (e : Label q.final.card) := -least S e

theorem least_le (he : e ∈ q.F) {b : Label n} (hb : b ∈ labels q.U e) :
    least S e ≤ charge S b := by
  rw [least,dite_eq_left he]
  exact min'_le _ _ (mem_image_of_mem _ hb)

theorem fee_eq (h : QuoteFor S e w) (a b : Fin n) :
    (fee w (a.val,b.val) : ℝ) = charge S s(a,b) := by
  rw [fee,Rat.cast_add,Rat.cast_mul,h.track,h.level,h.first_eq]
  rfl

theorem choice_spec (h : QuoteFor S e w) :
    ∃ i j : Fin n, choice w = (i.val,j.val) ∧ s(i,j) ∈ labels q.U e ∧
      charge S s(i,j) = least S e ∧ (value w : ℝ) = least S e := by
  obtain ⟨i,j,eq,hit,lo⟩ := h.best _ _ (fee_eq h)
  have exactFee : charge S s(i,j) = least S e := by
    apply le_antisymm _ (least_le h.adj hit)
    rw [least,dite_eq_left h.adj]
    apply le_min'
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact lo _ hb
  refine ⟨i,j,eq,hit,exactFee,?_⟩
  rw [value,choice,eq,fee_eq h,exactFee]

theorem signed_max {F U V : Labels m} {z : Vec m}
    (wf : F ⊆ TSPGap.edgeFinset m) (h : Priority U F ∅ ∅ z)
    (other : Forest V F) : (∑ a ∈ V, z a) ≤ ∑ a ∈ U, z a := by
  let b := (insert 0 (F.image z)).min' (insert_nonempty _ _)
  have low {a} (ha : a ∈ F) : 0 ≤ z a - b :=
    sub_nonneg.mpr (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ ha)))
  have bound (t : ℝ) : ((above V z t).card:ℝ) ≤ (above U z t).card := by
    have full : spans U (above F z t) := by simpa only [empty_union] using h.finish t
    have eq : U ∩ above F z t = above U z t := by
      ext a
      simp only [mem_inter,Paths.Graphic.above,mem_filter]
      exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,h.tree.sub q.1,q.2⟩⟩
    rw [← eq]
    exact Nat.cast_le.mpr (dominated ((filter_subset _ _).trans wf) (h.tree.restrict full)
      (fun _ ha => mem_filter.mpr ⟨other.sub (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
      (isAcyclic_of_subset (filter_subset _ _) other.acyclic))
  have result := order_stat V U z bound (fun v => v-b) (fun _ _ hu => sub_le_sub hu le_rfl)
    (fun _ ha => low (other.sub ha)) (fun _ ha => low (h.tree.sub ha))
  simpa only [sum_sub_distrib,sum_const,other.equal_card h.tree wf,sub_le_sub_iff_right] using result

def Optimal (S : q.PriceSeed) (T : Labels q.final.card) (l : Label q.final.card → Label n) :=
  Priority T q.F ∅ ∅ (score S) ∧ ∀ e ∈ T, l e ∈ labels q.U e ∧ charge S (l e) = least S e

theorem local_tree (h : Optimal S T l) (hj : J ∈ q.blocks.blocks) :
    q.OnTree (q.portion T J) J l :=
  ⟨hj,q.portion_forest h.1.tree hj,fun a ha => (h.2 a (mem_inter.mp ha).1).1⟩

theorem local_best (h : Optimal S T l) (other : q.OnTree Y J k) :
    (∑ a ∈ q.portion T J, charge S (l a)) ≤ ∑ a ∈ Y, charge S (k a) := by
  have span : spans T (q.blockEdges J) := (q.portion_forest h.1.tree other.member).reach
  have fit : Priority (q.portion T J) (q.blockEdges J) ∅ ∅ (score S) := by
    simpa only [empty_inter,Region.Schedule.portion] using h.1.restrict q.F_sub (empty_subset _) Subset.rfl (q.block_sub J) span
  have bound := signed_max ((q.block_sub J).trans q.F_sub) fit other.forest
  simp only [score,sum_neg_distrib,neg_le_neg_iff] at bound
  calc
    _ = ∑ a ∈ q.portion T J, least S a :=
      sum_congr rfl (fun a ha => (h.2 a (mem_inter.mp ha).1).2)
    _ ≤ ∑ a ∈ Y, least S a := bound
    _ ≤ _ := sum_le_sum fun a ha => least_le (other.sub ha) (other.label _ ha)

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.local_best

