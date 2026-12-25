import Reservations.HeadActive
import Reservations.ChainLocal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Separating the fixed routes from current retention

The same route can be used at every threshold. A current retention
keeping D leaves the direction at D precisely when the unobstructed
route reaches D and none of the retained ancestors up to the original
head side intervenes. This argument is valid for any fixed routing
weight, including the priority given to remaining children.
-/
noncomputable section
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 650000
variable {n : ℕ} {K : Finset (Fin n) → Prop} {D : Finset (Fin n)}

/-- When testing just D, stop the route there or at a singleton. -/
def onlyAt (D : Finset (Fin n)) : Finset (Fin n) → Prop :=
  aboveKeep (fun _ => False) D

theorem onlyAt_single (v : Fin n) : onlyAt D {v} :=
  aboveKeep_single _ _ _

theorem chain_first (L : Laminar.Family n) (w : Finset (Fin n) → ℝ) (p : L.Node)
    (hs : ∀ v, K {v}) (hk : K D) (hit : ∃ k, (L.freeSeq w p k).val = D)
    (clear : ∀ E ∈ L.sets, D ⊂ E → E ⊆ p.val → ¬ K E) :
    (L.chain K w p).val = D := by
  obtain ⟨k,hk'⟩ := hit
  have hmin : Laminar.Family.stopIdx (w:=w) hs p ≤ k :=
    Nat.find_min' (Laminar.Family.exists_keep_free (w:=w) hs p) (hk'.symm ▸ hk)
  have hsub : D ⊆ (L.chain K w p).val := by
    rw [← hk',Laminar.Family.chain_eq_free hs p]
    exact L.le_iff.mp (Laminar.Family.freeSeq_mono p hmin)
  by_contra he
  exact clear _ (L.chain K w p).2 (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm he⟩)
    (L.le_iff.mp (Laminar.Family.chain_le hs p)) (Laminar.Family.chain_keep hs p)

theorem chain_static (L : Laminar.Family n) (w : Finset (Fin n) → ℝ) (p : L.Node)
    (hs : ∀ v, K {v}) (hk : K D) (hd : D.Nonempty) :
    (L.chain K w p).val = D ↔
      (L.chain (onlyAt D) w p).val = D ∧
      ∀ E ∈ L.sets, D ⊂ E → E ⊆ p.val → ¬ K E := by
  constructor
  · intro h
    refine ⟨chain_first L w p onlyAt_single (aboveKeep_self _ _) ?_ ?_,?_⟩
    · exact ⟨_,by rw [← Laminar.Family.chain_eq_free hs p,h]⟩
    · intro E _ hE _ he
      exact (aboveKeep_above hd hE (K:=fun _ => False)).mp he
    · intro E hE hsub he
      rw [← h] at hsub
      exact Laminar.Family.chain_between (w:=w) hs p ⟨E,hE⟩
        (L.lt_iff.mpr hsub) (L.le_iff.mpr he)
  rintro ⟨h,clear⟩
  refine chain_first L w p hs hk ?_ clear
  exact ⟨_,by rw [← Laminar.Family.chain_eq_free (onlyAt_single (D:=D)) p,h]⟩

variable {c x : Vec n} {d : Bands c x} (hn : 0 < n)

def arrives (A : Adjacency d) (f : Label n → ℝ) (r : Fin n) (b : Bool)
    (D : Finset (Fin n)) :=
  (starOf hn (keep := onlyAt D) A f r b).val = D

theorem arrival_iff (A : Adjacency d) (f : Label n → ℝ) (r : Fin n) (b : Bool)
    (hs : ∀ v, K {v}) (hk : K D) (hd : D.Nonempty) :
    (starOf hn (keep:=K) A f r b).val = D ↔
      arrives hn A f r b D ∧
      ∀ E ∈ (ofBands d hn).sets, D ⊂ E → E ⊆ sideOf A b → ¬ K E := by
  unfold arrives starOf
  exact chain_static _ _ (sideNode hn A b) hs hk hd

theorem arrival_off (A : Adjacency d) (f : Label n → ℝ) (r : Fin n) (b : Bool)
    (hit : arrives hn A f r b D) : Disjoint D (sideOf A (!b)) := by
  unfold arrives at hit
  rw [← hit]
  exact (sideOf_disjoint A b).mono_left
    (starOf_sub hn (hsingle:=onlyAt_single (D:=D)) A f r b)

theorem side_proper (A : Adjacency d) (b : Bool) : ¬ univ ⊆ sideOf A b := by
  have ne : (sideOf A (!b)).Nonempty := by
    unfold sideOf
    split
    · exact (A.parent.mem_children.mp A.right).1.nonempty
    exact (A.parent.mem_children.mp A.left).1.nonempty
  obtain ⟨v,hv⟩ := ne
  exact fun h => disjoint_left.mp (sideOf_disjoint A b) (h (mem_univ v)) hv

theorem land_singletons (A : Adjacency d) (f : Label n → ℝ) (r : Fin n) (b : Bool)
    {B : Finset (Fin n)} (ho : Disjoint B (sideOf A (!b))) :
    massIn A f r b B = ∑ i ∈ B, massIn A f r b {i} := by
  induction B using Finset.induction_on with
  | empty => simp [massIn]
  | @insert v B h ih =>
    have hd : Disjoint ({v} : Finset (Fin n)) B := disjoint_singleton_left.mpr h
    have he : ({v} : Finset (Fin n)) ∪ B = insert v B := singleton_union ..
    rw [sum_insert h,← ih (ho.mono_left (subset_insert _ _)),← he]
    exact massIn_union A f r b hd (he.symm ▸ ho)

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.arrival_iff
#print axioms Reservations.Paper.Flex.land_singletons
