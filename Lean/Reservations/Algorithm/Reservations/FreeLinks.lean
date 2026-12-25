import Reservations.ChildPathLedger
import Reservations.RegionCount

/-!
# Free zero-cost links in the common prescription

Step 3 of `Notes/Paths.md` adds the required free zero-cost links to the
paid links. Here the free links are the zero-cost edges of the Kruskal tree.
The paid links of `ChildTrees.prescription` number `∑_R (|children R| - 1)`,
which is the number of positive Kruskal edges, so with the free links the
prescription has exactly `n - 1` links, as `OnFlows.size` requires. Free links
have price zero, so the path ledger is unchanged.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP Bands
open scoped Classical

variable {n : ℕ} {c x : Vec n} {D : Bands c x}

/-- A prescription extended by free links on a set of zero-cost labels. -/
def Prescription.withFree (a : Prescription D) (Z : Finset (Label n)) (hz : ∀ e ∈ Z, c e = 0) :
    Prescription D where
  count := a.count + Z.card
  link := Fin.addCases (fun i => a.link i)
    (fun k => .free (Z.equivFin.symm k).val (hz _ (Z.equivFin.symm k).2))
  mid := a.mid.map (Fin.castAddEmb Z.card)
  distinct := by
    intro i j p q hi hj e
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.addCases_left] at hi hj
        rw [a.distinct i j p q hi hj e]
      | right k => simp [Fin.addCases_right] at hj
    | right k => simp [Fin.addCases_right] at hi
  size := by
    intro R
    rw [← a.size R]
    congr 1
    have h : ∀ i : Fin (a.count + Z.card),
        (Fin.addCases (motive := fun _ => Link D) (fun i => a.link i)
          (fun k => .free (Z.equivFin.symm k).val (hz _ (Z.equivFin.symm k).2)) i).parent =
          some R ↔ ∃ j, Fin.castAdd Z.card j = i ∧ (a.link j).parent = some R := by
      intro i
      induction i using Fin.addCases with
      | left j =>
        rw [Fin.addCases_left]
        constructor
        · exact fun h => ⟨j,rfl,h⟩
        · rintro ⟨j',e,h⟩
          rw [Fin.castAdd_inj.mp e] at h
          exact h
      | right k =>
        rw [Fin.addCases_right]
        simp only [Link.parent,reduceCtorEq,false_iff,not_exists,not_and]
        intro j e
        have := congrArg Fin.val e
        simp only [Fin.val_castAdd,Fin.val_natAdd] at this
        omega
    rw [Finset.filter_congr (fun i _ => h i)]
    have eq : (univ.filter fun i : Fin (a.count + Z.card) =>
        ∃ j, Fin.castAdd Z.card j = i ∧ (a.link j).parent = some R) =
        (univ.filter fun i => (a.link i).parent = some R).map (Fin.castAddEmb Z.card) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_map]
      constructor
      · rintro ⟨j,e,hj⟩
        exact ⟨j,hj,e⟩
      · rintro ⟨j,hj,e⟩
        exact ⟨j,e,hj⟩
    rw [eq,card_map]

theorem Prescription.withFree_count (a : Prescription D) (Z : Finset (Label n))
    (hz : ∀ e ∈ Z, c e = 0) : (a.withFree Z hz).count = a.count + Z.card := rfl

/-- Free links do not change the path ledger: they have price zero. -/
theorem Prescription.withFree_path {hx : x ∈ subtourLP n} (L : D.Schedules hx)
    (a : Prescription D) (Z : Finset (Label n)) (hz : ∀ e ∈ Z, c e = 0)
    (hc : IsMetric c) {K : Finset (Label n)} (hK : IsKruskal (-c) K) :
    ((a.withFree Z hz).links L hc hK).path = (a.links L hc hK).path := by
  unfold CommonLinks.path Completion.missing CommonLinks.pathMass
  change (∑ i : Fin (a.count + Z.card), _) = ∑ i : Fin a.count, _
  rw [Fin.sum_univ_add]
  simp only [Prescription.links,Prescription.withFree,Fin.addCases_left,Fin.addCases_right,
    Link.price,zero_mul,sum_const_zero,add_zero]

/-- The same links with another set of middle links. The interface puts no condition on
`mid`: `Portions.fixed` bounds `midLoss` for every subset, and `midLoss` only enters the
path room as a credit. -/
def Prescription.withMid (a : Prescription D) (M : Finset (Fin a.count)) : Prescription D :=
  { a with mid := M }

theorem Prescription.withMid_path {hx : x ∈ subtourLP n} (L : D.Schedules hx)
    (a : Prescription D) (M : Finset (Fin a.count)) (hc : IsMetric c) {K : Finset (Label n)}
    (hK : IsKruskal (-c) K) :
    ((a.withMid M).links L hc hK).path = (a.links L hc hK).path := rfl

/-- The zero-cost edges of a Kruskal tree. -/
def zeroEdges (c : Vec n) (T : Finset (Label n)) : Finset (Label n) := T.filter fun e => c e = 0

theorem zeroEdges_zero (c : Vec n) (T : Finset (Label n)) : ∀ e ∈ zeroEdges c T, c e = 0 :=
  fun _ h => (mem_filter.mp h).2

/-- The regions' child counts add up to the positive edges of the Kruskal tree. -/
theorem children_total {T : Finset (Label n)} (hT : IsKruskal (-c) T) :
    (∑ R : D.Region, (R.children.card - 1)) = (T.filter fun e => 0 < c e).card := by
  have hcard : ∀ R : D.Region, R.children.card - 1 = (R.purchases T).card := by
    intro R
    have := R.purchases_card hT
    omega
  simp only [hcard]
  rw [← card_biUnion (fun R _ S _ ne => Region.buys_disjoint ne T)]
  congr 1
  ext e
  constructor
  · intro he
    obtain ⟨R,_,hR⟩ := mem_biUnion.mp he
    obtain ⟨⟨ht,hp,_⟩,_⟩ := R.mem_buys.mp hR
    exact mem_filter.mpr ⟨ht,hp⟩
  · intro he
    obtain ⟨ht,hp⟩ := mem_filter.mp he
    obtain ⟨R,hR⟩ := Region.bought hT ht hp
    exact mem_biUnion.mpr ⟨R,mem_univ _,hR⟩

namespace ChildTrees
variable (C : ChildTrees D)

/-- The paid child-tree links together with the zero-cost Kruskal edges as free links. -/
def fullPrescription (T : Finset (Label n)) : Prescription D :=
  C.prescription.withFree (zeroEdges c T) (zeroEdges_zero c T)

/-- The full prescription has one link fewer than there are cities. -/
theorem full_count (hn : 0 < n) (hc : IsMetric c) {T : Finset (Label n)}
    (hT : IsKruskal (-c) T) :
    (C.fullPrescription T).count + 1 = n := by
  have hsize := hT.1.2.1
  have hsplit : (T.filter fun e => 0 < c e).card + (zeroEdges c T).card = T.card := by
    rw [zeroEdges,← card_union_of_disjoint (disjoint_filter.mpr fun e _ h h' => by
      rw [h'] at h; exact lt_irrefl 0 h)]
    congr 1
    ext e
    simp only [mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      rcases (hc.nonneg e).lt_or_eq with p|z
      · exact .inl ⟨h,p⟩
      · exact .inr ⟨h,z.symm⟩
  have paid : C.prescription.count = ∑ R : D.Region, (R.children.card - 1) := by
    change Fintype.card C.Edge = _
    rw [Fintype.card_sigma]
    refine sum_congr rfl fun R _ => ?_
    rw [Fintype.card_coe]
    have := R.tree_card (C.forest R)
    omega
  have total := children_total (D := D) hT
  change C.prescription.count + (zeroEdges c T).card + 1 = n
  omega

/-- No link of the full prescription has a diagonal cheapest label, as `OnFlows.off`
requires. -/
theorem full_off {hx : x ∈ subtourLP n} (L : D.Schedules hx) (hc : IsMetric c)
    {T K : Finset (Label n)} (hT : IsKruskal (-c) T) (hK : IsKruskal (-c) K) :
    ∀ i, ¬(((C.fullPrescription T).links L hc hK).least i).IsDiag := by
  intro i
  change ¬((C.fullPrescription T).link i).cheapest.IsDiag
  unfold fullPrescription Prescription.withFree
  induction i using Fin.addCases with
  | left j =>
    dsimp only
    rw [Fin.addCases_left]
    change ¬(Link.paid _).cheapest.IsDiag
    simp only [Link.cheapest]
    intro hd
    set b := C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2
    have he := off_label b.sep b.cheapest.1
    exact (mem_filter.mp he).2 hd
  | right k =>
    dsimp only
    rw [Fin.addCases_right]
    simp only [Link.cheapest]
    have hz := ((zeroEdges c T).equivFin.symm k).2
    exact hT.1.1 _ (mem_filter.mp hz).1

end ChildTrees
end Reservations.Grid
