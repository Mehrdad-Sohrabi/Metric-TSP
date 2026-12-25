import Reservations.ChildTreeBlocks
import Reservations.LabelLedger

/-!
# The path ledger of the prescribed children trees

Step 3 of the §6 plan in `Notes/Paths.md`.

For the trees of `ChildTreeBlocks`, chosen in every region from the local
plan of the schedules, the path term of the common ledger is

  `∑ R, R.price * (q.attachmentCount + ∑ e ∈ B.all, (1 - q.cap e))`,

with `q` the local plan of `R` and `B` its block trees
(`Blocks.path_eq`). An added edge has a removed endpoint, so its bundle is
empty and it pays its full price. A surviving edge joins two final shores,
which are never removed, and its bundle carries the pair mass of the two
shores.
-/

noncomputable section

namespace Reservations.Bands.Schedules
open Finset TSPGap
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (L : Schedules d hx)

theorem step_mem (i : Fin L.m) : L.step i ∈ (L.localPlan (L.site i)).steps :=
  (L.enum i).2.property

/-- A shore removed by a step of a local plan is removed by the schedules. -/
theorem removed_of_step {R : d.Region} {s : Region.Step n} (hs : s ∈ (L.localPlan R).steps)
    {U : Piece n} (hU : U ∈ s.ends) : U ∈ L.removals := by
  let σ : L.Site := ⟨R, ⟨s, hs⟩⟩
  have hstep : L.step (L.enum.symm σ) = s := by
    simp only [Schedules.step, σ]
    rw [Equiv.apply_symm_apply]
  exact mem_biUnion.mpr ⟨L.enum.symm σ, mem_univ _, by rw [hstep]; exact hU⟩

/-- Final shores of a local plan are never removed. -/
theorem final_not_removed {R : d.Region} {U : Piece n} (hU : U ∈ (L.localPlan R).final) :
    U ∉ L.removals := by
  intro hrem
  obtain ⟨i,-,hi⟩ := mem_biUnion.mp hrem
  have hsite : L.site i = R :=
    Grid.child_unique (L.removal_parent i hi) ((L.localPlan R).final_sub hU)
  have hs := L.step_mem i
  rw [hsite] at hs
  exact disjoint_left.mp (L.localPlan R).final_disjoint hU (mem_biUnion.mpr ⟨_,hs,hi⟩)

/-- A child that is not a final shore is removed. -/
theorem removed_of_not_final {R : d.Region} {U : Piece n} (hc : U ∈ R.children)
    (hU : U ∉ (L.localPlan R).final) : U ∈ L.removals := by
  rw [(L.localPlan R).children_split] at hc
  rcases mem_union.mp hc with h | h
  · exact (hU h).elim
  · obtain ⟨s,hs,he⟩ := mem_biUnion.mp h
    exact L.removed_of_step hs he

end Reservations.Bands.Schedules
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Bands Paths.Graphic
open scoped Classical

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}

namespace ChildTrees
variable (C : ChildTrees D) (L : D.Schedules hx)

/-- The path term of the ledger, region by region. -/
theorem path_eq (hc : IsMetric c) {K : Finset (Label n)} (hK : IsKruskal (-c) K) :
    (C.prescription.links L hc hK).path =
      ∑ R : D.Region, R.price *
        ∑ e : ↥(C.tree R), (1 - min 1 (∑ f ∈ (C.adj R e).bundle L, x f)) := by
  unfold CommonLinks.path Completion.missing CommonLinks.pathMass
  simp only [Prescription.links, prescription]
  let eq := (Fintype.equivFin C.Edge).symm
  refine (Fintype.sum_equiv eq _
    (fun σ => σ.1.price * (1 - min 1 (∑ f ∈ (C.adj σ.1 σ.2).bundle L, x f)))
    (fun i => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  dsimp only
  rw [Finset.mul_sum]

end ChildTrees

variable (L : D.Schedules hx)

/-- Block trees for the local plan of every region. -/
abbrev Blocks := ∀ R : D.Region, (L.localPlan R).BlockTrees

theorem blocks_nonempty : Nonempty (Blocks L) :=
  ⟨fun R => Classical.choice (L.localPlan R).block_trees⟩

namespace Blocks
variable {L} (B : Blocks L)

/-- In every region, a spanning forest of the children graph that extends the
surviving block forest. -/
def trees : ChildTrees D where
  tree R := (B R).full_tree.choose
  forest R := (B R).full_tree.choose_spec.1

theorem lift_sub (R : D.Region) : (B R).lift ⊆ B.trees.tree R :=
  (B R).full_tree.choose_spec.2.1

theorem added_card (R : D.Region) :
    ((B.trees.tree R \ (B R).lift).card : ℝ) = (L.localPlan R).attachmentCount :=
  (B R).full_tree.choose_spec.2.2.1

theorem added_ends (R : D.Region) (i j : Fin (L.localPlan R).final.card)
    (h : s((L.localPlan R).emb i, (L.localPlan R).emb j) ∈ B.trees.tree R \ (B R).lift) :
    False :=
  (B R).full_tree.choose_spec.2.2.2 i j h

/-- The prescribed adjacency list of these trees. -/
def prescription : Prescription D := B.trees.prescription

/-- The two ends of a label, in some order. -/
theorem out_cases {k : ℕ} (a b : Fin k) :
    ((s(a,b) : Sym2 (Fin k)).out.1 = a ∧ (s(a,b) : Sym2 (Fin k)).out.2 = b) ∨
    ((s(a,b) : Sym2 (Fin k)).out.1 = b ∧ (s(a,b) : Sym2 (Fin k)).out.2 = a) := by
  have h : s((s(a,b) : Sym2 (Fin k)).out.1, (s(a,b) : Sym2 (Fin k)).out.2) = s(a,b) :=
    Quot.out_eq _
  exact Sym2.eq_iff.mp h

/-- A child index outside the final shores names a removed child. -/
theorem removed_kid (R : D.Region) (u : Fin R.children.card)
    (hu : ∀ i, (L.localPlan R).emb i ≠ u) : R.kid u ∈ L.removals := by
  refine L.removed_of_not_final (R.kid_mem u) fun hf => ?_
  obtain ⟨i,hi⟩ := (L.localPlan R).U_onto hf
  exact hu i (R.kid_inj (((L.localPlan R).kid_emb i).trans hi))

/-- An added edge has an empty bundle. -/
theorem added_bundle (R : D.Region) (e : ↥(B.trees.tree R)) (he : e.val ∉ (B R).lift) :
    (B.trees.adj R e).bundle L = ∅ := by
  have hnot : ¬ (B.trees.adj R e).accept L := by
    intro hacc
    have hcase : (∀ i, (L.localPlan R).emb i ≠ (B.trees.ends R e).1) ∨
        (∀ j, (L.localPlan R).emb j ≠ (B.trees.ends R e).2) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hcon
      refine B.added_ends R i j (mem_sdiff.mpr ⟨?_,?_⟩)
      · rw [hi, hj, B.trees.ends_mk R e]; exact e.property
      · rw [hi, hj, B.trees.ends_mk R e]; exact he
    rcases hcase with h | h
    · exact disjoint_left.mp hacc (mem_insert_self _ _) (removed_kid R _ h)
    · exact disjoint_left.mp hacc (mem_insert_of_mem (mem_singleton_self _))
        (removed_kid R _ h)
  unfold Adjacency.bundle
  exact ite_eq_right_iff.mpr fun h => (hnot h).elim

/-- A surviving edge carries the capped pair mass of its two final shores. -/
theorem lift_mass (R : D.Region) {i j : Fin (L.localPlan R).final.card}
    (hij : s(i,j) ∈ (B R).all) (e : ↥(B.trees.tree R))
    (he : e.val = s((L.localPlan R).emb i, (L.localPlan R).emb j)) :
    min 1 (∑ f ∈ (B.trees.adj R e).bundle L, x f) = (L.localPlan R).cap s(i,j) := by
  have hne : i ≠ j := by
    intro h
    have hF := (B R).sub hij
    rw [h] at hF
    exact ((L.localPlan R).mem_F.mp hF).ne rfl
  have hends : ({R.kid (B.trees.ends R e).1, R.kid (B.trees.ends R e).2} : Finset (Piece n)) =
      {(L.localPlan R).U i, (L.localPlan R).U j} ∧
      (betweenEdges (R.kid (B.trees.ends R e).1) (R.kid (B.trees.ends R e).2) =
        betweenEdges ((L.localPlan R).U i) ((L.localPlan R).U j)) := by
    have hout : B.trees.ends R e =
        (s((L.localPlan R).emb i, (L.localPlan R).emb j) : Sym2 _).out := by
      simp only [ChildTrees.ends, he]
    rw [hout]
    rcases out_cases ((L.localPlan R).emb i) ((L.localPlan R).emb j) with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1, h2, (L.localPlan R).kid_emb, (L.localPlan R).kid_emb]; exact ⟨rfl, rfl⟩
    · rw [h1, h2, (L.localPlan R).kid_emb, (L.localPlan R).kid_emb, pair_comm]
      exact ⟨rfl, Bands.Region.swap_between _ _⟩
  have hacc : (B.trees.adj R e).accept L := by
    unfold Adjacency.accept Adjacency.endpoints
    simp only [ChildTrees.adj]
    rw [hends.1]
    refine disjoint_left.mpr fun U hU hr => ?_
    rcases mem_insert.mp hU with h | h
    · exact L.final_not_removed (h ▸ (L.localPlan R).U_mem i) hr
    · exact L.final_not_removed ((mem_singleton.mp h) ▸ (L.localPlan R).U_mem j) hr
  have hbundle : (B.trees.adj R e).bundle L =
      betweenEdges ((L.localPlan R).U i) ((L.localPlan R).U j) := by
    unfold Adjacency.bundle
    rw [ite_eq_left_iff.mpr fun h => (h hacc).elim]
    simp only [Adjacency.labels, ChildTrees.adj]
    exact hends.2
  rw [hbundle, sum_betweenEdges x (R.children_disjoint
    ((L.localPlan R).final_sub ((L.localPlan R).U_mem i))
    ((L.localPlan R).final_sub ((L.localPlan R).U_mem j))
    (fun h => hne ((L.localPlan R).U_inj h)))]
  rfl

/-- The path term of each region: one unit per added edge, and one minus the
capped pair mass per surviving edge. -/
theorem region_sum (R : D.Region) :
    ∑ e : ↥(B.trees.tree R), (1 - min 1 (∑ f ∈ (B.trees.adj R e).bundle L, x f)) =
      (L.localPlan R).attachmentCount + ∑ e ∈ (B R).all, (1 - (L.localPlan R).cap e) := by
  let g : Label R.children.card → ℝ := fun e =>
    if he : e ∈ B.trees.tree R then
      1 - min 1 (∑ f ∈ (B.trees.adj R ⟨e,he⟩).bundle L, x f) else 0
  have hg : ∑ e : ↥(B.trees.tree R), (1 - min 1 (∑ f ∈ (B.trees.adj R e).bundle L, x f)) =
      ∑ e ∈ B.trees.tree R, g e := by
    rw [← Finset.sum_coe_sort (B.trees.tree R) g]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [g, dite_eq_left e.property]
  rw [hg, ← Finset.sum_sdiff (B.lift_sub R)]
  congr 1
  · rw [← B.added_card R]
    have h1 : ∀ e ∈ B.trees.tree R \ (B R).lift, g e = 1 := by
      intro e he
      have heT := (mem_sdiff.mp he).1
      simp only [g, dite_eq_left heT]
      rw [B.added_bundle R ⟨e,heT⟩ (mem_sdiff.mp he).2, Finset.sum_empty,
        min_eq_right zero_le_one]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · unfold Region.Schedule.BlockTrees.lift relabel
    rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective (L.localPlan R).emb_inj h)]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hT : Sym2.map (L.localPlan R).emb s(i,j) ∈ B.trees.tree R :=
        B.lift_sub R (mem_image.mpr ⟨_,he,rfl⟩)
      simp only [g, dite_eq_left hT]
      rw [B.lift_mass R he ⟨_,hT⟩ (Sym2.map_mk _ _ _)]

/-- The ledger identity of the §6 plan for the prescribed children trees. -/
theorem path_eq (hc : IsMetric c) {K : Finset (Label n)} (hK : IsKruskal (-c) K) :
    (B.prescription.links L hc hK).path =
      ∑ R : D.Region, R.price * ((L.localPlan R).attachmentCount +
        ∑ e ∈ (B R).all, (1 - (L.localPlan R).cap e)) := by
  rw [prescription, ChildTrees.path_eq]
  exact Finset.sum_congr rfl fun R _ => by rw [B.region_sum R]

end Blocks
end Reservations.Grid
