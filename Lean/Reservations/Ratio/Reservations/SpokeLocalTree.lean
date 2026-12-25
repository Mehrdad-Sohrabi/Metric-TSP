import Reservations.SpokePrefixMargin
import Reservations.RealizedCells

/-!
# Low tree after deleting an entire contact child

We may prescribe an arbitrary acyclic set of labels below the lower
endpoint of the window. This permits all old labels cheaper than the
current level to survive the change. At every higher cut the new labels
span all the low components, so their count dominates the internal LP
mass on the smaller piece.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 1600000
variable {n : ℕ} {c x : Vec n} {l t r : ℝ} {A J K : Piece n} {B : Labels n}

theorem rank_inside (hx : x ∈ subtourLP n)
    (hne : J.Nonempty) (hproper : J ≠ univ)
    {F : Labels n} (sub : F ⊆ insideEdges J) (hac : (edgeGraph F).IsAcyclic) :
    ∑ e ∈ withinCells F, x e ≤ (F.card : ℝ) := by
  obtain ⟨a,ha⟩ := hne
  let R := (edgeGraph F).connectedComponentMk a
  have har : a ∈ compVerts R := mem_compVerts.mpr rfl
  have p : compVerts R ⊆ J := by
    intro b hb
    obtain ⟨q⟩ : (edgeGraph F).Reachable a b :=
      SimpleGraph.ConnectedComponent.exact (mem_compVerts.mp hb).symm
    suffices key : ∀ {u v} (p : (edgeGraph F).Walk u v), u ∈ J → v ∈ J from key q ha
    intro u v p
    induction p with
    | nil => exact id
    | @cons u v z h q ih =>
      exact fun _ => ih ((mem_insideEdges.mp (sub (edgeGraph_adj.mp h).1)).2 v (Sym2.mem_mk_right u v))
  have hr : compVerts R ≠ univ := fun he => hproper
    (Subset.antisymm (subset_univ _) (by rwa [he] at p))
  have h₁ : 2 ≤ cellCharge x a (compVerts R) := by
    rw [cellCharge, ite_eq_left har, sub_zero]
    exact hx.2.2 _ ⟨a,har⟩ hr
  have h₂ := h₁.trans (single_le_sum (f := fun C : (edgeGraph F).ConnectedComponent =>
      cellCharge x a (compVerts C))
    (fun C _ => cellCharge_nonneg hx a (compVerts_nonempty C)) (mem_univ R))
  have h₃ := congrArg (Nat.cast : ℕ → ℝ)
    (card_add_numComp_of_isAcyclic (sub.trans (insideEdges_subset _)) hac)
  rw [Nat.cast_add] at h₃
  linarith only [h₂,h₃,sum_cellCharge hx a F]

/-- Every edge of the low LP set lies in a component of its spanning
forest, even when there are isolated vertices. -/
theorem spanning_mass (hx : x ∈ subtourLP n) (hne : J.Nonempty) (hproper : J ≠ univ)
    {F : Labels n} (sub : F ⊆ insideEdges J) (hac : (edgeGraph F).IsAcyclic)
    (reach : (edgeGraph F).Reachable = (edgeGraph (insideLow c t J)).Reachable) :
    ∑ e ∈ insideLow c t J, x e ≤ (F.card : ℝ) := by
  apply le_trans _ (rank_inside hx hne hproper sub hac)
  apply mass_sub hx
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have hn := (mem_insideEdges.mp (mem_filter.mp he).1).1
    have hne' := mt Sym2.mk_isDiag_iff.mpr hn
    have r : (edgeGraph F).Reachable a b := by
      rw [reach]
      exact (edgeGraph_adj.mpr ⟨he,hne'⟩).reachable
    refine mem_biUnion.mpr ⟨(edgeGraph F).connectedComponentMk a,mem_univ _, ?_⟩
    refine mem_insideEdges.mpr ⟨hn, fun z hz => ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl|rfl
    · exact mem_compVerts.mpr rfl
    · exact mem_compVerts.mpr (SimpleGraph.ConnectedComponent.sound r).symm

/-- A replacement tree spanning every required sublevel, while retaining B. -/
theorem extend_window (hx : x ∈ subtourLP n) (hne : J.Nonempty) (hp : J ≠ univ)
    (hlr : l ≤ r) (hB : B ⊆ insideLow c l J) (hacB : (edgeGraph B).IsAcyclic)
    (join : ∀ a ∈ J, ∀ b ∈ J, (edgeGraph (insideLow c r J)).Reachable a b) :
    ∃ Z : Labels n, B ⊆ Z ∧ Z ⊆ insideLow c r J ∧ (edgeGraph Z).IsAcyclic ∧
      (∀ a ∈ J, ∀ b ∈ J, (edgeGraph Z).Reachable a b) ∧ Z.card + 1 = J.card ∧
      ∀ t, l ≤ t → t ≤ r →
        (∑ e ∈ insideLow c t J, x e) ≤ ((Z.filter (fun e => c e < t)).card : ℝ) := by
  let L := insideLow c r J
  have low_mono {u v : ℝ} (h : u ≤ v) : insideLow c u J ⊆ insideLow c v J :=
    fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans_le h⟩
  have hBL : B ⊆ L := hB.trans (low_mono hlr)
  have hL : L ⊆ insideEdges J := filter_subset _ _
  let lower := fun F : Labels n => ∀ e ∈ F, ∀ f ∈ L, c f ≤ c e → f ∈ F
  let C := L.powerset.filter fun F => B ⊆ F ∧ lower F
  have memC {F} : F ∈ C ↔ F ⊆ L ∧ B ⊆ F ∧ lower F := by
    unfold C
    rw [mem_filter,mem_powerset]
  have sub : ∀ F ∈ insert B C, F ⊆ L := by
    intro F hF
    rcases mem_insert.mp hF with rfl|h
    · exact hBL
    exact (memC.mp h).1
  have chain : ∀ F ∈ insert B C, ∀ G ∈ insert B C, F ⊆ G ∨ G ⊆ F := by
    intro F hF G hG
    rcases mem_insert.mp hF with rfl|hf <;> rcases mem_insert.mp hG with rfl|hg
    · exact .inl Subset.rfl
    · exact .inl (memC.mp hg).2.1
    · exact .inr (memC.mp hf).2.1
    by_cases h : F ⊆ G
    · exact .inl h
    obtain ⟨e,he,hm⟩ := not_subset.mp h
    refine .inr (fun f h' => (memC.mp hf).2.2 e he f ((memC.mp hg).1 h') ?_)
    exact le_of_not_ge fun hle => hm ((memC.mp hg).2.2 f h' e ((memC.mp hf).1 he) hle)
  have edges := hL.trans (insideEdges_subset J)
  obtain ⟨Z,hZ,hac,hr⟩ := exists_acyclic_of_chain (insert B C)
    (fun F hF => (sub _ hF).trans edges) chain
  have hZL : Z ⊆ L := by
    intro e he
    obtain ⟨F,hF,hef⟩ := mem_biUnion.mp (hZ he)
    exact sub F hF hef
  have eqB := hr B (mem_insert_self _ _)
  have numB := numComp_eq_of_reachable_eq eqB
  have forestB := card_add_numComp_of_isAcyclic (hBL.trans edges) hacB
  have forestZ := card_add_numComp_of_isAcyclic (inter_subset_right.trans (hBL.trans edges))
    (hac.anti (edgeGraph_mono inter_subset_left))
  have hBZ : B ⊆ Z := by
    have he : Z ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact inter_eq_right.mp he
  have hJL : (edgeGraph Z).Reachable = (edgeGraph L).Reachable := by
    have h := hr L (mem_insert_of_mem (memC.mpr ⟨Subset.rfl,hBL,fun _ _ _ h _ => h⟩))
    rwa [inter_eq_left.mpr hZL] at h
  have hj : ∀ a ∈ J, ∀ b ∈ J, (edgeGraph Z).Reachable a b :=
    fun a ha b hb => by rw [hJL]; exact join a ha b hb
  refine ⟨Z,hBZ,hZL,hac,hj,card_spanning hne (hZL.trans hL) hj hac,?_⟩
  intro t ht ht'
  have hF : insideLow c t J ∈ C := by
    refine memC.mpr ⟨low_mono ht',hB.trans (low_mono ht),fun e he f hf hle => ?_⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hf).1,hle.trans_lt (mem_filter.mp he).2⟩
  have eq := hr _ (mem_insert_of_mem hF)
  have hzf : Z ∩ insideLow c t J = Z.filter (fun e => c e < t) := by
    ext e
    exact ⟨fun h => mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2⟩,
      fun h => mem_inter.mpr ⟨(mem_filter.mp h).1,mem_filter.mpr
        ⟨hL (hZL (mem_filter.mp h).1),(mem_filter.mp h).2⟩⟩⟩
  rw [← hzf]
  exact spanning_mass hx hne hp (inter_subset_left.trans (hZL.trans hL))
    (hac.anti (edgeGraph_mono inter_subset_left)) eq

end Reservations.Bands.Schedules
