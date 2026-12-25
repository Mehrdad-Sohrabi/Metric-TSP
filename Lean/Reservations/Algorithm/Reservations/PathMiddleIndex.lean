import Reservations.PathPlayedPrice
import Reservations.PathMiddleSelection

/-!
# Lemma 6.3, the actual middle-link indices in the covering tree

Precisely those pre-exchange prescriptions with two ordinary endpoints
are retained and marked here. The index remains unchanged on adding the
free links to the list of paid adjacencies.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Search
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} (B : Blocks L) (C : ChildTrees d) (K : Labels n)

def ChildTrees.paidIndex : C.Edge ↪ Fin (C.fullPrescription K).count :=
  (Fintype.equivFin C.Edge).toEmbedding.trans (Fin.castAddEmb (zeroEdges c K).card)

theorem Prescription.addFree_paid (a : Prescription d) (i : Fin a.count) :
    (a.withFree (zeroEdges c K) (zeroEdges_zero c K)).link (Fin.castAdd (zeroEdges c K).card i) =
      a.link i := by
  simp only [withFree,Fin.addCases_left]

theorem ChildTrees.paid_link (σ : C.Edge) :
    (C.fullPrescription K).link (C.paidIndex K σ) = .paid (C.adj σ.1 σ.2) := by
  refine (C.prescription.addFree_paid K ((Fintype.equivFin C.Edge) σ)).trans ?_
  exact congrArg (fun τ : C.Edge => Link.paid (C.adj τ.1 τ.2)) ((Fintype.equivFin C.Edge).symm_apply_apply σ)

namespace Blocks

def middleEdges (R) := (L.localPlan R).blocks.blocks.biUnion (B R).locked
abbrev Middle := Σ R, ↥(B.middleEdges R)

theorem middle_sub (R) : B.middleEdges R ⊆ (B.optimized R).all := by
  intro e he
  obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
  exact (B.optimized R).fixed_sub ((B.optimized R).fixed_partial hj (B.preserves R hj h))

theorem middle_fixed (R) : B.middleEdges R ⊆ (B R).fixed := by
  intro e he
  obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
  exact (B R).fixed_partial hj (mem_inter.mp h).1

theorem middle_disjoint (R) : (↑(L.localPlan R).blocks.blocks : Set _).PairwiseDisjoint
    (B R).locked := fun _ hj _ hk hne =>
  ((B R).fixed_disjoint hj hk hne).mono inter_subset_left inter_subset_left

variable {C} (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R)

def asChild (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R) (R : d.Region)
    (e : ↥(B.middleEdges R)) : ↥(C.tree R) :=
  ⟨Sym2.map (L.localPlan R).emb e.val,sub R (mem_image.mpr ⟨_,B.middle_sub R e.property,rfl⟩)⟩

def childMiddle (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R) : B.Middle ↪ C.Edge where
  toFun σ := ⟨σ.1,B.asChild sub σ.1 σ.2⟩
  inj' := by
    rintro ⟨R,e⟩ ⟨S,f⟩ h
    have he : R = S := congrArg Sigma.fst h
    subst S
    have hf : B.asChild sub R e = B.asChild sub R f :=
      eq_of_heq (Sigma.mk.inj h).2
    have hv : e = f := Subtype.ext
      (Sym2.map.injective (L.localPlan R).emb_inj (congrArg Subtype.val hf))
    rw [hv]

def middleIndex (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R) :=
  (B.childMiddle sub).trans (C.paidIndex K)

def middleSet (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R) :=
  univ.map (B.middleIndex K sub)

theorem ordinary_link (R) (e : ↥(B.middleEdges R)) :
    (C.fullPrescription K).link (B.middleIndex K sub ⟨R,e⟩) =
      .paid (C.adj R (B.asChild sub R e)) :=
  C.paid_link K (B.childMiddle sub ⟨R,e⟩)

theorem labels_eq (R) (e : ↥(B.middleEdges R)) :
    (C.adj R (B.asChild sub R e)).labels = labels (L.localPlan R).U e.val := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ i j =>
    change betweenEdges (R.kid (s((L.localPlan R).emb i,(L.localPlan R).emb j) : Sym2 _).out.1)
        (R.kid (s((L.localPlan R).emb i,(L.localPlan R).emb j) : Sym2 _).out.2) =
        betweenEdges ((L.localPlan R).U i) ((L.localPlan R).U j)
    rcases out_cases ((L.localPlan R).emb i) ((L.localPlan R).emb j) with
      ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂,(L.localPlan R).kid_emb,(L.localPlan R).kid_emb]
    rw [h₁,h₂,(L.localPlan R).kid_emb,(L.localPlan R).kid_emb]
    exact Bands.Region.swap_between _ _

end Blocks
end Reservations.Grid
