import CloudFlexWiring
import CloudJointTables
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The physical scan in any supplied child numbering

Child numbers in a binary instance may permute the abstract child set.
Transporting the labels, the stages and the tie index through this
permutation gives the same scan. No oracle for the abstract numbering
is needed.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic SimpleGraph
open scoped Classical
set_option maxHeartbeats 660000

variable {m : ℕ} (σ : Equiv.Perm (Fin m)) (F : Labels m) (C : Finset (Labels m))

def encoded (F : Labels m) := univ.filter fun e => Sym2.map σ e ∈ F

theorem mem_encoded (e : Label m) :
    e ∈ encoded σ F ↔ Sym2.map σ e ∈ F :=
  mem_filter.trans (and_iff_right (mem_univ e))

theorem encoded_edge (i j : Fin m) :
    s(i,j) ∈ encoded σ F ↔ s(σ i,σ j) ∈ F := mem_encoded σ F _

theorem encoded_inj : Function.Injective (encoded σ) := by
  intro A B he
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [← encoded_edge σ A,← encoded_edge σ B,he]

theorem encoded_wf (hf : F ⊆ TSPGap.edgeFinset m) :
    encoded σ F ⊆ TSPGap.edgeFinset m := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have hn : σ i ≠ σ j := by simpa [TSPGap.edgeFinset] using hf ((encoded_edge σ F i j).mp he)
    have hij : i ≠ j := fun h => hn (congrArg σ h)
    simpa [TSPGap.edgeFinset] using hij

def ordinal (e : Label m) := Scan.number (Sym2.map σ.symm e)

theorem ordinal_inj : Function.Injective (ordinal σ) := by
  intro a b h
  have he : Sym2.map σ.symm a = Sym2.map σ.symm b := Scan.number_inj h
  have inv (e : Label m) : Sym2.map σ (Sym2.map σ.symm e) = e := by
    induction e using Sym2.ind
    simp
  rw [← inv a,← inv b,he]

theorem key_eq (e : Label m) :
    Scan.chainKey (C.image (encoded σ)) Scan.number e =
      Scan.chainKey C (ordinal σ) (Sym2.map σ e) := by
  have mask : (C.image (encoded σ)).filter (fun A => e ∉ A) =
      (C.filter (fun A => Sym2.map σ e ∉ A)).image (encoded σ) := by
    ext A
    constructor
    · intro h
      obtain ⟨ha,he⟩ := mem_filter.mp h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hb,fun hh => he ((mem_encoded σ B e).mpr hh)⟩,rfl⟩
    · intro h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_image_of_mem _ hb,fun hh => he ((mem_encoded σ B e).mp hh)⟩
  have inv : Sym2.map σ.symm (Sym2.map σ e) = e := by
    induction e using Sym2.ind
    simp
  rw [Scan.chainKey,Scan.chainKey,mask,card_image_of_injective _ (encoded_inj σ),ordinal,inv]

theorem prior_eq (e : Label m) :
    Scan.prior (Scan.chainKey (C.image (encoded σ)) Scan.number) (encoded σ F) e =
      encoded σ (Scan.prior (Scan.chainKey C (ordinal σ)) F (Sym2.map σ e)) := by
  ext f
  rw [Scan.prior,mem_filter,mem_encoded,mem_encoded,Scan.prior,mem_filter,
    key_eq σ C f,key_eq σ C e]

theorem encoded_reaches (u v : Fin m) :
    (edgeGraph (encoded σ F)).Reachable u v ↔ (edgeGraph F).Reachable (σ u) (σ v) := by
  have hg : edgeGraph (encoded σ F) = (edgeGraph F).comap σ := by
    ext i j
    simp only [comap_adj,edgeGraph_adj,encoded_edge,ne_eq,EmbeddingLike.apply_eq_iff_eq]
  rw [hg]
  exact (Iso.reachable_iff (φ:=Iso.comap σ (edgeGraph F)) (u:=u) (v:=v)).symm

theorem build_eq :
    Scan.build (C.image (encoded σ)) (encoded σ F) =
      encoded σ (chosen (ordinal σ) C F) := by
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Scan.build,chosen,Scan.select,mem_encoded,mem_filter,prior_eq,
      Bool.not_eq_true',← Bool.not_eq_true,Scan.correct]
    exact and_congr_right fun _ => not_congr (encoded_reaches σ _ i j)

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.build_eq
