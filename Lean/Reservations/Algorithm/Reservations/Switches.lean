import Reservations.Rewire
import Reservations.AttachmentCost

/-!
# Ordered spoke switches

The two choices can both differ from the original spoke. The endpoints
in the piece and those in its far branch have to be connected at the
time of exchange. These connections may use the original later spokes
and the already exchanged earlier ones.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1600000
variable {n m k : ℕ} {c x : Vec n} {P : Plan n m} {E : Attachments P k}

structure Switches (E : Attachments P k) where
  base : Edges n
  old : Fin k → Label n
  near : Fin k → Label n
  far : Fin k → Label n
  piece : Fin k → Finset (Fin n)
  branch : Fin k → Finset (Fin n)
  start : E.core = base + copies univ old
  local_join : ∀ i, Joined (base + copies (Iio i) E.edge) (E.A i) ∧
    Joined (base + copies (Iio i) E.edge) (E.B i)
  first : ∀ i, near i ∈ cutEdges (E.U i)
  second : ∀ i, far i ∉ cutEdges (E.U i)
  nondiag : ∀ i, ¬(far i).IsDiag
  earlier : ∀ i j, i < j → near i ∉ cutEdges (E.U j) ∧ far i ∉ cutEdges (E.U j)
  ordinary : ∀ i j, near i ∉ cutEdges (P.U j) ∧ far i ∉ cutEdges (P.U j)
  original : ∀ i, Links (piece i) (branch i) (old i)
  red : ∀ i, Links (piece i) (branch i) (near i)
  blue : ∀ i, Links (piece i) (branch i) (far i)
  together : ∀ (F : Fin k → Label n), (∀ j, F j = near j ∨ F j = far j) → ∀ i,
    let M := base + copies univ E.edge + copies (Iio i) F + copies (Ioi i) old
    Joined M (piece i) ∧ Joined M (branch i)

namespace Switches
variable (S : Switches E) {F : Fin k → Label n}

def legal (F : Fin k → Label n) := ∀ i, F i = S.near i ∨ F i = S.far i
def altered (F : Fin k → Label n) := S.base + copies univ F + copies univ E.edge

theorem old_avoids (h : S.legal F) {A : Finset (Fin n)}
    (miss : ∀ e ∈ S.altered F, e ∉ cutEdges A) (i : Fin k) : S.old i ∉ cutEdges A := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro cross
    have mf (j) : F j ∉ cutEdges A :=
      miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr (mem_copies.mpr ⟨j,mem_univ _,rfl⟩)))))
    have mg : ∀ e ∈ S.base + copies univ E.edge + copies (Iio i) F + copies (Ioi i) S.old,
        e ∉ cutEdges A := by
      intro e he
      simp only [Multiset.mem_add,mem_copies] at he
      rcases he with ((hb|⟨j,hj,rfl⟩)|⟨j,_,rfl⟩)|⟨j,hj,rfl⟩
      · exact miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))
      · exact miss _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,hj,rfl⟩)))
      · exact mf j
      exact ih j (mem_Ioi.mp hj)
    have hf : Links (S.piece i) (S.branch i) (F i) :=
      (h i).elim (fun eq => eq.symm ▸ S.red i) (fun eq => eq.symm ▸ S.blue i)
    obtain ⟨p,b⟩ := S.together F h i
    exact mf i (same_cut p b mg (S.original i) hf cross)

theorem preserves (h : S.legal F) : Preserves P.G (S.altered F) := by
  intro A hn e he
  rw [E.base,S.start] at he
  simp only [Multiset.mem_add] at he
  rcases he with (hb|hf)|ha
  · exact hn _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))
  · obtain ⟨i,_,rfl⟩ := mem_copies.mp hf
    exact S.old_avoids h hn i
  exact hn _ (Multiset.mem_add.mpr (.inr ha))

theorem no_loop (h : S.legal F) : ∀ e ∈ S.altered F, ¬e.IsDiag := by
  intro e he
  simp only [altered,Multiset.mem_add] at he
  rcases he with (hb|hf)|ha
  · exact E.loopless _ (by rw [S.start]; exact Multiset.mem_add.mpr (.inl hb))
  · obtain ⟨i,_,rfl⟩ := mem_copies.mp hf
    rcases h i with hi|hi
    · rw [hi]
      exact (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (S.first i))).2
    rw [hi]
    exact S.nondiag i
  obtain ⟨i,_,rfl⟩ := mem_copies.mp ha
  exact E.reserved i

def shifted (h : S.legal F) := P.rewire (S.altered F) (S.preserves h) (S.no_loop h)

def tests (h : S.legal F) : Attachments (S.shifted h) k :=
  { E with
    core := S.base + copies univ F
    base := rfl
    joined := fun i => by
      have r : Preserves (S.base + copies (Iio i) E.edge)
          (S.base + copies univ F + copies (Iio i) E.edge) :=
        Preserves.add (fun _ hn e he => hn e (Multiset.mem_add.mpr (.inl he))) _
      exact ⟨r.joined (S.local_join i).1,r.joined (S.local_join i).2⟩ }

end Switches
end Reservations.Incidence.Plan.Attachments
