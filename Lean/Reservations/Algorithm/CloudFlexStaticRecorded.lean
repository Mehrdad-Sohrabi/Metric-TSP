import CloudFlexStaticRows
import CloudJointSheetsTable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A single public input for all scheduled bridge comparisons -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Flex.Measure SmallCut Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1550000
set_option maxRecDepth 11000

abbrev Submission := (Archive × List Raw) × Rows
def bundle (f : Submission) : Program := ((f.1.1.1,f.2),rows f.1.1 f.1.2)

noncomputable section
open scoped Classical
variable {n m : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {M : Multiset (Label m)} {g : Rows} {v : Vectors} {t : List Raw} {a : List Source}
  {cs xs : List ℚ} {K : Cells} {B : List Cluster} {Q : City} {S : Finset (Fin L.m)}

theorem copies_of_map
    (h : (g.map (fun e => s(e.1,e.2)) : Multiset (Sym2 ℕ)) = M.map (Sym2.map Fin.val)) :
    Copies M g := by
  induction g generalizing M with
  | nil =>
    have len := congrArg Multiset.card h
    have zero : M = 0 := Multiset.card_eq_zero.mp (by simpa using len.symm)
    rw [zero]
    exact .nil
  | cons p g ih =>
    change s(p.1,p.2) ::ₘ (↑(g.map fun e => s(e.1,e.2))) = M.map (Sym2.map Fin.val) at h
    have present : s(p.1,p.2) ∈ M.map (Sym2.map Fin.val) := h ▸ Multiset.mem_cons_self _ _
    obtain ⟨e,he,eq⟩ := Multiset.mem_map.mp present
    obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Multiset.map_cons,eq,Multiset.cons_inj_right] at h
    exact Copies.add (label_names eq.symm) (ih h)

theorem bundle_spec (ord : Ordered L)
    (hb : Clusters d B) (hc : edgeVec (n+1) cs = c) (hs : edgeVec (n+1) xs = x)
    (hk : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ L.removals)
    (records : ∃ f : Fin t.length ≃ Fin L.m, ∀ j, Entry W (f j) (t.get j))
    (tree : (g.map (fun e => s(e.1,e.2)) : Multiset (Sym2 ℕ)) = T.val.map (Sym2.map Fin.val))
    : Good W (bundle ((((n+1,cs,xs),K,B),t),g)) :=
  ⟨rfl,hc,hs,copies_of_map tree,rows_spec ord hb hc hs hk records⟩

end

abbrev submissionCode := encPair rawInputs linksCode

section
attribute [local irreducible] encPair encList encNat encRat encBool encUnary rows

theorem bundle_poly : ComputableInPolyTime bundle submissionCode programCode := by
  have r := fst rawInputs linksCode
  exact (r.fst'.fst'.prod (snd rawInputs linksCode)).prod (rows_poly.comp r)

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.bundle_spec
#print axioms Reservations.Paper.Cable.OldRows.bundle_poly

