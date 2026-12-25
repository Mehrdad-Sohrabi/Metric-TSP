import CloudCoverNumber
import CloudKeepVirtual
import CloudKeepMinimum
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The list of paid directions, in the order in which their
routes were supplied. Direction identifiers are assigned after
concatenating these records and the free ones. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Bands Grid Cover Twins
open SmallCut Flex MetricTSP
set_option maxHeartbeats 1600000
set_option maxRecDepth 8100

def paidChannel (n r : ℕ) (K : Flex.Cells) (cs : List ℚ) (q : Route) : Cell × Cell :=
  (readHead n r K q (endpoint n cs q),q.1.2)

def paidChannels (n r : ℕ) (K : Flex.Cells) (cs : List ℚ) (U : List Route) :=
  U.map (paidChannel n r K cs)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
    {r : Fin n} {K : Flex.Cells} {cs : List ℚ}
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {U : List Route}
local notation "H" => chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C por
local notation "R" => Ret d hn keep htop hsingle

theorem paid_list (hT : IsKruskal (-c) T)
    (hk : ListsFamily R K) (hu : Routed hn C por r U)
    (hc : edgeVec n cs = c) (tie : FirstMinimum d) :
    ∃ f : Rows C → Cell × Cell, Lists (paidChannels n r.val K cs U) f ∧
      ∀ i, members n (f i).1 = (((H hT r) (Fin.castAdd _ i.1)).head i.2).val ∧
        members n (f i).2 = ((H hT r) (Fin.castAdd _ i.1)).side (!i.2) := by
  obtain ⟨I,q,nd,ha,rfl,hq⟩ := hu
  let f := fun i => paidChannel n r.val K cs (q i)
  refine ⟨f,?_,fun i => ?_⟩
  · have hp : I.Perm (univ : Finset (Rows C)).toList := by
      rw [List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)]
      intro i
      rw [← List.mem_toFinset,ha,mem_toList]
    rw [paidChannels,List.map_map]
    exact hp.map _
  rw [chainHeads_paid]
  refine ⟨readHead_spec hk (hq i) ((hq i).endpoint_eq hc tie),?_⟩
  rw [chainPaid_side]
  exact (hq i).opposite

def joinRows {l k : ℕ} (f : Dir (Fin l) → Cell × Cell)
    (g : Dir (Fin k) → Cell × Cell) (t : Dir (Fin (l+k))) : Cell × Cell :=
  Fin.addCases (fun j => f (j,t.2)) (fun j => g (j,t.2)) t.1

theorem join_list {l k : ℕ} {f : Dir (Fin l) → Cell × Cell}
    {g : Dir (Fin k) → Cell × Cell} {A B : Sides} (hf : Lists A f) (hg : Lists B g) :
    Lists (A ++ B) (joinRows f g) := by
  let e : Dir (Fin l) ⊕ Dir (Fin k) ≃ Dir (Fin (l+k)) :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool))
  have enum : Lists (univ : Finset (Dir (Fin (l+k)))).toList e := by
    apply lists_of_nodup (Finset.nodup_toList _) e.injective
    intro t
    exact iff_of_true (by simp) (e.surjective t)
  have he : (fun i => joinRows f g (e i)) = Sum.elim f g := by
    funext i
    rcases i with ⟨j,b⟩|⟨j,b⟩
    · change joinRows f g (Fin.castAdd k j,b) = _
      simp [joinRows]
    · change joinRows f g (Fin.natAdd l j,b) = _
      simp [joinRows]
  have hp := enum.map (joinRows f g)
  rw [he] at hp
  unfold Lists at hp ⊢
  have hs : Lists (A ++ B) (Sum.elim f g) := sum_lists hf hg
  unfold Lists at hs
  exact hs.trans hp.symm

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.paid_list
#print axioms Reservations.Paper.DirectedLP.join_list
