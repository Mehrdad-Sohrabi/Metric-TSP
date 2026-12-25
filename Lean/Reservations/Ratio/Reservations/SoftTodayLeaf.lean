import Reservations.PathTwoOwners
import Reservations.PathTwoSides
import Reservations.PathConfinement

/-!
# A retained string ending at a lone marked terminal

Delete a degree-two ordinary vertex and look at the tree side of an
adjacent marked terminal. If it is the only terminal there, every other
neighbor of the ordinary vertex must be on the opposite side. Otherwise
a separating chord cuts off a component with exactly one vertex of
degree three and two boundary edges, contradicting parity.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical SimpleGraph RecursiveTSP.Price.Exposure
set_option maxHeartbeats 3000000
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    {J : Finset V} {u w p t : V}

theorem single_exit (b : Biconnected G J) (hu : u ∈ J) (hw : w ∈ J) (ne : u ≠ w)
    (hp : p ∈ (J.erase u).erase w) (ht : t ∈ (J.erase u).erase w)
    (dis : ¬ (remaining G ((J.erase u).erase w)).Reachable p t)
    (deg : (J.filter (G.Adj u)).card = 2) :
    ((cluster G ((J.erase u).erase w) p).filter (G.Adj · u)).card = 1 := by
  set L := (J.erase u).erase w
  have sub : L ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨a,ha,au,pa⟩ := b.touch hu hw ne hp
  obtain ⟨z,hz,zu,tz⟩ := b.touch hu hw ne ht
  have az : a ≠ z := fun h => dis (pa.trans (h.symm ▸ tz.symm))
  have e : J.filter (G.Adj u) = {a,z} := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_filter.mpr ⟨sub ha,au⟩
      rw [mem_singleton.mp hv]
      exact mem_filter.mpr ⟨sub hz,zu⟩
    rw [deg,card_pair az]
  apply card_eq_one.mpr
  refine ⟨a,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
    ⟨mem_cluster.mpr ⟨ha,pa⟩,au.symm⟩,?_⟩⟩
  intro v hv
  obtain ⟨vh,vu⟩ := mem_filter.mp hv
  have vm : v ∈ J.filter (G.Adj u) := mem_filter.mpr ⟨sub (mem_cluster.mp vh).1,vu.symm⟩
  rw [e,mem_insert,mem_singleton] at vm
  exact vm.resolve_right fun he => dis ((mem_cluster.mp vh).2.trans (he.symm ▸ tz.symm))

theorem Interior.marked_leaf_test (a : Interior G H J u p t)
    (b : Biconnected G J) (hc : connectedOn H J) (sub : H ≤ G)
    (mark : (usable G J p).card = 3)
    (alone : ∀ v ∈ J.erase u, (remaining H (J.erase u)).Reachable p v → v ≠ p →
      (usable G J v).card = 2) : Testable G H J u p t := by
  intro w hw adj wp
  have hw' : w ∈ J.erase u := mem_erase.mpr ⟨adj.ne.symm,hw⟩
  by_contra tw
  have pw := (a.either hc hw').resolve_right tw
  have wt : w ≠ t := fun e => tw (e ▸ Reachable.refl _)
  let L := (J.erase u).erase w
  let K := core G J
  let S := cluster K L p
  have small : L ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  have hp : p ∈ L := mem_erase.mpr ⟨wp.symm,a.flip.right.1⟩
  have ht : t ∈ L := mem_erase.mpr ⟨wt.symm,a.right.1⟩
  have apart : ¬ (remaining G L).Reachable p t := by
    apply chord_separates b a.inside a.full hw adj
    simp [a.full,wp,wt]
  have dis : ¬ (remaining K L).Reachable p t := fun r => apart (r.mono (remaining_le core_le _))
  have inJ : S ⊆ J := fun _ h => small (mem_cluster.mp h).1
  have reaches (v) (hv : v ∈ S) : (remaining H (J.erase u)).Reachable p v := by
    refine (a.either hc (mem_erase.mp (mem_cluster.mp hv).1).2).resolve_right ?_
    intro tv
    have step := propagate_reachable tv (fun z =>
        (remaining H (J.erase u)).Reachable t z ∧ (remaining G L).Reachable t z)
      ⟨Reachable.refl _,Reachable.refl _⟩ (by
        rintro i j ⟨ti,ti'⟩ he
        have tj := ti.trans he.reachable
        have hi : i ≠ w := fun eq => tw (eq ▸ ti)
        have hj : j ≠ w := fun eq => tw (eq ▸ tj)
        exact ⟨tj,ti'.trans (Adj.reachable (show (remaining G L).Adj i j from
          ⟨sub he.1,mem_erase.mpr ⟨hi,he.2.1⟩,mem_erase.mpr ⟨hj,he.2.2⟩⟩))⟩)
    exact apart (((mem_cluster.mp hv).2.mono (remaining_le core_le _)).trans step.2.symm)
  have degree (v) : J.filter (K.Adj v) = usable G J v := by
    ext i
    rw [mem_filter,mem_usable]
    rfl
  have du : (J.filter (K.Adj u)).card = 2 := by rw [degree,a.full,card_pair a.different]
  have dw : (J.filter (K.Adj w)).card = 2 := by rw [degree,alone _ hw' pw wp]
  have one := single_exit b.core_biconnected a.inside hw adj.ne hp ht dis du
  have two : (S.filter (K.Adj · w)).card = 1 := by
    unfold S L at *
    rw [erase_right_comm] at hp ht dis ⊢
    exact single_exit b.core_biconnected hw a.inside adj.ne.symm hp ht dis dw
  have par := side_parity (T:={p}) (G:=K) inJ a.inside hw
    (fun h => (mem_erase.mp (mem_erase.mp (mem_cluster.mp h).1).2).1 rfl)
    (fun h => (mem_erase.mp (mem_cluster.mp h).1).1 rfl) adj.ne
    (by
      intro v hv z hz edge
      by_cases hu : z = u
      · exact .inr (.inl hu)
      by_cases hw : z = w
      · exact .inr (.inr hw)
      have hz' : z ∈ L := mem_erase.mpr ⟨hw,mem_erase.mpr ⟨hu,hz⟩⟩
      exact .inl (mem_cluster.mpr ⟨hz',(mem_cluster.mp hv).2.trans
        (Adj.reachable (show (remaining K L).Adj v z from ⟨edge,(mem_cluster.mp hv).1,hz'⟩))⟩))
    one (by
      intro v hv
      rw [degree,mem_singleton]
      exact ⟨alone v (mem_erase.mp (mem_cluster.mp hv).1).2 (reaches _ hv),fun eq => eq.symm ▸ mark⟩)
  have only : S.filter (· ∈ ({p} : Finset V)) = {p} :=
    eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨cluster_self K hp,mem_singleton_self _⟩,
      fun _ h => mem_singleton.mp (mem_filter.mp h).2⟩
  rw [only,card_singleton,two] at par
  norm_num at par

end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Interior.marked_leaf_test
