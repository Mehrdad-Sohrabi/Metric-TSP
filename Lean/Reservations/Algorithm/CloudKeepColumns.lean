import CloudKeepGeometry
import CloudKeepProposals
import CloudKeepArmUnique
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The computed supplementary menu contains every column used to pay
for a pool wall. A repeated mathematical witness may use the same column. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Flex SmallCut Finset Laminar Bands TSPGap Grid Classical Purchase Purchase.Offer RecursiveTSP Cover Twins
open Purchase.Offer.Diagram
set_option maxHeartbeats 250000
set_option maxRecDepth 9400

theorem lists_get {α : Type} (W : List α) : Lists W (fun i => W.get i) := by
  have h : Lists (List.finRange W.length) id := by
    apply lists_of_nodup (List.nodup_finRange _) Function.injective_id
    intro i
    exact iff_of_true (List.mem_finRange i) ⟨i,rfl⟩
  have q := h.map W.get
  rw [← List.ofFn_eq_map,List.ofFn_get] at q
  exact q

variable {n : ℕ} {U : Sides} {V K : Flex.Cells} {R : List Flex.Record}
  {c x : Vec n} {d : Bands c x} {C : ChildTrees d} {T : Finset (Label n)}
  (hn : 0 < n) (hc : IsMetric c) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
  {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable {heads : Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T)) → Heads (Ret d hn keep htop hsingle)} (hs : HeadSpec hn C heads)
    {a : Dir (Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))) ≃ Fin U.length}
    {por : Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T)) → Label n → ℝ} {r : Fin n} {amount : Piece n → ℝ}

theorem displays_read (hk : ListsFamily (Ret d hn keep htop hsingle) K) (hd : Channels heads U a)
    {w : Blueprint} {X : Placed (headDiag hn C hc hn2 hT root hs)}
    (h : Displays hk (fun j => (a j).val) w X) :
    Blueprint.Reads U (fun j => (a j).val) (nodeNumbers hk).id w X := by
  refine ⟨h.header,h.dirs,h.side,?_⟩
  intro b i
  let t := X.wall.dir b
  change i.val ∈ (U.getD (a t).val ([],[])).2 ↔
    i.castSucc ∈ Family.lift ((heads t.1).side (!t.2))
  rw [lift_city,← mem_members,(hd t).2]

variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {K₀ : Finset (Label n)}
  {hK : IsKruskal (-c) K₀}
  {F : PrimaryFlow (offer root heads (fullLabels d C (T:=T))) x c
    ((C.fullPrescription T).links L hc hK).s}

theorem columns_spec (hk : ListsFamily (Ret d hn keep htop hsingle) K) (hd : Channels heads U a)
    (hv : Backs heads (U:=U) a V) (hr : Flex.Records (T:=T) hn C por r amount R)
    (cheap : ∀ l, 0 < F.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root F) :
    ∃ A : Type, ∃ _ : Fintype A, ∃ Y : A → Placed (headDiag hn C hc hn2 hT root hs),
      Proposals Y (fun i => (a i).val) (nodeNumbers hk).id (enumerate ((n,K),U,V) R) ∧
      ∀ j, ∃ b, (Y b).wall = poolSpsWith hn2 hT hs cheap walls j := by
  let W := patterns n K U V R
  choose X hX using fun j : Fin W.length =>
    placement_sound hn hc hn2 hT root hs hk hd hv hr (W.get_mem j)
  have good := fun j => displays_read hn hc hn2 hT root hs hk hd (hX j)
  obtain ⟨A,inst,Y,listed,_⟩ := arms_spec (lists_get W) good
  refine ⟨A,inst,Y,listed,?_⟩
  obtain ⟨S,hS,all⟩ := listed
  rintro ⟨t,k,l⟩
  obtain ⟨w,hw,Z,hZ,hwall⟩ :=
    placement_complete hn hc hn2 hT root hs hk hd hv hr cheap (walls t) k l
  have wz := displays_read hn hc hn2 hT root hs hk hd hZ
  have hm : Z.proposal (fun i => (a i).val) (nodeNumbers hk).id w.2.1.2 ∈ arms n U W :=
    List.mem_flatMap.mpr ⟨w,hw,wz.present⟩
  unfold Lists at all
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (all.mem_iff.mp hm)
  have inject : Function.Injective (fun i => (a i).val) :=
    fun _ _ e => a.injective (Fin.ext e)
  exact ⟨j,(placed_wall_eq (hS j) (wz.side true) inject hj).trans hwall⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.columns_spec
