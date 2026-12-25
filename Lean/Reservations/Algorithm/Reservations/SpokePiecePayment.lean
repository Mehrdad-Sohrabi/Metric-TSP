import Reservations.SpokeContactBounds
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Paying for a physical piece without a good contact
The proof allows an arbitrary subset of the selected incidences. In
particular, each cutoff can use its own subforest without changing
the assignment of weights to the final children.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP Column Grid Spokes.PieceBudget
set_option maxHeartbeats 2800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
    (q : Schedule R R.children)

theorem loss_le_demand (hx : x ∈ subtourLP n) (S : Setting n x) (sub : S.K ⊆ q.final)
    (low : ∀ v ∈ S.K, ∀ w ∈ S.K, S.low v w → R.graph.Adj v w)
    {v : Piece n} (hv : v ∈ S.K) : q.loss v ≤ S.demand v := by
  let B := (S.K.erase v).filter (S.low v)
  have hs : B ⊆ q.final.filter (R.graph.Adj v) := by
    intro w hw
    have h := (mem_erase.mp (mem_filter.mp hw).1).2
    exact mem_filter.mpr ⟨sub h,low v hv w h (mem_filter.mp hw).2⟩
  have paid := sum_le_sum_of_subset_of_nonneg (f := fun w => pairSum x v w)
    hs (fun w _ _ => pairSum_nonneg hx.1 _ _)
  have capacity : (∑ w ∈ S.K.erase v, pairSum x v w) ≤
      ∑ w ∈ B, pairSum x v w + S.inner v := by
    unfold B
    rw [sum_filter]
    unfold Setting.inner
    rw [← sum_add_distrib]
    refine sum_le_sum fun w hw => ?_
    split
    · exact le_add_of_nonneg_right (S.high_nn _ _)
    · rename_i hn
      rw [zero_add,S.only_high _ hv w (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm hn]
  unfold loss Setting.demand
  linarith only [paid,capacity,S.cut_one hv]
end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules Spokes.PieceBudget
set_option maxHeartbeats 3600000
set_option maxRecDepth 8100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {rx : RationalData x} {j : ℤ}

def incidenceWeight (L : D.Schedules hx) (z : Fin L.m × Piece (n+1)) : ℝ :=
  weight L z.1 z.2

structure LocalPiece (L : D.Schedules hx) (rx : RationalData x) (j : ℤ)
    (J : Finset (Fin L.m × Piece (n+1))) (S : Setting (n+1) x) : Prop where
  actual : J ⊆ (contacts L rx j).contacts
  contains : ∀ a ∈ J, a.2 ∈ S.K
  final : ∀ a ∈ J, S.K ⊆ (L.localPlan (L.site a.1)).final
  low : ∀ a ∈ J, ∀ v ∈ S.K, ∀ w ∈ S.K, S.low v w → (L.site a.1).graph.Adj v w
  connected : Connected S.low S.K
  nonempty : S.K.Nonempty

namespace LocalPiece
variable {J : Finset (Fin L.m × Piece (n+1))} {S : Setting (n+1) x}
    (P : LocalPiece L rx j J S)
include P

theorem incidence (full : ∀ R, (L.localPlan R).Full) {V : Piece (n+1)}
    (hv : V ∈ J.image Prod.snd) :
    0.30 ≤ S.demand V ∧ (∑ a ∈ J.filter (fun a => a.2 = V), incidenceWeight L a) ≤
      min (S.demand V) 0.367 := by
  have mem {a : Fin L.m × Piece (n+1)} (ha : a ∈ J) : a.1 ∈ attached L rx j a.2 :=
    mem_filter.mpr ((contacts L rx j).mem_contacts.mp (P.actual ha))
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  have hd := (L.localPlan (L.site z.1)).loss_le_demand hx S (P.final z hz)
    (P.low z hz) (P.contains z hz)
  obtain ⟨_,hl,he,hw⟩ := weight_and_loss L rx full (mem hz)
  refine ⟨hl.trans (he.trans hd),?_⟩
  let A := J.filter (fun a => a.2 = z.2)
  have sub : A.image Prod.fst ⊆ attached L rx j z.2 := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [← (mem_filter.mp ha).2]
    exact mem (mem_filter.mp ha).1
  have inj : Set.InjOn (fun z : Fin L.m × Piece (n+1) => z.1) (↑A : Set (Fin L.m × Piece (n+1))) := by
    intro a ha b hb he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have sum := sum_le_sum_of_subset_of_nonneg (f := fun i => weight L i z.2)
    sub (fun _ hi _ => (members L (mem_filter.mp hi).2).2.2.le)
  rw [sum_image inj] at sum
  refine le_trans (sum_le_sum ?_) (sum.trans (hw.trans (min_le_min hd le_rfl)))
  intro a ha
  unfold incidenceWeight
  rw [(mem_filter.mp ha).2]

theorem no_good (full : ∀ R, (L.localPlan R).Full) (bad : ∀ z ∈ J, ¬ S.Good z.2) :
    ∑ z ∈ J, incidenceWeight L z ≤ 0.734 + S.loss (J.image Prod.snd) := by
  have sub : J.image Prod.snd ⊆ S.K := by
    intro V hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact P.contains z hz
  have h := S.piece_budget hx P.nonempty P.connected sub
    (fun v => ∑ z ∈ J.filter (fun z => z.2 = v), incidenceWeight L z)
    (fun v hv => (P.incidence full hv).2.trans (min_le_left _ _))
    (fun v hv => (P.incidence full hv).2.trans (min_le_right _ _))
    (fun v hv => (P.incidence full hv).1)
    (by intro V hv; obtain ⟨z,hz,rfl⟩ := mem_image.mp hv; exact bad z hz)
  rw [← sum_fiberwise_of_maps_to (s := J) (t := J.image Prod.snd) (g := Prod.snd)
    (fun i hi => mem_image_of_mem _ hi)]
  unfold Setting.loss
  exact h.trans (le_of_eq (by ring))
end LocalPiece
#print axioms LocalPiece.no_good
end Reservations.Assembly.Discount
