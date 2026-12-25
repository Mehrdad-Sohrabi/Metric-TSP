import Reservations.CloudKruskalShed
import Reservations.SpokeAdvanceStable
import Reservations.CloudJointReplay

/-! An ordinary attachment step after inserting active cables. The
chosen orientation and all purchased labels depend only on the
activity of higher indices. Earlier tree edges remain simulated by
the new slot and the extra purchases. -/
noncomputable section
namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open Incidence Incidence.Plan
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i j : Fin L.m} {e : Label n}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label n}
  {u v : Fin n}

def groupedPrefix (L : d.Schedules hx) (A : Finset (Fin L.m))
    (ext : Fin L.m → Label n) (i : Fin L.m) :=
  L.pre i ∪ L.cables (A.filter fun k => i < k) ext (L.site i).level

def quotient (L : d.Schedules hx) (A : Finset (Fin L.m))
    (ext : Fin L.m → Label n) (i : Fin L.m) : Grouping L i :=
  groups L i (groupedPrefix L A ext i) subset_union_left

variable (W : Realized L T)

private theorem can_buy (G : Grouping L i) : ∃ D : Slot L i, ∃ Y, Purchase W G D Y := by
  obtain ⟨a,_⟩ := (L.U_cell i).nonempty
  have : NeZero n := ⟨fun h => by have := a.isLt; omega⟩
  exact purchase_exists W G

def order (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) (i : Fin L.m) : Slot L i :=
  (can_buy W (quotient L A ext i)).choose

def more (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) (i : Fin L.m) : Labels n :=
  (can_buy W (quotient L A ext i)).choose_spec.choose

theorem purchased (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) (i : Fin L.m) :
    Purchase W (quotient L A ext i) (W.order A ext i) (W.more A ext i) :=
  (can_buy W (quotient L A ext i)).choose_spec.choose_spec

theorem order_stable (ext : Fin L.m → Label n) (agree : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) :
    W.order A ext i = W.order B ext i ∧ W.more A ext i = W.more B ext i := by
  have eq : (A.filter fun k => i < k) = B.filter (fun k => i < k) := by
    ext k
    by_cases h : i < k
    · simp [h,agree k h]
    simp [h]
  have same : quotient L A ext i = quotient L B ext i := by
    simp only [quotient,groupedPrefix,eq]
  simp only [order,more,same,and_self]

variable (hT : Bands.Greedy L.priorityKey T) {G : Edges n}
  (past : EndsJoined (T ∩ L.pre i).val G)
  (links : ∀ j ∈ A, (L.site j).level = (L.site i).level → SiteData.ConnectedEnds G (ext j))

include hT past links in
private theorem earlier_stable (p : Fin n) :
    Stable ((support G).Reachable p) (groupedPrefix L A ext i) := by
  have move {e : Label n} (hit : SiteData.ConnectedEnds G e)
      (u v) (h : e = s(u,v)) :
      ((support G).Reachable p u ↔ (support G).Reachable p v) :=
    ⟨fun h' => h'.trans (hit u v h),fun h' => h'.trans (hit u v h).symm⟩
  have pre : Stable ((support G).Reachable p) (L.pre i) :=
    Stable.initial hT (L.pre_down _) fun a b h => move (past _ h) a b rfl
  intro a b h
  rcases mem_union.mp h with h|h
  · exact pre a b h
  obtain ⟨j,hj,eq⟩ := mem_image.mp h
  exact move (links j (mem_filter.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2) a b eq

include hT past links in
theorem order_parts : Joined G (W.plan.U i) ∧ Joined G (W.plan.W i) ∧
    Joined G (W.order A ext i).C := by
  have reached {u v} (h : (edgeGraph (L.pre i)).Reachable u v) :
      (support G).Reachable u v :=
    ((earlier_stable hT past links u).path
      (h.mono (edgeGraph_mono subset_union_left))).mp (.refl _)
  rw [W.left,W.right]
  refine ⟨fun u hu v hv => reached (((L.U_cell i).reach hu hv).mono (edgeGraph_mono (L.lower_pre i))),
    fun u hu v hv => reached (((L.V_cell i).reach hu hv).mono (edgeGraph_mono (L.lower_pre i))),?_⟩
  intro u hu v hv
  have piece : (W.order A ext i).C ∈ parts L i (groupedPrefix L A ext i) :=
    (W.purchased A ext i).piece
  exact ((earlier_stable hT past links u).path (part_path piece hu hv)).mp (.refl _)

include hT past links in
theorem order_scope (Y : ∀ e ∈ W.more A ext i, e ∈ G)
    (both : SiteData.ConnectedEnds G (W.order A ext i).mate ∧
      SiteData.ConnectedEnds G (W.order A ext i).link) :
    EndsJoined (entireStage L T i).val G := by
  intro e he u v eq
  have now : Stable ((support G).Reachable u) (Assembly.Discount.Cutoff.Quotient.bought (W.order A ext i) (W.more A ext i)) := by
    intro a b h
    have reach : (support G).Reachable a b := by
      rcases mem_insert.mp h with h|h
      · exact both.1 _ _ h.symm
      rcases mem_insert.mp h with h|h
      · exact both.2 _ _ h.symm
      exact reach_of_mem (Y _ h) rfl
    exact ⟨fun p => p.trans reach,fun p => p.trans reach.symm⟩
  have result := purchase_covers (F:=groupedPrefix L A ext i) (incl:=subset_union_left)
    (W.purchased A ext i) (earlier_stable hT past links u) now
  have mem : e ∈ entireStage L T i := he
  exact (result u v (eq ▸ mem_filter.mpr ⟨stage_sub _ mem,(mem_filter.mp mem).2⟩)).mp (.refl _)

end Reservations.Bands.Schedules.Realized
#print axioms Reservations.Bands.Schedules.Realized.order_scope
