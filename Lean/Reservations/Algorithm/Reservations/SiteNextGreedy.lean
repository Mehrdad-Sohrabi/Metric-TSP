import Reservations.SiteNextRoutePay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Transporting the original Kruskal paths into a route

Inside a region with no lower removal, the entire low prefix of
the greedy tree belongs to the actual base graph. This includes
the two removed children as well as the final pieces.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
namespace Route
variable {e : Label (n+1)} {h τ : ℝ} {Z A : Piece (n+1)} {u v : Fin (n+1)}

def Plain (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ∀ k, (L.site k).level < (L.site i).level →
    Disjoint (L.U k ∪ L.V k) (L.site i).P

theorem plain_of_lowest (minimum : ∀ k, (L.site i).level ≤ (L.site k).level) : Plain L i :=
  fun k lt => (lt.not_ge (minimum k)).elim

theorem base_edge (W : Realized L T) (ht : e ∈ T) (h : L.stage e = 0) : e ∈ W.plan.G := by
  change e ∈ T.val at ht
  rw [← W.full,Plan.full] at ht
  rcases Multiset.mem_add.mp ht with ht|ht
  · rcases Multiset.mem_add.mp ht with ht|ht
    · exact ht
    obtain ⟨i,_,rfl⟩ := mem_copies.mp ht
    rw [(W.mate i).1] at h; omega
  obtain ⟨i,_,rfl⟩ := mem_copies.mp ht
  rw [(W.second i).1] at h; omega

theorem prefix_base (W : Realized L T) (flat : Plain L i)
    (w : Band d (L.site i).level τ) (ht : e ∈ T ∩ L.lowPrefix τ)
    (inside : e ∈ insideEdges (L.site i).P) : e ∈ W.plan.G := by
  apply base_edge W (mem_inter.mp ht).1
  have pref := (mem_inter.mp ht).2
  rcases L.stage_cases e with h|⟨k,h⟩
  · exact h
  obtain ⟨lev,hit⟩ := (L.stage_spec h).1
  have lt : (L.site k).level < (L.site i).level := by
    have le : d.band e < d.s ((L.site i).level+1) :=
      d.band_lt.mpr ((mem_filter.mp (mem_filter.mp pref).1).2.trans_le w.2)
    rw [lev] at le
    have b := d.strict_price.lt_iff_lt.mp le
    have ne : (L.site k).level ≠ (L.site i).level :=
      fun eq => L.prefix_avoids (w.active eq) pref hit
    omega
  have d := flat k lt
  have no {U : Piece (n+1)} (sub : U ⊆ L.U k ∪ L.V k) (inU : e ∈ cutEdges U) : False := by
    obtain ⟨a,ha,b,_,eq⟩ := mem_cutEdges_iff''.mp inU
    exact disjoint_left.mp d (sub ha) ((mem_insideEdges.mp inside).2 a (eq.symm ▸ Sym2.mem_mk_left _ _))
  exact ((mem_union.mp hit).elim (no subset_union_left) (no subset_union_right)).elim

theorem prefix_in (w : Band d (L.site i).level τ)
    (r : (edgeGraph (L.lowPrefix τ)).Reachable u v) (ha : u ∈ (L.site i).P) :
    v ∈ (L.site i).P := by
  refine (L.site i).upper.absorb ha (r.mono (edgeGraph_mono ?_))
  intro f hf
  obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp hf).1
  exact mem_filter.mpr ⟨a,b.trans_le w.2⟩

theorem travel (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (flat : Plain L i) (w : Band d (L.site i).level τ)
    (ha : u ∈ (L.site i).P) (r : (edgeGraph (L.lowPrefix τ)).Reachable u v)
    {E : Labels (n+1)}
    (keep : ∀ a b, (edgeGraph (L.lowPrefix τ)).Reachable u a →
      (edgeGraph (L.lowPrefix τ)).Reachable u b → s(a,b) ∈ L.lowPrefix τ →
        s(a,b) ∈ W.plan.G → s(a,b) ∈ E) :
    (support E.val).Reachable u v := by
  rw [← hT.prefix_reach _ (L.lowPrefix_down w.pos)] at r
  have both := Bands.propagate_reachable r
    (fun z => (edgeGraph (L.lowPrefix τ)).Reachable u z ∧ (support E.val).Reachable u z)
    ⟨.refl _,.refl _⟩
  refine (both ?_).2
  intro a b ok adj
  obtain ⟨ht,ne⟩ := edgeGraph_adj.mp adj
  have hp := (mem_inter.mp ht).2
  have qb := ok.1.trans (edgeGraph_adj.mpr ⟨hp,ne⟩).reachable
  have ins : s(a,b) ∈ insideEdges (L.site i).P := by
    refine mem_insideEdges.mpr ⟨mt Sym2.mk_isDiag_iff.mp ne,?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl|rfl
    · exact prefix_in w ok.1 ha
    · exact prefix_in w qb ha
  exact ⟨qb,ok.2.trans (reach_of_mem (N:=E.val)
    (keep _ _ ok.1 qb hp (prefix_base W flat w ht ins)) rfl)⟩

end Route
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.travel
