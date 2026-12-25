import Reservations.SiteNextGreedy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Constructing a priced edge pool in an actual final Kruskal piece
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

def top (L : d.Schedules hx) (i : Fin L.m) := d.s ((L.site i).level+1)
def splitAt (L : d.Schedules hx) (i : Fin L.m) (h : ℝ) :=
  Bands.Schedules.ceiling d (L.site i).level h

theorem top_band (L : d.Schedules hx) (i : Fin L.m) :
    Band d (L.site i).level (top L i) :=
  ⟨d.strict_price (show (L.site i).level < (L.site i).level + 1 by omega),le_rfl⟩

def retained (W : Realized L T) (i : Fin L.m) (h : ℝ) :=
  W.plan.G.toFinset ∩ L.lowPrefix (splitAt L i h)

def eligible (W : Realized L T) (i : Fin L.m) (h : ℝ) (Z : Piece (n+1)) :=
  ((W.plan.G.toFinset ∩ L.lowPrefix (top L i)) ∩ insideEdges Z).filter
    (fun e => splitAt L i h ≤ c e)

theorem apart (W : Realized L T) (i : Fin L.m) (h : ℝ) (Z : Piece (n+1)) :
    Disjoint (retained W i h) (eligible W i h Z) :=
  disjoint_left.mpr fun _ a b =>
    (mem_filter.mp (mem_filter.mp (mem_inter.mp a).2).1).2.not_ge (mem_filter.mp b).2

theorem eligible_price (he : e ∈ eligible W i h Z) :
    L.adjustedUnit i * (1+h) ≤ Windows.clipped d e :=
  (show splitAt L i h ≤ c e from (mem_filter.mp he).2).trans (d.adjusted_ge (c e))

theorem eligible_final (hf : A ∈ (L.localPlan (L.site i)).final) (eq : part L (top L i) A = Z)
    (he : e ∈ eligible W i h Z) : Realized.FinalLabel (P:=L) i e := by
  have f := Cutoff.final (top_band L i) (i:=i) rfl hf eq
  have ins := (mem_insideEdges.mp (mem_inter.mp (mem_filter.mp he).1).2).2
  induction e using Sym2.ind with
  | _ a b =>
    exact ⟨vertex d (L.site i).level a,vertex d (L.site i).level b,
      f (mem_image_of_mem _ (ins a (Sym2.mem_mk_left _ _))),
      f (mem_image_of_mem _ (ins b (Sym2.mem_mk_right _ _))),
      a,own_vertex ..,b,own_vertex ..,rfl⟩

theorem prefix_retained (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (flat : Plain L i) (hh : h ∈ Set.Ioc 0 0.07204) (hu : u ∈ (L.site i).P) :
    component (retained W i h) u = spanAt (L.lowPrefix (splitAt L i h)) u := by
  ext a
  rw [mem_component,spanAt_mem]
  constructor
  · intro p
    exact p.mono (SimpleGraph.fromEdgeSet_mono (fun _ he => (mem_inter.mp he).2))
  intro p
  exact travel W hT flat (window _ _ hh) hu p (fun _ _ _ _ pr tree =>
    mem_inter.mpr ⟨Multiset.mem_toFinset.mpr tree,pr⟩)

theorem end_joined (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (flat : Plain L i) (hh : h ∈ Set.Ioc 0 0.07204) (ha : A ∈ (L.step i).ends) :
    Joined (retained W i h).val A := by
  intro u hu v hv
  obtain ⟨cell,sub⟩ := L.end_cell ha
  rw [←mem_component,prefix_retained W hT flat hh (sub hu),spanAt_mem]
  exact (cell.reach hu hv).mono (edgeGraph_mono (L.lower_prefix ((window _ _ hh).active rfl)))

theorem cheap_sub (w : Band d (L.site i).level τ) (he : e ∈ L.lowPrefix (top L i))
    (lt : c e < τ) : e ∈ L.lowPrefix τ := by
  obtain ⟨he,st⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he).1,lt⟩,?_⟩
  rcases st with z|b
  · exact .inl z
  by_cases pos : 0 < c e
  · rw [Bands.band.eq_def d e,ite_eq_left pos,← d.succ] at b ⊢
    exact .inr ((d.monotone (show d.index e + 1 ≤ (L.site i).level from by
      unfold top at b
      have ht := d.strict_price.lt_iff_lt.mp b
      omega)).trans_lt w.1)
  rw [Bands.band.eq_def d e,ite_eq_right pos,mul_zero]
  exact .inr w.pos

theorem top_path (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (flat : Plain L i) (hh : h ∈ Set.Ioc 0 0.07204)
    (hu : u ∈ (L.site i).P) (eq : spanAt (L.lowPrefix (top L i)) u = Z) (hv : v ∈ Z) :
    (support (retained W i h ∪ eligible W i h Z).val).Reachable u v := by
  have r : (edgeGraph (L.lowPrefix (top L i))).Reachable u v :=
    spanAt_mem.mp (eq.symm ▸ hv)
  refine travel W hT flat (top_band L i) hu r ?_
  intro a b ra rb pr tree
  rcases lt_or_ge (c s(a,b)) (splitAt L i h) with lt|ge
  · exact mem_union_left _ (mem_inter.mpr ⟨Multiset.mem_toFinset.mpr tree,
      cheap_sub (window _ _ hh) pr lt⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr
    ⟨Multiset.mem_toFinset.mpr tree,pr⟩,mem_insideEdges.mpr ⟨?_,?_⟩⟩,ge⟩)
  · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp pr).1).1).2
  intro z hz
  rw [←eq,spanAt_mem]
  rcases Sym2.mem_iff.mp hz with rfl|rfl
  · exact ra
  · exact rb

end Route
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.top_path
