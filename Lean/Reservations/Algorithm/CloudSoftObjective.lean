import CloudSoftRow
import CloudSoftContribution
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact physical optimization over the noncrossing score table -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exposure Paths.Graphic Bands Residual Region.Schedule SmallCut Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 2350000
set_option maxRecDepth 10500

def objective (z : Tender) (K : Cells) (T : List Row) (es : Cable.Rows) (F mask : Cells) :=
  menu (z.1,K,Sections.links T) F mask es (marginal z K T F)

def optimize (z : Tender) (K : Cells) (T : List Row) (es : Cable.Rows) (F mask : Cells) :=
  (objective z K T es F mask).winners

theorem optimize_congr {E E' : Cable.Rows} (eq : ∀ X, Cable.odd X E = Cable.odd X E')
    (z : Tender) (K : Cells) (T : List Row) (F mask : Cells) :
    optimize z K T E F mask = optimize z K T E' F mask := by
  have same (p : Sections.Panel) : pool p F mask E = pool p F mask E' := by
    apply List.filter_congr
    intro a _
    simp only [available,accepted,eq]
  unfold optimize objective menu
  simp only [same]

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {H : Labels q.final.card}
    {l : Label q.final.card → Label n} {b : q.HardChoice H J}
    {cs xs : List ℚ} {s : ℚ} {K F : Cells} {E : List Arc}
    {a u : Item} {W : Cell} {L : List Item}
local notation "v₀" => ((n,cs,xs),s)
local notation "t₀" => ((n,E),K)
local notation "M" => members n

variable {D mask : Cells} {steps : List Location} {G : Edges n} {es : Cable.Rows}
    {U V : Cell}
local notation "p₀" => ((v₀,D),steps)
local notation "r₀" => (p₀,K,E)

variable {T : List Row} {σ : Equiv.Perm (Fin q.final.card)} {z : Tender} {ledger : Ledger}
    {b₀ : q.HardChoice (q.portion P.tree J) J}
local notation "z₀" => (p₀, ledger)
local notation "links₀" => Sections.links T
local notation "trail₀" => ((n,links₀),K)

theorem worth_eq (hi : Info S p₀ ledger σ) (ht : Sections.Plan P J T) (hk : reads n K = J)
    (hj : J ∈ q.blocks.blocks) (sub : reads n F ⊆ q.final)
    (pr : Printed b₀ L) (r : b₀.Release) (hn : ∀ V ∈ b₀.selected, b₀.after V ∉ reads n F)
    (es : Cable.Rows) (mask : Cells) :
    ((objective z₀ K T es F mask).worth L.toFinset : ℝ) = P.softScore r (reads n F) := by
  let tree := P.atTree hj
  have m : Lines n links₀ K (q.indexed (q.portion P.tree J)) J :=
    ⟨ht.presents,hk,tree.connect,q.indexed_forest tree.forest.acyclic⟩
  rw [Polygon.Menu.worth,Rat.cast_sum,PriceRun.softScore,HardChoice.Release.score,←sum_add_distrib]
  refine sum_bij (fun a _ => M a.1) (fun a ha => pr.mem (List.mem_toFinset.mp ha))
    (fun a ha u hu eq => List.inj_on_of_nodup_map pr.clean (List.mem_toFinset.mp ha)
      (List.mem_toFinset.mp hu) eq) ?_ ?_
  · intro V hv
    obtain ⟨a,ha,eq⟩ := pr.entry hv
    exact ⟨a,List.mem_toFinset.mpr ha,eq⟩
  intro a ha
  have mem := List.mem_toFinset.mp ha
  have sumEq := pr.row_sum hi.status m tree mem (contribution z₀ K T F a)
  exact (congrArg (fun x : ℚ => (x:ℝ)) sumEq).trans
    (contribution_eq hi ht hk hj sub pr r mem (hn _ (pr.mem mem)))

theorem optimal (hi : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (ht : Sections.Plan P J T) (hk : reads n K = J) (nd : (K.map (members n)).Nodup)
    (hj : J ∈ q.cyclic) (sub : reads n F ⊆ q.final) (copies : Cable.Copies G es)
    (mask : Cells) {ok : Piece n → Prop}
    (valid : Admitted q (q.portion P.tree J) J G (reads n F) (reads n mask) = ok)
    (safe : ∀ (b : q.HardChoice (q.portion P.tree J) J) (_ : b.Release),
      (∀ V ∈ b.selected, ok V) → ∀ V ∈ b.selected, b.after V ∉ reads n F) :
    ∃ b : q.HardChoice (q.portion P.tree J) J, ∃ r : b.Release, Printed b (optimize z K T es F mask) ∧
      (∀ V ∈ b.selected, ok V) ∧ ∀ (b' : q.HardChoice (q.portion P.tree J) J) (r' : b'.Release),
        (∀ V ∈ b'.selected, ok V) → P.softScore r' (reads n F) ≤ P.softScore r (reads n F) := by
  rcases z with ⟨⟨⟨⟨⟨m,cs,xs⟩,s⟩,D⟩,steps⟩,ledger⟩
  change m = n at sz
  subst m
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  have m : Lines n links₀ K (q.indexed (q.portion P.tree J)) J :=
    ⟨ht.presents,hk,tree.connect,q.indexed_forest tree.forest.acyclic⟩
  let seed : Tender := (((((n,cs,xs),s),D),steps),ledger)
  let M₀ := objective seed K T es F mask
  have full : Roster q (q.portion P.tree J) J ok M₀ := by
    rw [←valid]
    exact roster hi.status hi.final hi.locations m hj tree nd sub copies _
  obtain ⟨feasible,win⟩ := Polygon.Menu.winners_spec full.proper
  obtain ⟨b,pr,chosen⟩ := full.decode tree feasible (full.proper.nodup.filter _)
  obtain ⟨r⟩ := b.release tree
  refine ⟨b,r,pr,chosen,?_⟩
  intro b' r' selected
  obtain ⟨L',other,feasible'⟩ := full.encode b' selected
  rw [←worth_eq hi ht hk hb sub other r' (safe b' r' selected) es mask,
    ←worth_eq hi ht hk hb sub pr r (safe b r chosen) es mask]
  exact_mod_cast win _ feasible'

end
end Reservations.Paper.Ribbon

#print axioms Reservations.Paper.Ribbon.optimal
