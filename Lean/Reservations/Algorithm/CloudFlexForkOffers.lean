import CloudFlexForkSelection
import CloudFlexCashOffers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exhaustive comparison of polynomially many pendant and tree offers -/
namespace Reservations.Paper.Basis.Pendant
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP ScanPrice
open Bands.Region.Step Residual SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 2800000
set_option maxRecDepth 11700

def clear (n : ℕ) (K E : Cells) := !(sees K (listedIn n E))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender} {K : Cells} {D : List Row}
    {J : Finset (Piece n)} {U W V Y X Z : Piece n} {a : Shape} {es : Rows}
    {v : ℝ} {quiet : Bool}

theorem clear_iff {E : Cells} (hk : reads n K = J) (he : reads n E = A.edits G) :
    clear n K E = true ↔ ¬(J ∩ A.edits G).Nonempty := by
  rw [clear,Bool.not_eq_true',← Bool.not_eq_true,sees_iff,← hk,← he]
  apply not_congr
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨members n u,mem_inter.mpr ⟨reads_iff.mpr ⟨u,hu,rfl⟩,
      reads_iff.mpr ((listedIn_iff n E u).mp he)⟩⟩
  rintro ⟨U,hU⟩
  obtain ⟨a,ha⟩ := mem_inter.mp hU
  obtain ⟨u,hu,rfl⟩ := reads_iff.mp a
  exact ⟨u,hu,(listedIn_iff n E u).mpr (reads_iff.mp ha)⟩

theorem offers_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hk : reads n K = J) (hj : J ∈ q.blocks.blocks) (hd : Sections.Plan P J D)
    (copy : Copies G es) (flag : quiet = true ↔ ¬(J ∩ A.edits G).Nonempty) :
    Retail.Extra P A G J (offers z K D es quiet) ∧
    (∀ v, P.forkBid A G J v → Retail.Pays P A G J v (offers z K D es quiet)) := by
  have all := enumerated_spec h sz hk hd
  have printed (w) (hw : w ∈ offers z K D es quiet) :
      ¬(J ∩ A.edits G).Nonempty ∧ ∃ a ∈ enumerated z.1 K D, tendered (z,D) es a = w := by
    unfold offers at hw
    split at hw
    · exact ⟨flag.mp (by assumption),List.mem_map.mp hw⟩
    exact (List.not_mem_nil hw).elim
  constructor
  · refine ⟨?_,fun w hw => (printed w hw).1⟩
    intro w hw
    obtain ⟨no,a,ha,rfl⟩ := printed w hw
    exact (tendered_spec h sz hj hd copy no (all.sound a ha) (a:=a)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩).1
  rintro v ⟨_,no,U,W,V,Y,X,Z,b,m,f,hb,pay⟩
  obtain ⟨a,ha,match'⟩ := all.complete _ _ _ _ _ _ f
  refine ⟨tendered (z,D) es a,?_,(tendered_spec h sz hj hd copy no f match').2 v ⟨b,m,hb,pay⟩⟩
  rw [offers,ite_eq_left (flag.mpr no)]
  exact List.mem_map_of_mem ha

end
end Reservations.Paper.Basis.Pendant

namespace Reservations.Paper.Basis.Retail
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP ScanPrice
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500

def comparison (z : Tender) (K : Cells) (D : List Row) (es : Rows) (E : Cells)
    (u : Quote) :=
  let ok := Pendant.clear z.1.1.1.1.1 K E
  u :: (Cash.offers z K ok ++ Pendant.offers z K D es ok)

def choose (z : Tender) (K : Cells) (D : List Row) (es : Rows) (E : Cells)
    (u : Quote) := buy (comparison z K D es E u)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender} {K : Cells} {D : List Row}
    {J : Finset (Piece n)} {es : Rows}
    {v : ℝ} {quiet : Bool}

theorem window_spec {E : Cells} {u : Quote}
    (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hk : reads n K = J) (hj : J ∈ q.blocks.blocks) (hd : Sections.Plan P J D)
    (copy : Copies G es) (he : reads n E = A.edits G)
    (base : Standard P A G J u) (v : ℝ) :
    let ok := Pendant.clear z.1.1.1.1.1 K E
    Window P A G J v u (Cash.offers z K ok) (Pendant.offers z K D es ok) := by
  intro ok
  have flag : ok = true ↔ ¬(J ∩ A.edits G).Nonempty := by
    unfold ok
    rw [sz]
    exact Pendant.clear_iff hk he
  obtain ⟨tree,paid⟩ := Cash.offers_spec (P:=P) h sz hk hj flag
  obtain ⟨fork,more⟩ := Pendant.offers_spec h sz hk hj hd copy flag
  exact ⟨base,tree,fork,paid,more v⟩

theorem choose_spec {E : Cells} {u : Quote}
    (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hk : reads n K = J) (hj : J ∈ q.blocks.blocks) (hd : Sections.Plan P J D)
    (copy : Copies G es) (he : reads n E = A.edits G)
    (base : Standard P A G J u) (v : ℝ) :
    ∃ F : P.Alternative A G J, Codes F.kit (choose z K D es E u).1 ∧
      R.price*P.improved A G J ≤ F.earned ∧
      R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*F.ends + P.extraBid A G J v ≤ F.earned :=
  Window.win (window_spec h sz hk hj hd copy he base v)

end
end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Pendant.offers_spec
#print axioms Reservations.Paper.Basis.Retail.choose_spec
