import Reservations.CloudJointAllowed
import Reservations.CloudAcyclicBands
import Reservations.SpokeAdvanceOrientTour
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The ordinary and reversed orientations in the timed restoration schedule.
The original tree supplies all the paths in the lower bands. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Orient.Timed
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Bands.Schedules.Realized Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}


variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
variable (F : Finset (Fin L.m))
local notation "P" => Rotation.plan W F

local notation "D" => layout B full F
local notation "κ" => Windows.clipped d

/-- Compress the occupied integer levels to an order-preserving
nonnegative clock. This also covers the empty list of sites. -/
def bandNum (L : d.Schedules hx) (i : Fin L.m) :=
  (univ.filter fun j : Fin L.m => (L.site j).level < (L.site i).level).card

theorem band_le {i j : Fin L.m} (le : (L.site i).level ≤ (L.site j).level) :
    bandNum L i ≤ bandNum L j :=
  card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp h).2).trans_le le⟩

theorem band_lt {i j : Fin L.m} (lt : (L.site i).level < (L.site j).level) :
    bandNum L i < bandNum L j := by
  apply card_lt_card
  refine ⟨fun _ h => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp h).2).trans lt⟩, ?_⟩
  intro bad
  exact (lt_irrefl _) (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ i,lt⟩))).2

local notation "ℓ" => bandNum L

theorem staged (hT : Bands.Greedy L.priorityKey T)
    (price : ∀ j, d.s (L.site (B.pick j)).level ≤ c (B.displaced j))
    (cross : ∀ l, (D).LowerCrossing (ℓ) W.plan.b l) :
    (D).Staged (ℓ) W.plan.b where
  mon := by
    intro i j hij
    obtain rfl|lt := hij.eq_or_lt
    · exact le_rfl
    rcases L.rank lt with a|⟨a,_⟩
    · exact band_le a.le
    exact band_le a.le
  cover := (D).cover_of_card B.card
  cross := cross
  old := by
    intro i
    by_cases h : i ∈ F
    · exact .inr (Rotation.rotated W h).2.2.2.symm
    exact .inl (unchanged W h).2.2.1.symm
  parts := by
    intro i
    obtain ⟨u,v,r⟩ := W.band_parts hT i
    refine ⟨W.bandBefore i,?_,?_,r,fun _ h => (Multiset.mem_filter.mp h).1,?_⟩
    · by_cases hi : i ∈ F
      · rw [(Rotation.rotated W hi).1,← W.right]
        exact v
      rw [(unchanged W hi).1,← W.left]
      exact u
    · by_cases hi : i ∈ F
      · rw [(Rotation.rotated W hi).2.1,← W.left]
        exact u
      rw [(unchanged W hi).2.1,← W.right]
      exact v
    · intro l h
      have p : c (B.displaced l) < d.s ((L.site i).level + 1) :=
        (mem_filter.mp ((mem_inter.mp (W.bandBefore_mem h)).2)).2
      have b := d.strict_price.lt_iff_lt.mp ((price l).trans_lt p)
      exact band_le (i := B.pick l) (j := i) (by omega)


theorem valid (cut : (layout B full F).Staged (bandNum L) W.plan.b) : SiteValidTimed (D) ((D).place (ℓ)) ((D).ticket (ℓ)) := by
  refine ⟨cut.cover,?_,?_,?_,?_,?_,?_,cut.ordinary,cut.connected⟩
  · intro l
    by_cases h : B.pick l ∈ F
    · simp only [layout,if_pos h]
      exact L.principal_disjoint_V _
    simp only [layout,if_neg h]
    exact L.principal_disjoint_U _
  · intro l
    change B.edge (B.pick l) ∉ cutEdges ((P).U (B.pick l))
    by_cases h : B.pick l ∈ F
    · rw [(Rotation.rotated W h).1,←W.right]
      exact W.final_missesW (B.final _ (B.mem l))
    rw [(unchanged W h).1,←W.left]
    exact W.final_missesU (B.final _ (B.mem l))
  · intro l
    change B.edge (B.pick l) ∉ cutEdges ((P).W (B.pick l))
    by_cases h : B.pick l ∈ F
    · rw [(Rotation.rotated W h).2.1,←W.left]
      exact W.final_missesU (B.final _ (B.mem l))
    rw [(unchanged W h).2.1,←W.right]
    exact W.final_missesW (B.final _ (B.mem l))
  · intro i l h X hX
    have dec := L.decided_of_lt (B.reverse h)
    have hXe : X ∈ (L.step (B.pick i)).ends := by
      rcases hX with rfl|rfl
      · exact (Rotation.ends W F _).1
      · exact (Rotation.ends W F _).2
    have nc : ∀ f, LiveLabel (Ps:=L) (B.pick l) f → f ∉ cutEdges X := by
      rintro f ⟨A,Y,hA,hY,u,hu,v,hv,rfl⟩
      exact L.not_cross dec hA hY hu hv hXe
    exact ⟨nc _ (live B full F l _ (.inl rfl)),nc _ (live B full F l _ (.inr (.inl rfl))),
      nc _ (live B full F l _ (.inr (.inr (.inl rfl)))),
      nc _ (live B full F l _ (.inr (.inr (.inr (.inl rfl))))),
      nc _ (live B full F l _ (.inr (.inr (.inr (.inr rfl)))))⟩
  · intro o i h X hX
    have hXe : X ∈ (L.step (B.pick i)).ends := by
      rcases hX with rfl|rfl
      · exact (Rotation.ends W F _).1
      · exact (Rotation.ends W F _).2
    obtain ⟨ha,hb,hc⟩ := W.labels_below h hXe
    refine ⟨ha,?_⟩
    change Rotation.second W.plan F o ∉ cutEdges X
    unfold Rotation.second
    split; exact hc; exact hb
  · intro l o f hf hc
    obtain ⟨A,Y,hA,hY,u,hu,v,hv,rfl⟩ := live B full F l f hf
    exact L.crossing_index hA hY hu hv (Rotation.ends W F o).1 hc


end Reservations.Assembly.Discount.Cutoff.Orient.Timed
