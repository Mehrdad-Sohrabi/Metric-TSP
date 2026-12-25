import CloudWallEarly
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Detecting a split and testing concentration in one component -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Assembly.Discount.Cutoff Bands.Schedules Early Early.Concentration
open Flex Flex.Measure Cable SmallCut MetricTSP Manuscript.Sparse.Shore
set_option maxHeartbeats 1950000
set_option maxRecDepth 9300

abbrev View := Evaluation × Rows

def distinct (g : View) (A B : Cell) :=
  let n := g.1.1.1.1
  !(equalCity n (PathBoard.span n g.2 A) (PathBoard.span n g.2 B))

def apart (g : View) (A : Cell) :=
  decide (0 < weight g.1 A) &&
    sees (vicinity g.1) (fun B => decide (0 < weight g.1 B) && distinct g A B)

def separated (g : View) := sees (vicinity g.1) (apart g)

def misses (g : View) (U A B : Cell) :=
  decide (0 < link g.1.1 (U,B)) && distinct g A B

def captures (g : View) (U A : Cell) :=
  decide (0 < weight g.1 A) && !(sees (vicinity g.1) (misses g U A))

def concentrated (g : View) (U : Cell) :=
  sees (vicinity g.1) (captures g U)

def focused (g : View) :=
  concentrated g g.1.2.1.1.1 || concentrated g g.1.2.1.1.2

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : View}
    {A B : Cell} {U : Piece (n+1)}

structure Viewed (L : d.Schedules hx) (i : Fin L.m) (g : View) : Prop where
  site : Snapshot L i g.1
  rows : Records (L.lowPrefix (base L i)) g.2

namespace Viewed
variable (h : Viewed L i g)
include h

theorem part_eq (ha : A ∈ vicinity g.1) :
    members (n+1) (PathBoard.span (n+1) g.2 A) = part L (base L i) (members (n+1) A) := by
  have sub := (L.localPlan _).final_sub (mem_filter.mp (Valid.nearby h.site ha)).1
  exact PathBoard.span_eq (base_band L i) h.rows ((L.site i).mem_children.mp sub).1
    (fun w => (mem_members (D:=A) (i:=w)).symm)

theorem distinct_iff (ha : A ∈ vicinity g.1) (hb : B ∈ vicinity g.1) :
    distinct g A B = true ↔
    part L (base L i) (members (n+1) A) ≠ part L (base L i) (members (n+1) B) := by
  simp only [distinct,h.site.size,Bool.not_eq_true',← Bool.not_eq_true,equalCity_iff,
    h.part_eq ha,h.part_eq hb,ne_eq]

theorem witness (f : Cell → Bool) (R : Piece (n+1) → Prop)
    (eq : ∀ A ∈ vicinity g.1, f A = true ↔ R (members (n+1) A)) :
    sees (vicinity g.1) f = true ↔ ∃ A ∈ neighbors L i, R A := by
  rw [sees_iff]
  constructor
  · rintro ⟨A,ha,test⟩
    exact ⟨_,Valid.nearby h.site ha,(eq A ha).mp test⟩
  rintro ⟨A,ha,test⟩
  obtain ⟨D,hd,rfl⟩ := Valid.listed h.site ha
  exact ⟨D,hd,(eq D hd).mpr test⟩

theorem positive_iff (A : Cell) :
    decide (0 < weight g.1 A) = true ↔ 0 < (L.site i).load (L.step i) (members (n+1) A) := by
  rw [decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,Valid.weight_eq h.site]

theorem separated_iff : separated g = true ↔ Early.Split L i := by
  unfold separated Early.Split
  apply h.witness
  intro A ha
  rw [apart,Bool.and_eq_true,h.positive_iff]
  apply and_congr_right
  intro _
  apply h.witness
  intro B hb
  rw [Bool.and_eq_true,h.positive_iff,h.distinct_iff ha hb]

theorem captures_iff (U : Cell) (ha : A ∈ vicinity g.1) :
    captures g U A = true ↔
      0 < (L.site i).load (L.step i) (members (n+1) A) ∧
        ∀ B ∈ neighbors L i, 0 < (L.site i).link (members (n+1) U) B →
        part L (base L i) B = part L (base L i) (members (n+1) A) := by
  rw [captures,Bool.and_eq_true,h.positive_iff,Bool.not_eq_true',← Bool.not_eq_true]
  apply and_congr_right
  intro _
  rw [h.witness _ (fun B => 0 < (L.site i).link (members (n+1) U) B ∧
    part L (base L i) (members (n+1) A) ≠ part L (base L i) B)]
  · simp only [not_exists,not_and,not_not]
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm
  intro B hb
  rw [misses,Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,
    Valid.link_eq h.site,h.distinct_iff ha hb]

theorem concentrated_iff (U : Cell) :
    concentrated g U = true ↔ ∃ K ∈ group L i, ∀ B ∈ neighbors L i,
      0 < (L.site i).link (members (n+1) U) B → part L (base L i) B = K := by
  rw [concentrated,h.witness _ (fun A =>
      0 < (L.site i).load (L.step i) A ∧
        ∀ B ∈ neighbors L i, 0 < (L.site i).link (members (n+1) U) B →
          part L (base L i) B = part L (base L i) A) (fun _ ha => h.captures_iff U ha)]
  constructor
  · rintro ⟨A,ha,pos,unq⟩
    exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨ha,pos⟩),unq⟩
  rintro ⟨K,hk,unq⟩
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hk
  exact ⟨A,(mem_filter.mp ha).1,(mem_filter.mp ha).2,unq⟩

theorem focused_iff : focused g = true ↔ Focused L i := by
  rw [focused,Bool.or_eq_true,h.concentrated_iff,h.concentrated_iff,h.site.atStep.first,
    h.site.atStep.second,Focused]
  simp only [Bands.Region.Step.ends,exists_mem_insert,mem_singleton,exists_eq_left]
end Viewed
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Viewed.separated_iff
#print axioms Reservations.Paper.Due.Viewed.focused_iff
