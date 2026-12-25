import CloudKeepEdges
import CloudJointSurvey
import Reservations.SpokeAdvancePartition
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Quotient class enumeration by connected components

Intersect each reachable component with the original remainder, keep
the classes touched by an admissible edge, then remove duplicates.
The graph may include active cables. All orientation and price tests
are performed on the restricted classes. -/
namespace Reservations.Paper.Cable.Market
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Bands.Schedules Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open SmallCut (members mem_members)
set_option maxHeartbeats 600000
set_option maxRecDepth 8400

abbrev District := Survey × City × Rows

def vertices (n : ℕ) : Flex.Cells := (List.range n).map fun _ => []

def cluster (D : District) (u : ℕ) : City :=
  let n := D.1.1.1
  let Y := Flex.layer (vertices n,D.2.2) (u,u) u n
  D.2.1.filter (Y.contains ·)

def touched (p : Survey) (K : City) : Bool :=
  !((priceList p.1 (p.2.1,p.2.2.1,K)).isEmpty) ||
  !((priceList p.1 (p.2.1,p.2.2.2,K)).isEmpty)

def rawClasses (D : District) :=
  ((List.range D.1.1.1).map (cluster D)).filter (touched D.1)

def norm (n : ℕ) (K : City) := (List.range n).filter (K.contains ·)

def district (D : District) : Supply :=
  (D.1,(Flex.distinctCells D.1.1.1 (rawClasses D)).map (norm D.1.1.1))

def purchaseIn (D : District) := orderFrom (district D)

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {F : Labels n} {r : City} {g : Rows} {cs xs : List ℚ} {p : Flex.PaidRow}

theorem cluster_eq (rest : Side (L.rest i) r) (graph : Records F g)
    (wf : F ⊆ TSPGap.edgeFinset n) (u : Fin n) :
    members n (cluster (((n,cs,xs),p),r,g) u.val) = classAt L i F u := by
  have size : (vertices n).length = n := by simp [vertices]
  ext v
  have path := prior_connected wf graph _ size u v
  rw [size] at path
  simp only [mem_members,cluster,List.mem_filter,List.contains_iff_mem,rest v,path,
    classAt,mem_inter,spanAt_mem]

theorem contact_iff (price : edgeVec n cs = c)
    (limit : (p.1:ℝ) = L.topPrice i) (left : Side (L.U i) p.2.1)
    (right : Side (L.V i) p.2.2)
    {X : City} (sub : members n X ⊆ L.rest i) :
    touched ((n,cs,xs),p) X = true ↔ (links L i (members n X)).Nonempty := by
  have side : Side (members n X) X := fun _ => mem_members.symm
  have a := (end_rest (L:=L) (i:=i) (mem_insert_self ..)).mono_right sub
  have b := (end_rest (L:=L) (i:=i) (mem_insert_of_mem (mem_singleton_self _))).mono_right sub
  have pa := prices_correct (xs:=xs) (p:=(p.1,p.2.1,X)) price limit left side a
  have pb := prices_correct (xs:=xs) (p:=(p.1,p.2.2,X)) price limit right side b
  have ne {S : Labels n} {q : Quotes} (ok : Represents (LabelCost (vector n cs)) S q) :
      (!q.isEmpty) = true ↔ S.Nonempty := by
    rw [Bool.not_eq_true',←Bool.not_eq_true,List.isEmpty_iff]
    constructor
    · intro h
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨e,he,_⟩ := ok.valid _ hr
      exact ⟨_,he⟩
    rintro ⟨e,he⟩ eq
    obtain ⟨z,hz,_⟩ := ok.complete _ he
    simp [eq] at hz
  rw [touched,Bool.or_eq_true,links,union_nonempty]
  exact or_congr (ne pa) (ne pb)

def citySet (K : Piece n) : City :=
  (List.range n).filter fun j => if h : j < n then decide ((⟨j,h⟩ : Fin n) ∈ K) else false

theorem normalize (X : City) : norm n X = citySet (members n X) := by
  unfold norm citySet
  apply List.filter_congr
  intro j hj
  simp [List.mem_range.mp hj,mem_members]

theorem citySet_ok (K : Piece n) : Side K (citySet K) := by
  intro i
  simp [citySet]

theorem read_distinct (S : List City) (P : Finset (Piece n))
    (all : ∀ K, K ∈ S.map (members n) ↔ K ∈ P) :
    ∃ l : List (Piece n), (l : Multiset (Piece n)) = P.val ∧
      (Flex.distinctCells n S).map (norm n) = l.map citySet := by
  let D := Flex.distinctCells n S
  let l := D.map (members n)
  have h := Flex.distinct_spec n S [] (by simp)
  have nd : l.Nodup := h.1
  have eq : P = l.toFinset := by
    ext K
    rw [List.mem_toFinset,←all]
    simpa only [l,D,Flex.distinctCells,List.map_nil,List.not_mem_nil,or_false]
      using (h.2 K).symm
  refine ⟨l,by rw [eq,List.toFinset_val,List.dedup_eq_self.mpr nd],?_⟩
  unfold l D
  rw [List.map_map]
  exact List.map_congr_left fun X _ => normalize X

end
end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.contact_iff
#print axioms Reservations.Paper.Cable.Market.read_distinct
