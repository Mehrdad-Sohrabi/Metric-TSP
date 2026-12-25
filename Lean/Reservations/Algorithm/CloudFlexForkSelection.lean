import CloudFlexForkFiled
import CloudBlockListed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Choose the branch of a pendant replacement using incoming parity -/
namespace Reservations.Paper.Basis.Pendant
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP ScanPrice
open Bands.Region.Step Residual SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 2800000
set_option maxRecDepth 11700

def order (es : Rows) (a : Shape) : Task :=
  let u := a.1.1
  let w := a.1.2
  let v := a.2.1.1
  let y := a.2.1.2
  let x := a.2.2.1
  let z := a.2.2.2
  if Cable.odd u es then (a.1,(v,w),(y,w),x ++ z ++ w)
  else (a.1,(v,w),(u,z),x ++ w)

def tendered (d : Cart) (es : Rows) (a : Shape) := packet d (order es a)

def offers (z : Tender) (K : Cells) (D : List Row) (es : Rows) (quiet : Bool) :=
  if quiet then (enumerated z.1 K D).map (tendered (z,D) es) else []

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender} {K : Cells} {D : List Row}
    {J : Finset (Piece n)} {U W V Y X Z : Piece n} {a : Shape} {es : Rows}
    {v : ℝ} {quiet : Bool}

theorem sides (f : q.Fork (q.portion P.tree J) J U W V Y X Z)
    (m : Matches n a U W V Y X Z) :
    Side ((q.neighbors U).biUnion id) (a.2.2.1 ++ a.2.2.2 ++ a.1.2) ∧
    Side (((q.neighbors U).erase Z).biUnion id) (a.2.2.1 ++ a.1.2) := by
  obtain ⟨_,hw,_,_,hx,hz⟩ := m
  have erase : (q.neighbors U).erase Z = {X,W} := by
    rw [f.neighbors,erase_insert_of_ne f.apart,erase_insert (by simp [f.zw])]
  constructor
  · intro i
    simp [f.neighbors,List.mem_append,← mem_members,hx,hz,hw,or_assoc]
  intro i
  simp [erase,List.mem_append,← mem_members,hx,hw]

def Fundable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (J : Finset (Piece n)) (U W V Y Z : Piece n) (v : ℝ) :=
  ∃ b m, b ∈ betweenEdges V W ∧
    ((Even (crossings U G) ∧ m ∈ betweenEdges U Z ∧
      P.fundedFork A G J v U W b m (Region.Schedule.offers U ((q.neighbors U).erase Z))) ∨
     (Odd (crossings U G) ∧ m ∈ betweenEdges Y W ∧
      P.fundedFork A G J v U W b m (Region.Schedule.offers U (q.neighbors U))))

theorem tendered_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hj : J ∈ q.blocks.blocks) (hd : Sections.Plan P J D)
    (copy : Copies G es) (no : ¬(J ∩ A.edits G).Nonempty)
    (f : q.Fork (q.portion P.tree J) J U W V Y X Z)
    (m : Matches n a U W V Y X Z) :
    (∃ E : P.Alternative A G J, Retail.Filed E (tendered (z,D) es a) ∧ E.ends = 0) ∧
    (∀ v, Fundable P A G J U W V Y Z v →
      R.price*P.bestOffer A G J + v ≤ Retail.budget P J - ((tendered (z,D) es a).2:ℝ)) := by
  have hr := (P.atTree hj).label_pair (strand_adj f.tip).1 (strand_adj f.tip).2
  obtain ⟨hs,hs'⟩ := sides f m
  obtain ⟨hu,hw,hv,hy,hx,hz⟩ := m
  by_cases ho : Odd (crossings U G)
  · have eq : order es a =
        (a.1,(a.2.1.1,a.1.2),(a.2.1.2,a.1.2),a.2.2.1 ++ a.2.2.2 ++ a.1.2) := by
      simp only [order,(copy.odd_iff (Cash.side hu)).mpr ho,ite_true]
    have task := packet_spec (t:=order es a) h sz hj hd f.tip
      (by rw [eq]; exact hu) (by rw [eq]; exact hw)
      (by rw [eq]; exact hv) (by rw [eq]; exact hw)
      (by rw [eq]; exact hy) (by rw [eq]; exact hw)
      f.left f.leaf f.vw f.right f.leaf f.yw (by rw [eq]; exact hs)
    obtain ⟨b,hb,r,hr',showing,low⟩ := task
    refine ⟨showing.filed hj no (filter_subset _ _) (f.odd_reserve (P.atTree hj) ho hb hr' hr),?_⟩
    rintro v ⟨w,t,hw',pay⟩
    obtain ⟨_,ht,ht'⟩ := pay.resolve_left (fun e => Nat.not_even_iff_odd.mpr ho e.1)
    exact showing.paid (low w hw' t ht) ht'
  have he : Even (crossings U G) := not_not.mp (mt Nat.not_even_iff_odd.mp ho)
  have eq : order es a = (a.1,(a.2.1.1,a.1.2),(a.1.1,a.2.2.2),a.2.2.1 ++ a.1.2) := by
    simp only [order,ite_eq_right (mt (copy.odd_iff (Cash.side hu)).mp ho)]
  have mem := (q.indexed_local (P.atTree hj).forest.sub f.second).2
  have task := packet_spec (t:=order es a) h sz hj hd f.tip
    (by rw [eq]; exact hu) (by rw [eq]; exact hw)
    (by rw [eq]; exact hv) (by rw [eq]; exact hw)
    (by rw [eq]; exact hu) (by rw [eq]; exact hz)
    f.left f.leaf f.vw (mem_inter.mp f.center).1 mem f.second.ne (by rw [eq]; exact hs')
  obtain ⟨b,hb,r,hr',showing,low⟩ := task
  refine ⟨showing.filed hj no (filter_subset _ _) (f.even_reserve (P.atTree hj) he hb hr' hr),?_⟩
  rintro v ⟨w,t,hw',pay⟩
  obtain ⟨_,ht,ht'⟩ := pay.resolve_right (fun e => ho e.1)
  exact showing.paid (low w hw' t ht) ht'

end
end Reservations.Paper.Basis.Pendant
#print axioms Reservations.Paper.Basis.Pendant.tendered_spec
