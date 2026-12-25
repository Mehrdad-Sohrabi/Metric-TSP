import CloudFlexCashScan
import CloudKeepCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The printed minimum kit and its exact scalar cost -/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Paths.Search Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route
set_option maxHeartbeats 2300000
set_option maxRecDepth 11300

def insideBlock (n : ℕ) (K : Cells) (r : Line) :=
  listedIn n K r.1.1 && listedIn n K r.1.2

def extractKit (n : ℕ) (K : Cells) (D : List Line) : ℚ × Basis.Slip :=
  let u := D.filter (insideBlock n K)
  ((u.map (·.2.2)).sum,u.map (·.2.1),[])

def issue (z : Tender) (K : Cells) := extractKit z.1.1.1.1.1 K (printTree z)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {e : Label q.final.card} {T : Labels q.final.card} {K : Cells}
    {l : Label q.final.card → Label n} {D : List Line} {J : Finset (Piece n)}

theorem insideBlock_iff {r : Line} {b : Label n} (u : NamesLine S e r b)
    (he : e ∈ q.F) (hk : reads n K = J) :
    insideBlock n K r = true ↔ e ∈ q.blockEdges J := by
  obtain ⟨i,j,rfl,hi,hj⟩ := u.ends
  rw [insideBlock,Bool.and_eq_true,listedIn_iff,listedIn_iff,← reads_iff,← reads_iff,
    hi,hj,hk,q.block_mem,and_iff_right he]

theorem copies_list (L : List (Label q.final.card)) (f : Label q.final.card → Line)
    (ok : ∀ e ∈ L, Cable.Names (l e) (f e).2.1) :
    Copies ((L : Multiset (Label q.final.card)).map l) ((L.map f).map (·.2.1)) := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    exact .add (ok a (List.mem_cons_self ..)) (ih (fun e h => ok e (List.mem_cons_of_mem _ h)))

theorem extract_spec (best : Cash.Optimal S T l) (printed : Listed S T l D)
    (hk : reads n K = J) :
    Codes (copies (q.portion T J) l,0) (extractKit n K D).2 ∧
    ((extractKit n K D).1:ℝ) = ∑ a ∈ q.portion T J, charge S (l a) := by
  obtain ⟨I,f,nd,rfl,rfl,ok⟩ := printed
  let L := I.filter (insideBlock n K ∘ f)
  have clean : L.Nodup := nd.filter _
  have mem (a) (ha : a ∈ L) : a ∈ I.toFinset :=
    List.mem_toFinset.mpr (List.mem_filter.mp ha).1
  have same : q.portion I.toFinset J = L.toFinset := by
    ext a
    rw [Region.Schedule.portion,mem_inter,List.mem_toFinset,List.mem_toFinset,List.mem_filter]
    exact and_congr_right fun ha =>
      (insideBlock_iff (ok a (List.mem_toFinset.mpr ha))
        (best.1.tree.sub (List.mem_toFinset.mpr ha)) hk).symm
  rw [same,extractKit,List.filter_map]
  constructor
  · refine ⟨?_,.nil⟩
    change Copies (copies L.toFinset l) ((L.map f).map (·.2.1))
    rw [copies,List.toFinset_val,List.dedup_eq_self.mpr clean]
    exact copies_list L f (fun a ha => (ok a (mem a ha)).names)
  change (↑(((L.map f).map (·.2.2)).sum : ℚ) : ℝ) = _
  rw [rat_sum,List.map_map,List.map_map,List.sum_toFinset _ clean]
  exact congrArg List.sum (List.map_congr_left (fun a ha => (ok a (mem a ha)).amount))

structure Certificate (S : q.PriceSeed) (J : Finset (Piece n))
    (T : Labels q.final.card) (l : Label q.final.card → Label n) (bid : ℚ × Basis.Slip) : Prop where
  legal : q.OnTree T J l
  coded : Codes (copies T l,0) bid.2
  amount : (bid.1:ℝ) = ∑ e ∈ T, charge S (l e)
  optimal : ∀ {Y k}, q.OnTree Y J k → (bid.1:ℝ) ≤ ∑ e ∈ Y, charge S (k e)

theorem issue_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hk : reads n K = J) (hj : J ∈ q.blocks.blocks) :
    ∃ T l, Certificate S J T l (issue z K) := by
  rcases z with ⟨⟨⟨⟨⟨m,cs,xs⟩,s⟩,F⟩,P⟩,M⟩
  change m = n at sz
  subst m
  obtain ⟨T,l,best,printed⟩ := printTree_spec h
  obtain ⟨coded,amount⟩ := extract_spec best printed hk
  exact ⟨_,_,local_tree best hj,coded,amount,fun tree =>
    amount.trans_le (local_best best tree)⟩

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.issue_spec

