import CloudSoftPool
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Complete finite scan of eligible, correctly priced directions -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exposure Paths.Graphic Bands Residual Region.Schedule SmallCut Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 2350000
set_option maxRecDepth 10500

def sites (n : ℕ) (L : List Item) := distinctCells n (L.map Prod.fst)
def conflict (t : Trail) (a u : Item) := Ribbon.adjacent t.1.1 t.1.2 (a.1,u.1)
def contact (v : Rate) (a u : Item) := equalCity v.1.1 a.1 u.1 || Measure.adjacent v (a.1,u.1)
def menu (p : Sections.Panel) (F mask : Cells) (es : Cable.Rows)
    (benefit : Item → Item → ℚ) : Polygon.Menu Item :=
  let v := p.1.1.1
  let t := ((v.1.1,p.2.2),p.2.1)
  let L := pool p F mask es
  let W := sites v.1.1 L
  ⟨L,W.length * (W.length+1),fun a => number v t W a.1,contact v,conflict t,benefit⟩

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

local notation "eligible₀" => Admitted q H J G (reads n F) (reads n mask)

theorem pool_iff (h : Context R cs xs s) (hd : reads n D = q.final) (hs : StepsFor q steps)
    (m : Lines n E K (q.indexed H) J) (hj : J ∈ q.cyclic)
    (sub : reads n F ⊆ q.final) (copies : Cable.Copies G es) (a : Item) :
    a ∈ pool r₀ F mask es ↔
      a ∈ triples K ∧ Live q H J eligible₀ (M a.1) (M a.2.1) (M a.2.2) := by
  rw [pool,List.mem_filter]
  refine and_congr_right fun ha => ?_
  obtain ⟨hu,hv,hw⟩ := (triples_iff _ _).mp ha
  have au := m.included hu
  have av := m.included hv
  have aw := m.included hw
  have hb := (mem_filter.mp hj).1
  simp only [available,Bool.and_eq_true,decide_eq_true_eq]
  rw [Sections.aim_iff h hd hs m.read m.presents hj au av]
  have check (opt : M a.2.1 ∈ q.options H J (M a.1)) :
      (Sections.admits (r₀,a.1,a.2.1) a.2.2 = true ↔
        Interior R.graph (q.indexed H) J (M a.1) (M a.2.1) (M a.2.2) ∧
        Residual.Testable R.graph (q.indexed H) J (M a.1) (M a.2.1) (M a.2.2)) ∧
      (amount r₀ a.1 = assessment p₀ a.1 a.2.1 ↔
        q.prize H J (M a.1) = q.testCredit (M a.1) (M a.2.1)) := by
    refine ⟨Sections.admits_iff (a:=(a.1,a.2.1)) h hd m.read m.presents hj au av
      (q.options_mem.mp opt).2.1 (q.options_sub opt) aw,?_⟩
    rw [←Rat.cast_inj (α:=ℝ),amount_eq h hd hs m hj au,assessment_eq h hd hb opt]
  have valid := accepted_iff (U:=a.1) (mask:=mask) h sub (q.blocks.sub _ hb au) copies
    (amount_eq h hd hs m hj au)
  constructor
  · rintro ⟨opt,adm,eq,yes⟩
    obtain ⟨t,u⟩ := (check opt).1.mp adm
    exact ⟨t,u,(q.options_mem.mp opt).2.1,(check opt).2.mp eq,valid.mp (eq.symm ▸ yes)⟩
  intro live
  have opt : M a.2.1 ∈ q.options H J (M a.1) := q.options_mem.mpr
    ⟨av,live.ordinary,_,live.interior,live.tested⟩
  have eq := (check opt).2.mpr live.exactCredit
  exact ⟨opt,(check opt).1.mpr ⟨live.interior,live.tested⟩,eq,eq ▸ valid.mpr live.ok⟩

theorem site_iff {W : Piece n} : W ∈ reads n (sites n L) ↔ ∃ a ∈ L, M a.1 = W := by
  rw [reads,List.mem_toFinset,sites,distinctCells,(distinct_spec n (L.map Prod.fst) [] (by simp)).2]
  simp only [List.map_map,List.mem_map,Function.comp_apply,List.map_nil,List.not_mem_nil,or_false]

theorem contact_iff (h : Context R cs xs s) (a u : Item) :
    contact v₀ a u = true ↔ M a.1 = M u.1 ∨ R.graph.Adj (M a.1) (M u.1) := by
  rw [contact,Bool.or_eq_true,equalCity_iff,h.adjacent_iff]

theorem roster (h : Context R cs xs s) (hd : reads n D = q.final) (hs : StepsFor q steps)
    (m : Lines n E K (q.indexed H) J) (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (nd : (K.map (members n)).Nodup) (sub : reads n F ⊆ q.final)
    (copies : Cable.Copies G es) (benefit : Item → Item → ℚ) :
    Roster q H J eligible₀ (menu r₀ F mask es benefit) := by
  let L := pool r₀ F mask es
  let W := sites n L
  let W' := reads n W
  have spec := pool_iff (mask:=mask) h hd hs m hj sub copies
  have sound (a : Item) (ha : a ∈ L) := ((spec a).mp ha).2
  have hit (a : Item) (ha : a ∈ L) : M a.1 ∈ W' := site_iff.mpr ⟨a,ha,rfl⟩
  have good : Soft.EligibleSites R.graph (q.indexed H) J W' := by
    intro V hv
    obtain ⟨a,ha,rfl⟩ := site_iff.mp hv
    exact ⟨_,_,(sound a ha).interior⟩
  have clean : K.Nodup := List.Nodup.of_map _ nd
  have le := q.indexed_le tree.sub
  have ns : (W.map (members n)).Nodup := (distinct_spec n (L.map Prod.fst) [] (by simp)).1
  obtain ⟨p,layout,eq⟩ := numbered h m (mem_filter.mp hj).2 le good ns
  have slot (a : Item) (ha : a ∈ L) :
      number v₀ t₀ W a.1 = p (M a.1) := eq _ (hit a ha)
  have link (a u : Item) (lt : p (M a.1) < p (M u.1))
      (e : contact v₀ a u = true ∨ contact v₀ u a = true) : R.graph.Adj (M a.1) (M u.1) := by
    have ne : M a.1 ≠ M u.1 := fun e => (ne_of_lt lt) (congrArg p e)
    rcases e with e|e
    · exact ((contact_iff h _ _).mp e).resolve_left ne
    exact (((contact_iff h _ _).mp e).resolve_left ne.symm).symm
  refine ⟨⟨(clean.product (clean.product clean)).filter _,?_,?_,?_⟩,sound,?_,?_,?_⟩
  · intro a ha
    change 0 < number v₀ t₀ W a.1 ∧ number v₀ t₀ W a.1 ≤ W.length * (W.length+1)
    exact (slot _ ha).symm ▸ layout.range _ (hit _ ha)
  · intro a _ u _ hard
    exact (contact_iff h _ _).mpr (.inr (le ((m.presents _ _).mp hard)))
  · intro a ha u hu b hb w hw au ub bw ab uw
    change number v₀ t₀ W a.1 < number v₀ t₀ W u.1 at au
    change number v₀ t₀ W u.1 < number v₀ t₀ W b.1 at ub
    change number v₀ t₀ W b.1 < number v₀ t₀ W w.1 at bw
    rw [slot _ ha,slot _ hu] at au
    rw [slot _ hu,slot _ hb] at ub
    rw [slot _ hb,slot _ hw] at bw
    exact layout.planar _ (hit _ ha) _ (hit _ hu) _ (hit _ hb) _ (hit _ hw)
      au ub bw (link _ _ (au.trans ub) ab) (link _ _ (ub.trans bw) uw)
  · intro V X Y live
    have listed (W) (hw : W ∈ J) : ∃ w ∈ K, M w = W := reads_iff.mp (m.read.symm ▸ hw)
    obtain ⟨v,hv,rfl⟩ := listed _ live.interior.inside
    obtain ⟨x,hx,rfl⟩ := listed _ (mem_erase.mp live.interior.flip.right.1).2
    obtain ⟨y,hy,rfl⟩ := listed _ (mem_erase.mp live.interior.right.1).2
    exact ⟨(v,x,y),(spec _).mpr ⟨(triples_iff _ _).mpr ⟨hv,hx,hy⟩,live⟩,rfl,rfl,rfl⟩
  · intro a ha u hu
    change number v₀ t₀ W a.1 = number v₀ t₀ W u.1 ↔ _
    rw [slot _ ha,slot _ hu]
    exact ⟨layout.inj _ (hit _ ha) _ (hit _ hu),congrArg p⟩
  exact fun a _ u _ => m.presents a.1 u.1

end
end Reservations.Paper.Ribbon

#print axioms Reservations.Paper.Ribbon.roster
