import CloudKeepInput
import CloudKeepCorrect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness from the original hierarchy, schedule and landing shares -/
noncomputable section
namespace Reservations.Paper.Keep
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {M : d.Schedules hx} {H : Layout} {C : ChildTrees d} {P : d.Region} {G : Flex.Tree}
  {σ : Equiv.Perm (Fin P.children.card)}

theorem removed_iff (hm : Coverage M H) (D : Finset (Fin n)) :
    (∃ V ∈ removed H, decode n V = D) ↔ D ∈ M.removals := by
  simp only [removed,List.mem_flatMap,Bands.Schedules.removals,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨V,⟨a,ha,hV⟩,rfl⟩
    obtain ⟨i,_,hi⟩ := hm.sound a ha
    refine ⟨i,?_⟩
    rw [← hi]
    simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at hV
    simp only [Region.Step.ends,interpret,mem_insert,mem_singleton]
    exact hV.imp (congrArg (decode n)) (congrArg (decode n))
  rintro ⟨i,hD⟩
  obtain ⟨a,ha,_,hi⟩ := hm.complete i
  rw [← hi] at hD
  simp only [Region.Step.ends,interpret,mem_insert,mem_singleton] at hD
  rcases hD with rfl|rfl
  · exact ⟨_,⟨a,ha,List.mem_cons_self ..⟩,rfl⟩
  exact ⟨_,⟨a,ha,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,rfl⟩

theorem stays_iff (hm : Coverage M H) (D : Node) :
    stays n (removed H) D = true ↔ decode n D ∉ M.removals := by
  simp only [stays,Bool.not_eq_true',← Bool.not_eq_true,existsHit_iff,Flex.equalCity_iff,
    SmallCut.members_decode,← removed_iff hm,eq_comm (a:=decode n D)]

theorem tree_get (hG : Flex.Numbered C P G σ) (i : ℕ) (hi : i < G.1.length) :
    decode n G.1[i] = P.kid (σ ⟨i,hG.size ▸ hi⟩) := by
  have h := hG.labels ⟨i,hG.size ▸ hi⟩
  simpa only [SmallCut.members_decode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using h

theorem remaining_spec (hm : Coverage M H) (hG : Flex.Numbered C P G σ) :
    let V := survivors n (removed H) G
    family n V = (HeadTripod.remaining M P).image P.kid ∧ (V.map (decode n)).Nodup := by
  have nd : (G.1.map (decode n)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j eq
    dsimp only at eq
    simp only [List.getElem_map,tree_get hG] at eq
    exact Fin.ext (congrArg (fun i : Fin P.children.card => i.val) (σ.injective (P.kid_inj eq)))
  refine ⟨?_,nd.sublist (List.filter_sublist.map _)⟩
  ext D
  rw [mem_family,mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨ug,on⟩ := List.mem_filter.mp hu
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ug
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,?_⟩,(tree_get hG i hi).symm⟩
    rw [← tree_get hG i hi]
    exact (stays_iff hm _).mp on
  rintro ⟨j,hi,rfl⟩
  obtain ⟨i,rfl⟩ := σ.surjective j
  have lt : i.val < G.1.length := hG.size.symm ▸ i.isLt
  have eq : decode n G.1[i.val] = P.kid (σ i) := tree_get hG i.val lt
  exact ⟨_,List.mem_filter.mpr ⟨List.getElem_mem lt,(stays_iff hm _).mpr
    (eq.symm ▸ (mem_filter.mp hi).2)⟩,eq⟩

end

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec n xs)}
    (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (C : ChildTrees d) (L M : d.Schedules (Near.feasible_gap hx))
    {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
    (r : Fin n) (m : Finset (Fin n) → ℝ)
    (hl : xs.length = (edgePairs n).length)

local notation "𝕗" => portionAt (T:=T) C L (metric_gap hc) hK
local notation "𝕨" => WallAudit.wall (T:=T) hn C L M (metric_gap hc) hK r m
local notation "Row" => Describes (T:=T) hn hc hx C L M hK r m

structure Original (e : Entry) (P : d.Region) : Prop where
  parent : decode n e.1 = P.P
  tree : ∃ σ, Flex.Numbered C P e.2.1 σ
  signals : Flex.Static hn C 𝕗 r P.P e.2.2.1
  incoming : (e.2.2.2:ℝ) = m P.P

local notation "Orig" => Original (T:=T) hn hc hx C L hK r m

structure Hierarchy (A : Register) : Prop where
  sound : ∀ e ∈ A, ∃ P, Orig e P
  complete : ∀ P : d.Region, r ∉ P.P → cutSum (edgeVec n xs) P.P ≤ 4 → ∃ e ∈ A, Orig e P

local notation "Registry" => Hierarchy (T:=T) hn hc hx C L hK r m
variable {H : Layout} (hm : Coverage M H)
local notation "P₀" => ((input c,xs),removed H)

include hn hc hx C T hK r hl in
theorem pole_list {P : d.Region} {D : Node} {V : Nodes} (hD : decode n D = P.P)
    (hv : family n V = (HeadTripod.remaining M P).image P.kid)
    (hu : (V.map (decode n)).Nodup) :
    Flex.Poles P (WallAudit.poles M P) (largeList (((input c,xs),D),V)) := by
  have eq := poles_spec (T:=T) hn hc hx C M hK r [] P hl D hD V hv hu
  dsimp only at eq
  rw [WallAudit.poles_eq] at eq
  refine ⟨eq.2,?_,?_⟩
  · intro q hq
    rw [SmallCut.members_decode]
    obtain ⟨i,hi,h⟩ := mem_image.mp (eq.1 ▸ decode_mem n hq)
    exact ⟨i,hi,h.symm⟩
  intro i hi
  have h := mem_image_of_mem P.kid hi
  rw [← eq.1,mem_family] at h
  simpa only [SmallCut.members_decode] using h

include hl hm in
theorem expand_spec {P : d.Region} {e : Entry} (h : Orig e P) :
    (∀ q ∈ expand P₀ e, ∃ S : WallSplit C P.P, Row q S) ∧
    (∀ S : WallSplit C P.P, WallAudit.selected C M S → ∃ q ∈ expand P₀ e, Row q S) := by
  obtain ⟨σ,tree⟩ := h.tree
  have hv := remaining_spec hm tree
  have hp := pole_list (T:=T) hn hc hx C M hK r hl h.parent hv.1 hv.2
  have opt := tree.options_spec hp
  have flag : stays n (removed H) e.1 = decide (P.P ∉ M.removals) := by
    rw [Bool.eq_iff_iff,stays_iff hm,decide_eq_true_eq,h.parent]
  have cuts := tree.cuts_for
  simp only [expand,normalize_input,Prim.cities_correct,Flex.bundle]
  constructor
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    obtain ⟨a,b,he,ne,hcut,hpath⟩ := opt.1 t ht
    exact ⟨⟨P,rfl,a,b,he,ne⟩,h.parent,hv.1,hv.2,h.signals,⟨Flex.remap σ,cuts,hcut⟩,hpath,flag,h.incoming⟩
  rintro ⟨R,eq,a,b,he,ne⟩ path
  have ep := Bands.Region.P_injective eq
  subst R
  obtain ⟨t,ht,hcut⟩ := opt.2 a b he ne path
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,rfl⟩,
    h.parent,hv.1,hv.2,h.signals,⟨Flex.remap σ,cuts,hcut⟩,path,flag,h.incoming⟩

include hl hm in
theorem deck_spec {A : Register} (registered : Registry A) :
    Faithful (T:=T) hn hc hx C L M hK r m (deck ((A,H),(((input c,s),xs),r.val))) := by
  constructor
  · intro q hq
    obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp hq
    obtain ⟨P,h⟩ := registered.sound _ he
    exact ⟨P.P,(expand_spec (T:=T) hn hc hx C L M hK r m hl hm h).1 q mem⟩
  rintro D off cut S path
  obtain ⟨P,rfl,a,b,adj,diff⟩ := S
  obtain ⟨e,he,h⟩ := registered.complete P off cut
  obtain ⟨q,hq,good⟩ := (expand_spec (T:=T) hn hc hx C L M hK r m hl hm h).2 ⟨P,rfl,a,b,adj,diff⟩ path
  exact ⟨q,List.mem_flatMap.mpr ⟨_,he,hq⟩,good⟩

include hl hm in
theorem solve_covers {A : Register} (registered : Registry A)
    (hs : (s:ℝ) = d.u) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃ row ∈ solve ((A,H),(((input c,s),xs),r.val)),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ D, D ∈ readFamily n row.2 ↔
        D ∈ (ofBands d hn).sets ∧ procKeep (edgeVec n xs) r 𝕨 z D :=
  run_covers (T:=T) hn hc hx C L M hK r m hl hs
    (deck_spec (T:=T) hn hc hx C L M hK r m hl hm (s:=s) registered) hz

end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.solve_covers
