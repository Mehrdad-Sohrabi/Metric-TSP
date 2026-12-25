import CloudKeepQuoteBuy
import CloudKeepSearchTree
import CloudFlexBOutput
import Reservations.PathChordPrices
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Executable priority packet and child pair tests -/
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Grid
open Bands Region.Schedule SmallCut Flex Flex.Measure SimpleGraph Cable Attach
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

abbrev Tender := History × Ledger
abbrev Market := Tender × Sides

def locked (H : History) (D : Sides) :=
  (core H).filter (localLink H.1.1.1.1 (vertices H) (both D))

def bridge (H : History) (p : Index) :=
  let G := (vertices H,graph H)
  !(Flex.layer G p p.1 G.1.length).contains p.2 &&
    decide (Column.h ≤ pair H.1.1.1 (arc H p))

def licensed (H : History) (p : Index) :=
  !(heavy H (arc H p)) && (ordinary H (arc H p).1 && ordinary H (arc H p).2)

def offered (Z : Tender) (p : Index) : Lot :=
  ((Z.1.1.1,arc Z.1 p),Z.2,licensed Z.1 p)

def discount (Z : Tender) (p : Index) :=
  if bridge Z.1 p then 0 else capped (offered Z p)

def cost (Z : Tender) (p : Index) :=
  if heavy Z.1 (arc Z.1 p) then
    (if inside Z.1 (arc Z.1 p) then 1 else 0 - mean (offered Z p).1)
  else 0 - discount Z p

def bid (M : Market) :=
  let H := M.1.1
  Basis.packet (vertices H) (cost M.1) (graph H) (pool H) (locked H M.2)

def selected (M : Market) := (Attach.run (bid M)).filter increasing

def file (Z : Tender) (p : Index) : Row :=
  let h := heavy Z.1 (arc Z.1 p)
  let b := bridge Z.1 p
  ((arc Z.1 p,buy (offered Z p) (h || b)),(h,b),if h then 0 else discount Z p)

def emit (M : Market) := (selected M).map (file M.1)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {A : q.BlockTrees} {S : q.PriceSeed}
    {cs xs : List ℚ} {s : ℚ} {F : Cells} {P : List Location} {M : Ledger}
    {C : ChildTrees d} {D : Sides} {σ : Equiv.Perm (Fin q.final.card)}

local notation "ℍ" => ((((n,cs,xs),s),F),P)
local notation "ℤ₁" => (ℍ,M)

structure Info (S : q.PriceSeed) (H : History) (M : Ledger)
    (σ : Equiv.Perm (Fin q.final.card)) : Prop where
  ids : Reading q H σ
  status : Context R H.1.1.1.2.1 H.1.1.1.2.2 H.1.1.2
  final : reads n H.1.2 = q.final
  locations : StepsFor q H.2
  tracking : LedgerFor S H.1.1.2 M
  chords : S.chords = q.ordinaryChords

theorem lock_spec (h : Info S ℍ M σ) (hd : ReadsTree C D) (sub : A.lift ⊆ C.tree R) :
    Cable.Records (encoded σ (initial A)) (locked ℍ D) := by
  intro i j
  have core' := h.ids.core h.status h.final h.locations
  rw [locked,List.mem_filter,core',encoded_edge,encoded_edge,initial,mem_inter,and_comm
    (a:=s(σ i,σ j) ∈ A.all)]
  refine and_congr_right fun he => ?_
  have hi : R.kid (q.reinsert (σ i)) = q.U (σ i) := q.reinsert_eq _
  have hj : R.kid (q.reinsert (σ j)) = q.U (σ j) := q.reinsert_eq _
  rw [localLink_iff,h.ids.names i,h.ids.names j,← hi,← hj,all_sides hd]
  exact included sub (mem_filter.mp (mem_filter.mp he).1).1

variable {i j : Fin q.final.card}
local notation "r" => (i.val,j.val)
local notation "e" => s(σ i,σ j)

theorem seen_heavy (h : Info S ℍ M σ) :
    heavy ℍ (arc ℍ r) = true ↔ e ∈ q.heavyEdges :=
  heavy_test h.status h.final h.locations (h.ids.names i) (h.ids.names j)

theorem seen_core (h : Info S ℍ M σ) (he : e ∈ q.F) :
    inside ℍ (arc ℍ r) = true ↔ e ∈ internal q := by
  have hit := (h.ids.core h.status h.final h.locations i j)
  rw [core,List.mem_filter,(h.ids.rows h.status).1,encoded_edge,encoded_edge,and_iff_right he] at hit
  exact hit

theorem seen_sale (h : Info S ℍ M σ) (he : e ∈ q.F) : QuoteFor S e (offered ℤ₁ r) := by
  refine ⟨⟨rfl,h.status.metric,h.status.solution,h.status.level,
    ⟨σ i,σ j,rfl,h.ids.names i,h.ids.names j⟩,he⟩,h.tracking,?_⟩
  change licensed ℍ r = true ↔ e ∈ S.chords
  rw [h.chords,licensed,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,seen_heavy h,
    Bool.and_eq_true,ordinary_test h.status h.final h.locations,
    ordinary_test h.status h.final h.locations,ordinaryChords,mem_filter,mem_sdiff,and_iff_right he]
  change (_ ∧ members n ((vertices ℍ).getD i.val []) ∈ q.ordinary ∧
       members n ((vertices ℍ).getD j.val []) ∈ q.ordinary) ↔ _
  rw [h.ids.names,h.ids.names]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro ha k hk
    rcases Sym2.mem_iff.mp hk with rfl|rfl
    · exact ha.1
    exact ha.2
  exact fun ha => ⟨ha _ (Sym2.mem_iff.mpr (.inl rfl)),ha _ (Sym2.mem_iff.mpr (.inr rfl))⟩

theorem seen_bridge (h : Info S ℍ M σ) (he : e ∈ q.F) :
    bridge ℍ r = true ↔ e ∈ q.largeBridges := by
  let G := (edgeGraph q.F).deleteEdges {e}
  have adj (a b : Fin q.final.card) :
      Flex.adjacent (graph ℍ) r a.val b.val = true ↔ (G.comap σ).Adj a b := by
    change _ ↔ G.Adj (σ a) (σ b)
    have free : s(σ a,σ b) ∈ q.F → σ a ≠ σ b :=
      fun u h => (q.mem_F.mp u).ne (congrArg q.U h)
    rw [Flex.adjacent,Bool.and_eq_true,List.contains_iff_mem,(h.ids.rows h.status).1,
      encoded_edge,deleteEdges_adj,edgeGraph_adj,and_iff_left_of_imp free]
    simp only [Bool.and_eq_true,bne_iff_ne,Set.mem_singleton_iff,Sym2.eq_iff,
      ne_eq,Prod.mk.injEq,Equiv.apply_eq_iff_eq,Fin.ext_iff,not_or]
    tauto
  have reach := (reached (H:=(vertices ℍ,graph ℍ)) h.ids.size adj i j).trans
    (Iso.reachable_iff (φ:=Iso.comap σ G) (u:=i) (v:=j)).symm
  have mass : (pair (n,cs,xs) (arc ℍ r) : ℝ) = Incidence.mass x q.U e :=
    (seen_sale h he).mass
  rw [bridge,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,reach,
    largeBridges,mem_filter,and_iff_right he,isBridge_iff,decide_eq_true_eq]
  exact and_congr_right fun _ => by rw [← Rat.cast_le (K:=ℝ),mass]

theorem seen_discount (h : Info S ℍ M σ) (he : e ∈ q.F) :
    (discount ℤ₁ r : ℝ) = S.book.rate q.largeBridges paperStop e := by
  rw [discount]
  by_cases hb : e ∈ q.largeBridges
  · rw [ite_eq_left ((seen_bridge h he).mpr hb),Rat.cast_zero,Paths.Search.Book.rate,ite_eq_left hb]
  rw [ite_eq_right (mt (seen_bridge h he).mp hb)]
  exact (seen_sale h he).capped_eq hb

theorem seen_score (h : Info S ℍ M σ) : Priced σ q.F (score q S.book) (cost ℤ₁) := by
  intro i j he
  rw [cost,score]
  by_cases hg : s(σ i,σ j) ∈ q.heavyEdges
  · rw [ite_eq_left ((seen_heavy h).mpr hg),ite_eq_left hg]
    by_cases hi : s(σ i,σ j) ∈ internal q
    · rw [ite_eq_left ((seen_core h he).mpr hi),ite_eq_left hi,Rat.cast_one]
    rw [ite_eq_right (mt (seen_core h he).mp hi),ite_eq_right hi,Rat.cast_sub,Rat.cast_zero,
      zero_sub,(seen_sale h he).mean_eq S]
  rw [ite_eq_right (mt (seen_heavy h).mp hg),ite_eq_right hg,Rat.cast_sub,
    Rat.cast_zero,zero_sub,seen_discount h he]

theorem scan_output (h : Info S ℍ M σ) (hd : ReadsTree C D) (sub : A.lift ⊆ C.tree R) :
    ∃ Y, Result Y A S.book ∧ Enumerates (selected (ℤ₁,D)) σ Y := by
  obtain ⟨rows,bd⟩ := h.ids.rows h.status
  obtain ⟨Y,fit,eq⟩ := packet_result (seen_score h) q.F_sub (filter_subset _ _) initial_sub
    rows bd (h.ids.pool h.status h.final h.locations) (lock_spec h hd sub) h.ids.size
  refine ⟨Y,fit,?_⟩
  rw [selected,bid,eq]
  exact ⟨fun _ hm => rows_bounds (List.mem_filter.mp hm).1,fun a b => by
    rw [List.mem_filter,write_spec,encoded_edge,increasing,decide_eq_true_eq];rfl,
    (rows_nodup _).filter _⟩

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.scan_output
