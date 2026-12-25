import CloudFlexWiringSheet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Every positive request is dispatched with its actual amount -/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex Flex.Measure
set_option maxHeartbeats 2300000
set_option maxRecDepth 9200

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {i : Fin L.m} {Z : SiteRequests L} {A : ExtraAttachments L}
  {a : Fin L.m → ℝ} {S : Fin L.m → Measure.Entry}

namespace SiteRates

def primaryAt (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (i : Fin L.m) (U : Piece (n+1)) (hu : U ∈ (L.step i).ends) : List (Request Z a A) :=
  if h : 0 < Z.pool i U then [.inl (.inl (.inl ⟨i,⟨some U,hu,h⟩⟩))] else []

def supplementalAt (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (i : Fin L.m) (U : Piece (n+1)) : List (Request Z a A) :=
  if h : 0 < A.out i U then [.inl (.inr ⟨(i,U),h⟩)] else []

def witnessAt (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (i : Fin L.m) : List (Request Z a A) :=
  if h : 0 < Z.witness i then [.inl (.inl (.inl ⟨i,⟨none,h⟩⟩))] else []

def farAt (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (i : Fin L.m) : List (Request Z a A) :=
  if h : 0 < a i then [.inl (.inl (.inr ⟨i,h⟩))] else []

def dormantAt (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (i : Fin L.m) : List (Request Z a A) :=
  if h : Cheap.support L i then [.inr ⟨i,h⟩] else []

def rows (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (i : Fin L.m) : List (Request Z a A) :=
  primaryAt Z a A i (L.U i) (mem_insert_self ..) ++
  primaryAt Z a A i (L.V i) (mem_insert_of_mem (mem_singleton_self _)) ++
  witnessAt Z a A i ++ farAt Z a A i ++ supplementalAt Z a A i (L.U i) ++
  supplementalAt Z a A i (L.V i) ++ dormantAt Z a A i

theorem rows_full {I : List (Fin L.m)} (hi : ∀ i, i ∈ I)
    {H : Z.Selection} (ha : A.Valid H) (j : Request Z a A) :
    j ∈ I.flatMap (rows Z a A) := by
  rcases j with ((⟨i,⟨_|U,hp⟩⟩|⟨i,hp⟩)|⟨⟨i,U⟩,hp⟩)|⟨i,hp⟩ <;>
    refine List.mem_flatMap.mpr ⟨i,hi _,?_⟩ <;> simp only [rows,List.mem_append]
  · have pos : 0 < Z.witness i := hp
    simp [witnessAt,pos]
  · have pos : 0 < Z.pool i U := hp.2
    rcases mem_insert.mp hp.1 with h|h
    · change U = L.U i at h
      subst U
      simp [primaryAt,pos]
    have hv : U = L.V i := mem_singleton.mp h
    subst U
    simp [primaryAt,pos]
  · simp [farAt,hp]
  · have pos : 0 < A.out i U := hp
    rcases mem_insert.mp (ha.active _ _ (.inl pos)).2 with h|h
    · change U = L.U i at h
      subst U
      simp [supplementalAt,pos]
    have hv : U = L.V i := mem_singleton.mp h
    subst U
    simp [supplementalAt,pos]
  · simp [dormantAt,hp]

theorem rows_eq (h : SiteRates Z a A S) (i : Fin L.m) :
    dispatch (S i) = (rows Z a A i).map (menu S) := by
  simp only [dispatch,positiveTicket,rows,List.map_append,primaryAt,supplementalAt,
    witnessAt,farAt,dormantAt,h.dormant i,h.left i,h.right i,h.far i,
    h.witness i,h.leftExtra i,h.rightExtra i]
  have single {P : Prop} [Decidable P] (f : P → Request Z a A) (b : Ticket)
      (ok : ∀ hp, menu S (f hp) = b) :
      (if P then [b] else []) = (if hp : P then [f hp] else []).map (menu S) := by
    by_cases hp : P <;> simp only [hp,ite_true,ite_false,dite_true,dite_false,
      List.map_cons,List.map_nil,ok]
  repeat' first | apply congrArg₂ List.append | apply single
  all_goals intro hp
  all_goals simp [menu,sourceSlot,uv_ne L i]

theorem dispatch_eq (h : SiteRates Z a A S) (I : List (Fin L.m)) :
    (I.map S).flatMap dispatch = (I.flatMap (rows Z a A)).map (menu S) := by
  rw [List.flatMap_map,List.map_flatMap]
  exact List.flatMap_congr fun i _ => h.rows_eq i

end SiteRates
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.SiteRates.rows_full
#print axioms Reservations.Paper.Attach.SiteRates.dispatch_eq
