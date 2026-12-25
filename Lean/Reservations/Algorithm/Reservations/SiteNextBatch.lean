import Reservations.SiteNextShores
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Displacing original final edges for a family of priced paths (§12.5)

Each path is given by a connected graph containing the anchors,
with distinct shores before the pool edges are added. A pool may
be used in the retained route of a later site. No displacement,
exchange plan, switching function or family of tests is required.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

namespace Route

structure Passage (L : d.Schedules hx) (i : Fin L.m) (E F : Labels (n+1)) : Prop where
  disjoint : Disjoint E F
  left : Joined E.val (L.U i)
  right : Joined E.val (L.V i)
  across : ∃ u v,
      (∀ A ∈ L.finalContactsAt i (L.U i), A ⊆ component E u) ∧
      (∀ Y : L.Anchor i (L.V i) (anchorMass L i), Y.A ⊆ component E v) ∧
      (support (E ∪ F).val).Reachable u v ∧ ¬ (support E.val).Reachable u v

def Fits (L : d.Schedules hx) (i : Fin L.m) (E F : Labels (n+1)) (e : Label (n+1)) : Prop :=
  ∃ X Y, Joined (E ∪ F.erase e).val X ∧ Joined (E ∪ F.erase e).val Y ∧
    (∀ A ∈ L.finalContactsAt i (L.U i), A ⊆ X) ∧
    (∀ Z : L.Anchor i (L.V i) (anchorMass L i), Z.A ⊆ Y) ∧ Links X Y e

theorem Passage.pick {E F : Labels (n+1)} (P : Passage L i E F) :
    ∃ e ∈ F, Fits L i E F e := by
  obtain ⟨u,v,first,last,h,no⟩ := P.across
  obtain ⟨e,he,links⟩ := choose h no
  have sub : E ⊆ E ∪ F.erase e := subset_union_left
  exact ⟨e,he,_,_,joined _ u,joined _ v,fun A ha => (first A ha).trans (Route.sub sub _),
    fun Z => (last Z).trans (Route.sub sub _),links⟩

structure Batch (W : Realized L T) (S : Finset (Fin L.m)) where
  kept : Fin L.m → Labels (n+1)
  pool : Fin L.m → Labels (n+1)
  available : ∀ i ∈ S, ∀ e ∈ kept i ∪ pool i, e ∈ W.plan.G
  endpoints : ∀ i ∈ S, ∀ e ∈ pool i, Realized.FinalLabel i e
  order : ∀ i ∈ S, ∀ j ∈ S, i < j → Disjoint (kept i ∪ pool i) (pool j)
  passage : ∀ i ∈ S, Passage L i (kept i) (pool i)

namespace Batch
variable {S : Finset (Fin L.m)} (B : Batch W S)

def edge (i : Fin L.m) : Label (n+1) :=
  if h : i ∈ S then (B.passage _ h).pick.choose else W.plan.a i

theorem chosen (hi : i ∈ S) :
    B.edge i ∈ B.pool i ∧ Fits L i (B.kept i) (B.pool i) (B.edge i) := by
  rw [edge,dite_eq_left hi]
  exact (B.passage _ hi).pick.choose_spec

theorem separate {i j : Fin L.m} (hi : i ∈ S) (hj : j ∈ S) (lt : i < j)
    {f : Label (n+1)} (hf : f ∈ B.kept i ∪ B.pool i) : f ≠ B.edge j :=
  fun eq => disjoint_left.mp (B.order i hi j hj lt) hf (eq.symm ▸ (B.chosen hj).1)

variable (good : ∀ i ∈ S, farClass L i)
def select : Selection W where
  sites := S
  edge := B.edge
  inc := good
  present := fun i hi => B.available i hi _ (mem_union_right _ (B.chosen hi).1)
  final := fun i hi => B.endpoints i hi _ (B.chosen hi).1
  distinct := by
    intro i hi j hj e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (B.separate hi hj lt (mem_union_right _ (B.chosen hi).1) e).elim
    · exact eq
    exact (B.separate hj hi gt (mem_union_right _ (B.chosen hj).1) e.symm).elim

variable (full : ∀ R, (L.localPlan R).Full)

theorem prior (j : Fin S.card) :
    let i := (B.select good).pick j
    ∀ e ∈ B.kept i ∪ (B.pool i).erase (B.edge i),
      e ∈ ((B.select good).family full).previous j := by
  intro i e he
  have hi : i ∈ S := (B.select good).mem j
  have hm : e ∈ B.kept i ∪ B.pool i := union_subset_union (Subset.refl _) (erase_subset ..) he
  apply (B.select good).before_edge full j (B.available i hi e hm)
  intro k hk lt
  rcases lt.eq_or_lt with eq|lt
  · subst k
    change e ≠ B.edge i
    rcases mem_union.mp he with h|h
    · exact fun eq => disjoint_left.mp (B.passage i hi).disjoint h (eq.symm ▸ (B.chosen hi).1)
    exact (mem_erase.mp h).1
  exact B.separate hi hk lt hm

theorem passes : (B.select good).Passes full := by
  intro j
  let i := (B.select good).pick j
  have hi : i ∈ S := (B.select good).mem j
  have sub := B.prior good full j
  have sub' : ∀ e ∈ (B.kept i).val, e ∈ ((B.select good).family full).previous j :=
    fun e he => sub e (mem_union_left _ he)
  obtain ⟨X,Y,x,y,h,k,l⟩ := (B.chosen hi).2
  exact (B.select good).shores full j (joined_mono (B.passage i hi).left sub')
    (joined_mono (B.passage i hi).right sub') (joined_mono x sub) (joined_mono y sub)
    h (k _) l

end Batch
end Route
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.Batch.passes
