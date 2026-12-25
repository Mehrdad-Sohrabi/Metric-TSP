import CloudJointChosen
import CloudJointPort
import CloudJointRedeem
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Certificates from the compiled anchor, cable and test records -/
noncomputable section
namespace Reservations.Paper.Cable.Pins
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Assembly.Discount.Cutoff.Quotient.Listing
open Flex Market Paths.Graphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 9700
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {i : Fin L.m} {w : Contact}
  {U : Piece (n+1)} (raw : Raw L i U w) (endAt : U ∈ (L.step i).ends)

include raw endAt in
theorem winnerEdge_spec (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i U (anchorMass L i)) :
    Names (L.anchorLink (L.final_sub _ _ X.final)) (winnerEdge w) := by
  let E := L.contactEdges i U X.A
  let e := L.anchorLink (L.final_sub _ _ X.final)
  let g := vector (n+1) w.1.1.2.1
  have ranked (f h) : g f ≤ g h ↔ c f ≤ c h := by
    unfold g
    rw [←Rat.cast_le (K:=ℝ),vector_cast,vector_cast,raw.costs]
  have eq : cheapest g E e = cheapest c E e :=
    winner_ranked (fun p => OrderDual.toDual (g p)) (fun p => OrderDual.toDual (c p))
      Scan.number Scan.number_inj E e (fun p q => ranked q p)
  rw [L.anchorLink_eq _ e,←eq]
  exact low_spec (winner_spec raw endAt far full X).labels
    (L.contact_nonempty (L.final_sub _ _ X.final)) e

theorem label_set {u : Fin (n+1)} (data : Raw L i U w) :
    u.val ∈ w.2.flatten ↔ ∃ K ∈ L.finalContactsAt i U, u ∈ K := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨Y,hY,p⟩
    obtain ⟨K,hK,h⟩ := data.classes.valid _ hY
    exact ⟨K,hK,(h u).mp p⟩
  rintro ⟨K,hK,p⟩
  obtain ⟨Y,hY,h⟩ := data.classes.complete K hK
  exact ⟨Y,hY,(h u).mpr p⟩

include raw endAt in
theorem city_set (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i U (anchorMass L i)) (y : Fin (n+1)) :
    y.val ∈ cities w ↔ ∃ Y : L.Anchor i U (anchorMass L i), y ∈ Y.A := by
  rw [cities,(winner_spec raw endAt far full X).key,unmask_spec]
  refine ⟨fun h => ⟨X,h⟩,?_⟩
  rintro ⟨Y,h⟩
  have same : X.A = Y.A := (anchor_exists far full endAt).unique ⟨X.final,X.heavy⟩
    ⟨Y.final,Y.heavy⟩
  exact same.symm ▸ h

variable {T : Labels (n+1)}
  {W : Realized L T} {B : Batch W} {code : ℤ ↪ ℕ}
  {j : Fin B.sites.card} {p : Port} {F : Finset (Fin L.m)}

structure Spec (B : Batch W) (code : ℤ ↪ ℕ) (F : Finset (Fin L.m))
    (j : Fin B.sites.card) (p : Port) : Prop where
  number : p.1.1 = j.val
  rank : p.1.2.1 = (B.pick j).val
  level : p.1.2.2 = code (L.site (B.pick j)).level
  face : p.2.1 = true ↔ B.pick j ∈ F
  mate : Names (W.plan.a (B.pick j)) p.2.2.1.1
  second : Names (W.plan.b (B.pick j)) p.2.2.1.2.1
  alt : Names (W.plan.alt (B.pick j)) p.2.2.1.2.2
  principal : Side (L.C (B.pick j)) p.2.2.2.1
  left : Raw L (B.pick j) (L.U (B.pick j)) (lhs p)
  right : Raw L (B.pick j) (L.V (B.pick j)) (rhs p)

namespace Spec
variable (ok : Spec B code F j p) (full : ∀ R, (L.localPlan R).Full)
include ok

theorem leftLink : Names (B.leftLink full j) (winnerEdge (lhs p)) :=
  winnerEdge_spec ok.left (mem_insert_self ..) (B.inc _ (B.mem j)) (full _) (B.first full j)

theorem rightLink : Names (B.rightLink full j) (winnerEdge (rhs p)) :=
  winnerEdge_spec ok.right (mem_insert_of_mem (mem_singleton_self _))
    (B.inc _ (B.mem j)) (full _) (B.second full j)

theorem arc : Records {B.ext full (B.pick j)} (wire p).2.2.2 := by
  let X := B.first full j
  let Y := B.second full j
  have xl := (L.live_cell (L.final_live (i:=B.pick j) (mem_filter.mp X.final).2)).1.nonempty
  have yl := (L.live_cell (L.final_live (i:=B.pick j) (mem_filter.mp Y.final).2)).1.nonempty
  have u := firstCity_spec ok.left (mem_insert_self ..) (B.inc _ (B.mem j)) (full _) X xl
  have v := firstCity_spec ok.right (mem_insert_of_mem (mem_singleton_self _))
    (B.inc _ (B.mem j)) (full _) Y yl
  intro a b
  change (a.val,b.val) ∈ [(firstCity (lhs p),firstCity (rhs p)),
    (firstCity (rhs p),firstCity (lhs p))] ↔ _
  rw [u,v,B.ext_min full j]
  simp only [X,Y,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
    mem_singleton,Sym2.eq_iff,Fin.ext_iff]

theorem cardAt : B.CardAt full j (card p) := by
  have join {A C : Piece (n+1)} {u v : City} (a : Side A u) (b : Side C v) :
      Side (A ∪ C) (u ++ v) := by
    intro k
    rw [List.mem_append,a,b,mem_union]
  exact ⟨ok.number,
    ⟨ok.leftLink full,ok.left.member,marked_spec ok.left (mem_insert_self ..)⟩,
    ⟨ok.rightLink full,ok.right.member,marked_spec ok.right (mem_insert_of_mem (mem_singleton_self _))⟩,
    ⟨ok.mate,ok.left.member,Receipt.pairs_spec ok.left.member (join ok.right.member ok.principal)⟩,
    ⟨ok.mate,ok.right.member,Receipt.pairs_spec ok.right.member (join ok.left.member ok.principal)⟩⟩

end Spec
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.Spec.arc
#print axioms Reservations.Paper.Cable.Pins.Spec.cardAt
