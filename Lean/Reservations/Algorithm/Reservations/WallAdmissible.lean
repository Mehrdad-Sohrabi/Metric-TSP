import Reservations.HeadWitness
import Reservations.SpecialHeads
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8. A deficient test in the retained diagram is admissible in
the original cities. This includes every disjoint original cell, even
one that was discarded, because its children are connected away from
the deleted wall in the virtual tree. -/
noncomputable section
namespace Reservations.Laminar.WallCut
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 530000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

theorem old_side (hx : x ∈ subtourLP n) {root : Fin n} {D A : Piece n} (hr : root ∉ D)
    (h : Admissible.Side (splitPoint x root) (Family.lift D) (Fin.last n) (Family.lift A)) :
    Admissible.Side x D root A := by
  have small : Twins.incoming x root 1 (Family.lift A) (Family.lift D ∪ Family.lift A) < 1 := by
    rw [Twins.incoming_eq x root 1 h.root,one_mul]
    exact h.small
  have ht : Fin.last n ∉ Family.lift D ∪ Family.lift A :=
    fun t => (mem_union.mp t).elim (Family.last_not D) h.root
  have away : root ∉ A := fun ha =>
    Twins.deficient_avoids_root hx root le_rfl ht small
      (Family.mem_lift.mpr ⟨root,ha,rfl⟩)
  refine ⟨?_,?_,away,?_⟩
  · obtain ⟨u,hu⟩ := h.ne
    obtain ⟨v,hv,_⟩ := Family.mem_lift.mp hu
    exact ⟨v,hv⟩
  · exact disjoint_left.mpr fun u hu hv =>
      disjoint_left.mp h.off (Family.mem_lift.mpr ⟨u,hu,rfl⟩) (Family.mem_lift.mpr ⟨u,hv,rfl⟩)
  have image (B : Piece n) : Family.lift B = B.image Fin.castSucc := by
    ext u
    rw [Family.mem_lift,mem_image]
  rw [image A,image D,union_comm,← image_union,Twins.incoming_old x 1 away hr,one_mul] at small
  rwa [union_comm D A]

section Inner
variable (L : Family n) {q : L.Node}

def inner (S : Finset (L.Child q)) := S.biUnion fun e => e.val.val

theorem lift_inner (S : Finset (L.Child q)) :
    Family.lift (inner L S) = L.cells.expand S := by
  ext u
  rw [Family.mem_lift,Hierarchy.Cells.expand,mem_biUnion]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨e,he,hu⟩ := mem_biUnion.mp hv
    exact ⟨e,he,Family.mem_lift.mpr ⟨v,hu,rfl⟩⟩
  rintro ⟨e,he,hu⟩
  obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hu
  exact ⟨v,mem_biUnion.mpr ⟨e,he,hv⟩,rfl⟩

theorem child_sub (e : L.Child q) : e.val.val ⊆ q.val :=
  L.le_iff.mp (L.mem_children.mp e.property).1.le

theorem inner_sub (S : Finset (L.Child q)) : inner L S ⊆ q.val := by
  intro u hu
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hu
  exact child_sub L e he

theorem parent_minimal (w : L.Child q) {B : Piece n}
    (hb : B ∈ L.sets) (hs : w.val.val ⊂ B) : q.val ⊆ B := by
  rcases L.laminar _ q.property _ hb with sub|sub|dis
  · exact sub
  · by_contra bad
    exact (L.mem_children.mp w.property).2 ⟨B,hb⟩ (L.lt_iff.mpr hs)
      (L.lt_iff.mpr ⟨sub,bad⟩)
  obtain ⟨u,hu⟩ := L.ne _ w.val.property
  exact (disjoint_left.mp dis (child_sub L w hu) (hs.1 hu)).elim

end Inner

variable (hn : 0 < n) {K : Piece n → Prop} {top : K univ} {single : ∀ v, K {v}}
local notation "F" => Ret d hn K top single
variable {C : ChildTrees d} {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn K top single)}
  (hs : HeadSpec hn C heads) (ht : IsKruskal (-c) T) (hc : IsMetric c)
  {q : (Ret d hn K top single).Node} (w : (Ret d hn K top single).Child q)
  (S : Finset ((Ret d hn K top single).Child q))

include hs ht hc in
theorem unbroken (near : ∀ a ∈ S, ∀ e, virtualAdj heads q a e → e ∈ insert w S)
    {B : Piece n} (hb : B ∈ (ofBands d hn).sets) (off : Disjoint B w.val.val) :
    B ⊆ inner (F) S ∨ B ⊆ (w.val.val ∪ inner (F) S)ᶜ := by
  by_cases cross : ∃ u ∈ B, u ∈ inner (F) S
  swap
  · exact .inr fun u hu => mem_compl.mpr fun h =>
      (mem_union.mp h).elim (disjoint_left.mp off hu) (fun t => cross ⟨u,hu,t⟩)
  left
  obtain ⟨u,hu,hA⟩ := cross
  have huq := inner_sub (F) S hA
  have hq : q.val ∈ (ofBands d hn).sets := (mem_filter.mp q.property).1
  have inside : B ⊆ q.val := by
    rcases (ofBands d hn).laminar _ hb _ hq with sub|sub|dis
    · exact sub
    · obtain ⟨v,hv⟩ := (F).ne _ w.val.property
      exact (disjoint_left.mp off (sub (child_sub (F) w hv)) hv).elim
    exact (disjoint_left.mp dis hu huq).elim
  have free : B ⊆ w.val.valᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp off h)
  have intact : ∀ e : (F).Child q, (e.val.val ∩ w.val.valᶜ).Nonempty →
      e.val.val ⊆ w.val.valᶜ := by
    intro e hit
    obtain ⟨v,hv⟩ := hit
    obtain ⟨he,hw⟩ := mem_inter.mp hv
    have ne : e.val ≠ w.val := fun eq => (mem_compl.mp hw) (eq ▸ he)
    exact fun _ h => mem_compl.mpr (disjoint_left.mp ((F).children_disjoint e.2 w.2 ne) h)
  rcases (mem_ofBands d hn).mp hb with ⟨i,hcell⟩|h|⟨v,h⟩
  · obtain ⟨a,ha,hau⟩ := mem_biUnion.mp hA
    intro v hv
    obtain ⟨b',loc⟩ := (F).cells_partition q ⟨w⟩ v.castSucc
      (Family.mem_lift.mpr ⟨v,inside hv,rfl⟩)
    have hbv : v ∈ b'.val.val := by
      obtain ⟨t,ht',he⟩ := Family.mem_lift.mp (((F).found q _ b').mp loc)
      exact Fin.castSucc_inj.mp he ▸ ht'
    have path := conn_gen hn hs ht hc q _ intact i B hcell inside free a b'
      ⟨u,mem_inter.mpr ⟨hau,hu⟩⟩ ⟨v,mem_inter.mpr ⟨hbv,hv⟩⟩
    have walk : ∀ e : (F).Child q,
        Relation.ReflTransGen (fun f g => virtualAdj heads q f g ∧
          f.val.val ⊆ w.val.valᶜ ∧ g.val.val ⊆ w.val.valᶜ) a e → e ∈ S := by
      intro e p
      induction p with
      | refl => exact ha
      | tail _ step ih =>
        rcases mem_insert.mp (near _ ih _ step.1) with eq|h
        · obtain ⟨z,hz⟩ := (F).ne _ w.val.property
          have hh := step.2.2
          rw [eq] at hh
          exact ((mem_compl.mp (hh hz)) hz).elim
        exact h
    exact mem_biUnion.mpr ⟨b',walk b' path,hbv⟩
  · obtain ⟨v,hv⟩ := (F).ne _ w.val.property
    subst B
    exact (disjoint_left.mp off (mem_univ _) hv).elim
  · intro v' hv'
    subst B
    have eq : v' = u := (mem_singleton.mp hv').trans (mem_singleton.mp hu).symm
    rwa [eq]

include hs ht hc in
theorem admissible_inner {root : Fin n} (hx : x ∈ subtourLP n) (hr : root ∉ w.val.val)
    (near : ∀ a ∈ S, ∀ e, virtualAdj heads q a e → e ∈ insert w S)
    (side : Admissible.Side (splitPoint x root) (Family.lift w.val.val)
      (Fin.last n) ((F).cells.expand S)) :
    HeadTripod.Witness.admissible (d:=d) hn root (aboveKeep K w.val.val)
      w.val.val (inner (F) S) := by
  rw [← lift_inner] at side
  refine ⟨old_side hx hr side,?_,fun A ha off => unbroken hn hs ht hc w S near ha off⟩
  intro B hb above seen
  have held := (aboveKeep_above ((F).ne _ w.val.property) above).mp seen
  exact (inner_sub (F) S).trans (parent_minimal (F) w (mem_filter.mpr ⟨hb,held⟩) above)

/-- The two sides of an original cut are also the two sides of the
lifted test. No copy of the split root occurs on the inside. -/
theorem lift_sides {U V : Piece n} (si : U ⊆ inner (F) S)
    (so : V ⊆ (w.val.val ∪ inner (F) S)ᶜ) :
    Family.lift U ⊆ (F).cells.expand S ∧
      Family.lift V ⊆ (Family.lift w.val.val ∪ (F).cells.expand S)ᶜ := by
  rw [← lift_inner]
  refine ⟨Family.lift_sub.mpr si,?_⟩
  intro y hy
  obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hy
  apply mem_compl.mpr
  intro h
  apply mem_compl.mp (so hv)
  rcases mem_union.mp h with h|h
  · obtain ⟨a,ha,e⟩ := Family.mem_lift.mp h
    exact mem_union_left _ (Fin.castSucc_inj.mp e ▸ ha)
  obtain ⟨a,ha,e⟩ := Family.mem_lift.mp h
  exact mem_union_right _ (Fin.castSucc_inj.mp e ▸ ha)

end Reservations.Laminar.WallCut
#print axioms Reservations.Laminar.WallCut.admissible_inner
