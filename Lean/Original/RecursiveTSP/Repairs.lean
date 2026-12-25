import RecursiveTSP.ExteriorPlan
import RecursiveTSP.Hierarchy

/-!
# Construction of isolated repairs

Exchange each extra attachment for a cheap edge internal to one side.
A cut missed after the removal determines an exchange. If two such
cuts existed, their symmetric difference would not split the region,
so one exchange repairs all affected cuts.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Pricing
open scoped symmDiff

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {T : Labels n}

namespace Repairs

def internal (A : Shore n) (e : Sym2 (Fin n)) := ∀ v ∈ e, v ∈ A

def misses (S : Shore n) (D : Edges n) := ∀ e ∈ D, e ∉ cutEdges S

theorem cross (S : Shore n) (u v : Fin n) :
    s(u,v) ∈ cutEdges S ↔ ¬(u ∈ S ↔ v ∈ S) := by
  constructor
  · intro h hh
    obtain ⟨a,ha,b,hb,hab⟩ := mem_cutEdges_iff''.mp h
    rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (mem_compl.mp hb) (hh.mp ha)
    · exact (mem_compl.mp hb) (hh.mpr ha)
  · intro h
    by_cases hu : u ∈ S
    · exact mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr (fun hv => h (iff_of_true hu hv)),rfl⟩
    · have hv : v ∈ S := Classical.byContradiction fun hnv => h (iff_of_false hu hnv)
      exact mem_cutEdges_iff''.mpr ⟨_,hv,_,mem_compl.mpr hu,Sym2.eq_swap⟩

theorem xor_cross (A B : Shore n) (e : Sym2 (Fin n)) :
    e ∉ cutEdges (A ∆ B) ↔ (e ∈ cutEdges A ↔ e ∈ cutEdges B) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [cross, mem_symmDiff]
    tauto

theorem miss_internal {P S : Shore n} {e : Sym2 (Fin n)}
    (he : internal P e) (hs : NoSplit P S) : e ∉ cutEdges S := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [cross]
    exact not_not.mpr (hs u (he u (Sym2.mem_mk_left _ _)) v (he v (Sym2.mem_mk_right _ _)))

theorem misses.xor {A B : Shore n} {D : Edges n} (ha : misses A D) (hb : misses B D) :
    misses (A ∆ B) D :=
  fun e he => (xor_cross A B e).mpr (iff_of_false (ha e he) (hb e he))

/-- Remove all labels in D, buying at most one replacement per label.
C describes cuts avoiding the edges kept in the region. -/
theorem exchange {P U : Shore n} {t : ℝ} (ht : 0 ≤ t) (D : Labels n)
    (C : Shore n → Prop)
    (hx : ∀ A B, C A → C B → C (A ∆ B))
    (hconn : ∀ S, C S → misses S D.val → NoSplit P S)
    (hcheap : ∀ S, C S → ¬NoSplit P S →
      ∃ e ∈ cutEdges S, internal P e ∧ e ∉ cutEdges U ∧ c e ≤ t) :
    ∃ R : Edges n, cost c R ≤ t * D.card ∧
      (∀ e ∈ R, ¬e.IsDiag ∧ e ∉ cutEdges U) ∧
      ∀ S, C S → misses S R → NoSplit P S := by
  classical
  induction D using Finset.induction_on generalizing C with
  | empty =>
    refine ⟨0, by simp [cost], by simp, ?_⟩
    exact fun S h _ => hconn S h (by simp [misses])
  | @insert e D he ih =>
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have force (S) (hs : C S) (hm : misses S D.val) (hp : ¬NoSplit P S) : e ∈ cutEdges S := by
      by_contra hn
      apply hp (hconn S hs ?_)
      rw [insert_val_of_notMem he]
      intro f hf
      rcases Multiset.mem_cons.mp hf with rfl | hf
      · exact hn
      · exact hm f hf
    by_cases h : ∀ S, C S → misses S D.val → NoSplit P S
    · obtain ⟨R,hr,hn,hc⟩ := ih C hx h hcheap
      exact ⟨R,hr.trans (le_add_of_nonneg_right ht),hn,hc⟩
    push Not at h
    obtain ⟨A,ha,hm,hp⟩ := h
    obtain ⟨f,hfa,hfp,hfu,hfc⟩ := hcheap A ha hp
    let C' := fun S => C S ∧ f ∉ cutEdges S
    have hx' : ∀ A B, C' A → C' B → C' (A ∆ B) :=
      fun A B l r => ⟨hx A B l.1 r.1, (xor_cross A B f).mpr (iff_of_false l.2 r.2)⟩
    have hc' : ∀ S, C' S → misses S D.val → NoSplit P S := by
      intro S hs hh
      by_contra hsplit
      have hns : NoSplit P (A ∆ S) := by
        apply hconn _ (hx A S ha hs.1)
        rw [insert_val_of_notMem he]
        intro g hg
        rcases Multiset.mem_cons.mp hg with rfl | hg
        · exact (xor_cross _ _ _).mpr (iff_of_true (force A ha hm hp) (force S hs.1 hh hsplit))
        · exact hm.xor hh g hg
      exact hs.2 (((xor_cross _ _ _).mp (miss_internal hfp hns)).mp hfa)
    obtain ⟨R,hr,hn,hc⟩ := ih C' hx' hc' (fun S hs => hcheap S hs.1)
    refine ⟨R + {f}, ?_, ?_, ?_⟩
    · rw [cost_add, show cost c {f} = c f by simp [cost]]
      exact add_le_add hr hfc
    · intro g hg
      rcases Multiset.mem_add.mp hg with h | h
      · exact hn _ h
      obtain rfl := Multiset.mem_singleton.mp h
      exact ⟨(mem_filter.mp (cutEdges_subset_edgeFinset'' A hfa)).2,hfu⟩
    · intro S hs hh
      exact hc S ⟨hs,hh f (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))⟩
        (fun g hg => hh g (Multiset.mem_add.mpr (.inl hg)))

end Repairs

open Repairs
variable {H : LaminarTree n}

/-- One eligible site. The nonarticulation test asks that each side
can be connected at prices at most 1.0046 times the region price.
It is expressed by the equivalent cut condition. -/
structure Site (c x : Sym2 (Fin n) → ℝ) (T : Labels n) (H : LaminarTree n) where
  P : Shore n
  U : Shore n
  s : ℝ
  child : H.Child U P
  floor : 0 ≤ s
  low : ∀ e ∈ cutEdges U, e ∉ cutEdges P → s ≤ c e
  ext : (∑ e ∈ cutEdges U ∩ cutEdges P, x e) ≤ 0.8
  sole : (T.filter fun e => e ∈ cutEdges U ∩ cutEdges P).card = 1
  tree : ∀ S, ¬NoSplit P S → ∃ e ∈ T, internal P e ∧ e ∈ cutEdges S
  available : ∀ S, ¬(NoSplit U S ∧ NoSplit (P \ U) S) →
    ∃ e ∈ cutEdges S, internal P e ∧ e ∉ cutEdges U ∧ c e ≤ 1.0046 * s

namespace Site
variable (a : Site c x T H)

def links := T.filter fun e => e ∈ cutEdges a.U ∧ e ∉ cutEdges a.P

theorem ends {e} (he : e ∈ a.links) : internal a.P e := by
  obtain ⟨_, hu₀, hp⟩ := mem_filter.mp he
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hu₀
  have hu' := a.child.lt.1 hu
  have hv' : v ∈ a.P := (not_not.mp (mt (cross a.P u v).mpr hp)).mp hu'
  intro w hw
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact hu'
  · exact hv'

theorem exists_link : a.links.Nonempty := by
  have hns : ¬ NoSplit a.P a.U := by
    have hcard := a.sole
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (T.filter fun e =>
      e ∈ cutEdges a.U ∩ cutEdges a.P).card by omega)
    obtain ⟨u,hu,-⟩ := mem_cutEdges_iff''.mp (mem_inter.mp (mem_filter.mp he).2).1
    intro h
    exact a.child.lt.2 (fun _ hv => (h u (a.child.lt.1 hu) _ hv).mp hu)
  obtain ⟨e,he,hp,hu⟩ := a.tree _ hns
  exact ⟨e,mem_filter.mpr ⟨he,hu,miss_internal hp (fun _ h _ h' => iff_of_true h h')⟩⟩

def label := a.exists_link.choose

theorem label_mem : a.label ∈ a.links := a.exists_link.choose_spec

def old := a.links.erase a.label

def static : Labels n := by
  classical
  exact T.filter fun e => internal a.P e ∧ e ∉ cutEdges a.U

theorem mem_static {e} : e ∈ a.static ↔ e ∈ T ∧ internal a.P e ∧ e ∉ cutEdges a.U :=
  by classical exact mem_filter

theorem incident : crossings a.U T.val = a.old.card + 2 := by
  have h1 := card_erase_add_one a.label_mem
  let F := T.filter (fun e => e ∈ cutEdges a.U)
  have h2 := card_filter_add_card_filter_not (s := F) (fun e => e ∈ cutEdges a.P)
  have haux : (F.filter fun e => e ∈ cutEdges a.P).card = 1 := by
    simpa only [F,filter_filter,mem_inter] using a.sole
  rw [haux] at h2
  have h3 : (F.filter fun e => e ∉ cutEdges a.P) = a.links := filter_filter _ _ _
  rw [h3] at h2
  change (T.val.filter fun e => e ∈ cutEdges a.U).card = a.old.card + 2
  rw [← filter_val, ← card_def]
  change F.card = (a.links.erase a.label).card + 2
  omega

private theorem unsplit (S) (hs : ¬NoSplit a.P S) (hl : a.label ∉ cutEdges S) :
    ¬ (NoSplit a.U S ∧ NoSplit (a.P \ a.U) S) := by
  obtain ⟨u,hu,v,hv,he⟩ := mem_cutEdges_iff''.mp (mem_filter.mp a.label_mem).2.1
  rw [he,cross,not_not] at hl
  have hv' : v ∈ a.P := a.ends a.label_mem v (by rw [he]; simp)
  intro h
  have hh (w) (hw : w ∈ a.P) : w ∈ S ↔ u ∈ S := by
    by_cases ha : w ∈ a.U
    · exact h.1 w ha u hu
    · exact (h.2 w (mem_sdiff.mpr ⟨hw,ha⟩) v
        (mem_sdiff.mpr ⟨hv',mem_compl.mp hv⟩)).trans hl.symm
  exact hs (fun w hw d hd => (hh w hw).trans (hh d hd).symm)

private theorem split_flip {B : Shore n} {S : Shore n}
    (hu : NoSplit B a.U) (hv : NoSplit B (S ∆ a.U)) : NoSplit B S := by
  intro u h v h'
  have he := hu u h v h'
  have hf := hv u h v h'
  simp only [mem_symmDiff] at hf
  tauto

/-- The isolated repair and both connected sides, derived without
assuming the existence of any replacement edges. -/
theorem repair_exists :
    ∃ R : Edges n,
      cost c R ≤ cost c a.old.val + 0.0046 * a.s * a.old.card ∧
      (∀ e ∈ R, ¬e.IsDiag ∧ e ∉ cutEdges a.U) ∧
      ∀ S, misses S a.static.val → misses S R →
        NoSplit a.U S ∧ NoSplit (a.P \ a.U) S := by
  let C := fun S => misses S a.static.val ∧ a.label ∉ cutEdges S
  have hxor : ∀ A B, C A → C B → C (A ∆ B) :=
    fun _ _ ha hb => ⟨ha.1.xor hb.1, (xor_cross _ _ _).mpr (iff_of_false ha.2 hb.2)⟩
  have hconn : ∀ S, C S → misses S a.old.val → NoSplit a.P S := by
    intro S hs hm
    by_contra hn
    obtain ⟨e,he,hp,hc⟩ := a.tree S hn
    by_cases hu : e ∈ cutEdges a.U
    · have hl : e ∈ a.links :=
        mem_filter.mpr ⟨he,hu,miss_internal hp (fun _ h _ h' => iff_of_true h h')⟩
      by_cases heq : e = a.label
      · exact hs.2 (heq ▸ hc)
      exact hm e (mem_val.mpr (mem_erase.mpr ⟨heq,hl⟩)) hc
    · exact hs.1 e (mem_val.mpr (a.mem_static.mpr ⟨he,hp,hu⟩)) hc
  obtain ⟨R,hr,hnew,hclose⟩ := exchange
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.0046) a.floor) a.old C hxor hconn
    (fun S hs hn => a.available S (a.unsplit S hn hs.2))
  refine ⟨R,?_,hnew,?_⟩
  · have hlo : a.s * a.old.card ≤ cost c a.old.val := by
      rw [cost, ← sum_eq_multiset_sum, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun e he => ?_
      have hm := (mem_filter.mp (mem_of_mem_erase he)).2
      exact a.low e hm.1 hm.2
    linarith
  · intro S hs hm
    by_cases hl : a.label ∈ cutEdges S
    · have hu : misses a.U a.static.val :=
        fun e he => (a.mem_static.mp (mem_val.mp he)).2.2
      have ht : misses a.U R := fun e he => (hnew e he).2
      have hv := hclose (S ∆ a.U) ⟨hs.xor hu, (xor_cross _ _ _).mpr
        (iff_of_true hl (mem_filter.mp a.label_mem).2.1)⟩ (hm.xor ht)
      exact ⟨a.split_flip (fun _ h _ h' => iff_of_true h h')
          (fun _ h _ h' => hv _ (a.child.lt.1 h) _ (a.child.lt.1 h')),
        a.split_flip (fun _ h _ h' => iff_of_false (mem_sdiff.mp h).2 (mem_sdiff.mp h').2)
          (fun _ h _ h' => hv _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp h').1)⟩
    · have hv := hclose S ⟨hs,hl⟩ hm
      exact ⟨fun _ h _ h' => hv _ (a.child.lt.1 h) _ (a.child.lt.1 h'),
        fun _ h _ h' => hv _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp h').1⟩

end Site

namespace Site
variable (a b : Site c x T H)

theorem least {e : Sym2 (Fin n)} (he : e ∈ a.links) (hin : internal b.P e) :
    a.P ⊆ b.P := by
  have hc := (mem_filter.mp he).2.1
  obtain ⟨u,hu,v,hv,heq⟩ := mem_cutEdges_iff''.mp hc
  have hb : u ∈ b.P := hin u (by rw [heq]; simp)
  rcases H.nested a.P a.child.big b.P b.child.big with h | h | h
  · exact h
  · by_contra h'
    have hs := a.child.absorb b.child.big ⟨h,h'⟩ hu hb
    exact mem_compl.mp hv (hs (hin v (by rw [heq]; simp)))
  · exact disjoint_left.mp h (a.child.lt.1 hu) hb |>.elim

theorem up (hne : a.P ≠ b.P) (hc : b.label ∈ cutEdges a.U) :
    a.P.card < b.P.card := by
  obtain ⟨u,hu,v,hv,heq⟩ := mem_cutEdges_iff''.mp hc
  have hb : u ∈ b.P := b.ends b.label_mem u (by rw [heq]; simp)
  rcases H.nested a.P a.child.big b.P b.child.big with h | h | h
  · exact card_lt_card (ssubset_of_subset_of_ne h hne)
  · have hs := a.child.absorb b.child.big (ssubset_of_subset_of_ne h hne.symm) hu hb
    exact (mem_compl.mp hv (hs (b.ends b.label_mem v (by rw [heq]; simp)))).elim
  · exact disjoint_left.mp h (a.child.lt.1 hu) hb |>.elim

variable {k : ℕ} (f : Fin k → Site c x T H)

def allLinks := univ.biUnion fun i => (f i).links

theorem in_tree : allLinks f ⊆ T := by
  intro e he
  obtain ⟨i,-,hi⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hi).1

theorem disjoint_links (hu : Function.Injective (fun i => (f i).P)) :
    ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun i => (f i).links) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro e hi hj
  exact h (hu (Subset.antisymm ((f i).least (f j) hi ((f j).ends hj))
    ((f j).least (f i) hj ((f i).ends hi))))

theorem decompose (hu : Function.Injective (fun i => (f i).P)) :
    T.val = (T \ allLinks f).val + (∑ i, (f i).old.val) + copies univ (fun i => (f i).label) := by
  have h (A : Labels n) : A.val = ∑ e ∈ A, ({e} : Edges n) := by
    rw [sum_eq_multiset_sum, Multiset.sum_map_singleton]
  have hall : (allLinks f).val = ∑ i, (f i).links.val := by
    rw [h,allLinks,sum_biUnion (disjoint_links f hu)]
    exact sum_congr rfl fun i _ => (h _).symm
  have hlink (i) : (f i).links.val = (f i).old.val + {(f i).label} := by
    rw [add_comm, Multiset.singleton_add, old, erase_val,
      Multiset.cons_erase (mem_val.mpr (f i).label_mem)]
  simp_rw [hlink] at hall
  rw [sum_add_distrib, sum_eq_multiset_sum univ (fun i => ({(f i).label} : Edges n))] at hall
  have hcopy : copies univ (fun i => (f i).label) =
      (univ.val.map (fun i => ({(f i).label} : Edges n))).sum := by
    unfold copies
    conv_lhs => rw [← Multiset.sum_map_singleton (univ.val.map (fun i => (f i).label)), Multiset.map_map]
    rfl
  rw [hcopy, add_assoc, ← hall, ← disjUnion_val _ _ disjoint_sdiff.symm,
    disjUnion_eq_union, sdiff_union_of_subset (in_tree f)]

/-- Every site gets its local repair simultaneously, provided no parent
has proposed two different children. -/
theorem build (hu : Function.Injective (fun i => (f i).P)) :
    ∃ p : ExteriorPlan c x T, p.score =
      ∑ i, ((f i).s * ((1 - ∑ e ∈ cutEdges (f i).U ∩ cutEdges (f i).P, x e) / 8 -
        0.0046 * (((f i).links.card : ℝ) - 1) / 2)) := by
  classical
  choose R hcost hnew hclose using fun i => (f i).repair_exists
  let edit := fun i b => if b = true then R i else (f i).old.val
  have hside : ∀ i, ∀ S, misses S (T \ allLinks f).val → misses S (R i) →
      (∀ j, (f j).P.card < (f i).P.card →
        misses S (f j).old.val ∧ (f j).label ∉ cutEdges S) →
      NoSplit (f i).U S ∧ NoSplit ((f i).P \ (f i).U) S := by
    intro i S hf hr hl
    refine hclose i S ?_ hr
    intro e he
    obtain ⟨ht,hp,hn⟩ := (f i).mem_static.mp (mem_val.mp he)
    by_cases h : e ∈ allLinks f
    · obtain ⟨j,-,hj⟩ := mem_biUnion.mp h
      have hne : j ≠ i := by
        rintro rfl
        exact hn (mem_filter.mp hj).2.1
      have hlt := card_lt_card (ssubset_of_subset_of_ne
        ((f j).least (f i) hj hp) (fun heq => hne (hu heq)))
      by_cases heq : e = (f j).label
      · exact heq.symm ▸ (hl j hlt).2
      · exact (hl j hlt).1 e (mem_val.mpr (mem_erase.mpr ⟨heq,hj⟩))
    · exact hf e (mem_val.mpr (mem_sdiff.mpr ⟨ht,h⟩))
  let plan : ExteriorPlan c x T := {
    k := k
    fixed := (T \ allLinks f).val
    label := fun i => (f i).label
    edit := edit
    U := fun i => (f i).U
    P := fun i => (f i).P
    s := fun i => (f i).s
    initial := decompose f hu
    inside := fun i => (f i).child.lt.1
    reserved := fun i => (mem_filter.mp (f i).label_mem).2
    old := fun i e he => (mem_filter.mp (mem_of_mem_erase
      (show e ∈ (f i).links.erase (f i).label from mem_val.mp he))).2
    new := hnew
    sides := hside
    incident := fun i => (f i).incident
    upward := fun i j h => (f i).up (f j) (fun heq => h (hu heq))
    floor_nonneg := fun i => (f i).floor
    floor_le := fun i => (f i).low _ (mem_filter.mp (f i).label_mem).2.1
      (mem_filter.mp (f i).label_mem).2.2
    external := fun i => (f i).ext
    repair := hcost
  }
  refine ⟨plan,?_⟩
  change (∑ i : Fin k, ((f i).s * (1 - ∑ e ∈ cutEdges (f i).U ∩ cutEdges (f i).P, x e) / 8 -
    0.0046 * (f i).s * (f i).old.card / 2)) = _
  refine sum_congr rfl fun i _ => ?_
  rw [← card_erase_add_one (f i).label_mem,old,Nat.cast_add,Nat.cast_one]
  ring

end Site
end RecursiveTSP

