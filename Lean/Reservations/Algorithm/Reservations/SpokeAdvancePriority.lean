import Reservations.CloudWallKeys
import Reservations.CloudWallRefund
import Reservations.SpokeAdvance

/-! Complete all high final labels and ordinary attachments together.
The replacement for an omitted label uses only its own prefix. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes
set_option maxHeartbeats 2100000
set_option maxRecDepth 8300
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {e : Label n} {u v : Fin n}
  {i : Fin L.m} (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
local notation "ℓ" => L.lowPrefix (ceiling d j h)

def position (B : Board L j) (h : ℝ) (u : Fin n) : Piece n ⊕ Fin L.m :=
  if z : ∃ i ∈ B.P.sites, u ∈ B.P.B i then .inr z.choose
  else .inl (spanAt (L.lowPrefix (ceiling d j h)) u)

omit [NeZero n] in
theorem position_site (B : Board L j) (hi : i ∈ B.P.sites) (hu : u ∈ B.P.B i) :
    position B h u = .inr i := by
  have z : ∃ k ∈ B.P.sites, u ∈ B.P.B k := ⟨i,hi,hu⟩
  rw [position,dite_eq_left z]
  have same : B.P.B z.choose = B.P.B i := by
    by_contra ne
    exact disjoint_left.mp ((B.end_cell z.choose_spec.1).separate (B.end_cell hi) ne)
      z.choose_spec.2 hu
  have eq := L.no_repeat (B.P.ends _ z.choose_spec.1).mem.2
    (show B.P.B z.choose ∈ (L.step i).ends by rw [same];exact (B.P.ends _ hi).mem.2)
  rw [eq]

omit [NeZero n] in
theorem position_closed (B : Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (eq : position B h u = position B h v) : (edgeGraph (ℓ)).Reachable u v := by
  unfold position at eq
  split at eq <;> split at eq
  · rename_i a b
    have same := Sum.inr.inj eq
    have hit := b.choose_spec.2
    rw [←same] at hit
    have sub := L.lower_prefix ((window d j hh).active (B.level _ a.choose_spec.1))
    rw [B.level _ a.choose_spec.1] at sub
    exact ((B.end_cell a.choose_spec.1).reach a.choose_spec.2 hit).mono (edgeGraph_mono sub)
  · cases eq
  · cases eq
  rw [←spanAt_mem,Sum.inl.inj eq,spanAt_mem]

omit [NeZero n] in
theorem position_low (B : Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (edge : s(u,v) ∈ ℓ) :
    position B h u = position B h v := by
  have holds (i) (hi : i ∈ B.P.sites) : u ∈ B.P.B i ↔ v ∈ B.P.B i := by
    have no : s(u,v) ∉ cutEdges (B.P.B i) := by
      intro bad
      apply L.prefix_avoids ((window d j hh).active (B.level i hi)) edge
      rcases B.P.ends i hi with ⟨_,eq⟩|⟨_,eq⟩
      · rw [eq] at bad; exact mem_union_right _ bad
      rw [eq] at bad; exact mem_union_left _ bad
    exact ⟨fun x => Classical.byContradiction fun y => no (mem_cutEdges_pair.mpr (.inl ⟨x,y⟩)),
      fun y => Classical.byContradiction fun x => no (mem_cutEdges_pair.mpr (.inr ⟨y,x⟩))⟩
  by_cases atSite : ∃ i ∈ B.P.sites, u ∈ B.P.B i
  · obtain ⟨i,hi,hu⟩ := atSite
    rw [position_site B hi hu,position_site B hi ((holds i hi).mp hu)]
  have other : ¬∃ i ∈ B.P.sites, v ∈ B.P.B i :=
    fun ⟨i,hi,hv⟩ => atSite ⟨i,hi,(holds i hi).mpr hv⟩
  by_cases eq : u = v
  · rw [eq]
  rw [position,dite_eq_right atSite,position,dite_eq_right other]
  exact congrArg Sum.inl (congrArg compVerts (SimpleGraph.ConnectedComponent.sound
    (edgeGraph_adj.mpr ⟨edge,eq⟩).reachable))

theorem position_contact {a : Edge L} (ha : a ∈ ((A j).data hh).forest) :
    position (A j) h ((A j).point a).1 = .inl (part L (ceiling d j h) a.2) ∧
    position (A j) h ((A j).point a).2 = .inr a.1 := by
  have mem := (mem_filter.mp (((A j).data hh).kruskal.sub ha)).1
  have site := ((A j).P.mem_contacts.mp mem).1
  obtain ⟨hu,hv,_⟩ := (A j).point_spec mem
  have away : ¬∃ i ∈ (A j).P.sites, ((A j).point a).1 ∈ (A j).P.B i :=
    fun ⟨_,hi,p⟩ => disjoint_left.mp ((A j).separate mem hi) hu p
  exact ⟨by rw [position,dite_eq_right away,
      part_eq (window d j hh) ((A j).level _ site) ((A j).cell mem) hu],
    position_site _ site hv⟩

def band (L : d.Schedules hx) (h : ℝ) (T : Labels n) (j : ℤ) :=
  T.filter fun e => d.band e = d.s j ∧ (L.stage e = 0 → ceiling d j h ≤ c e)

omit [NeZero n] in
theorem within (hh : h ∈ Set.Ioc 0 0.07204) (hT : Bands.Greedy L.priorityKey T)
    (lev : (L.site i).level = j) (age : d.band s(u,v) = d.s j) :
    (edgeGraph ((ℓ) ∪ band L h T j)).Reachable u v := by
  by_cases same : u = v
  · rw [same]
  have down : Bands.Down L.priorityKey (d.F (j+1)) := by
    refine ⟨low_subset ..,?_⟩
    intro a ha b hb le
    have cost : d.band b ≤ d.band a := (L.priority_le.mp le).elim (fun p => p.le) (fun p => p.1.le)
    exact mem_filter.mpr ⟨hb,d.band_lt.mp (cost.trans_lt (d.band_lt.mpr (mem_filter.mp ha).2))⟩
  have path : (edgeGraph (T ∩ d.F (j+1))).Reachable u v := by
    rw [hT.prefix_reach _ down]
    refine (edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨?_,(d.band_eq.mp age).2⟩,same⟩).reachable
    exact mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp same⟩
  refine path.mono (edgeGraph_mono ?_)
  intro e he
  obtain ⟨tree,upper⟩ := mem_inter.mp he
  rcases lt_or_ge (c e) (d.s j) with lo|ge
  · have sub := L.lower_prefix ((window d j hh).active lev)
    rw [lev] at sub
    exact mem_union_left _ (sub (mem_filter.mpr ⟨(mem_filter.mp upper).1,lo⟩))
  by_cases enough : L.stage e = 0 → ceiling d j h ≤ c e
  · exact mem_union_right _ (mem_filter.mpr ⟨tree,d.band_eq.mpr ⟨ge,(mem_filter.mp upper).2⟩,enough⟩)
  push Not at enough
  exact mem_union_left _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp upper).1,enough.2⟩,.inl enough.1⟩)

variable (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)

def available (L : d.Schedules hx) (h : ℝ) (T : Labels n) (excluded : Label n → Prop) (j : ℤ) :=
  (band L h T j).filter fun e => ¬excluded e

def index (e : Label n) :=
  3 * L.stage e + if (∃ i, W.plan.a i = e) then 0 else if (∃ i, W.plan.b i = e) then 1 else 2

def orderKey (e : Label n) : ℕ ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (index W e, Incidence.edgeCode e)

omit [NeZero n] in
theorem orderKey_injective : Function.Injective (orderKey W) := by
  intro e f eq
  exact Incidence.edgeCode_inj (congrArg (fun z : ℕ ×ₗ (Fin n ×ₗ Fin n) => (ofLex z).2) eq)

omit [NeZero n] in
theorem orderKey_le {e f : Label n} (le : orderKey W e ≤ orderKey W f) :
    index W e ≤ index W f := by
  rw [Prod.Lex.le_iff] at le
  exact le.elim le_of_lt (fun e => e.1.le)

structure Completed (excluded : Label n → Prop) (j : ℤ) where
  choose : Labels n
  choose_spec : choose ⊆ available L h T excluded j ∧ ((A j).data hh).forest.card + choose.card ≤ (band L h T j).card ∧
      (∀ (B : Labels n) (R : Finset (Edge L)),
        (∀ a ∈ ((A j).data hh).forest, ∃ b ∈ R, b ∈ ((A j).data hh).forest ∧ a.1 = b.1 ∧
          (edgeGraph (Direct.pool L h j B)).Reachable ((A j).point a).1 ((A j).point b).1) →
        ((A j).data hh).forest.card + (choose ∩ B).card ≤ R.card + B.card) ∧
      ∀ a b, s(a,b) ∈ available L h T excluded j → ∀ P : Fin n → Prop,
        (∀ x y, s(x,y) ∈ L.lowPrefix (ceiling d j h) → (P x ↔ P y)) →
        (∀ i ∈ ((A j).data hh).forest, P ((A j).point i).1 ↔ P ((A j).point i).2) →
        (∀ x y, s(x,y) ∈ choose → index W s(x,y) ≤ index W s(a,b) → (P x ↔ P y)) →
        (P a ↔ P b)
  decision : ∀ a b, s(a,b) ∈ choose ↔
    s(a,b) ∈ available L h T excluded j ∧
    ∃ P : Fin n → Prop,
      (∀ x y, s(x,y) ∈ L.lowPrefix (ceiling d j h) → (P x ↔ P y)) ∧
      (∀ i ∈ ((A j).data hh).forest, P ((A j).point i).1 ↔ P ((A j).point i).2) ∧
      (∀ x y, s(x,y) ∈ available L h T excluded j →
        orderKey W s(x,y) < orderKey W s(a,b) → (P x ↔ P y)) ∧
      ¬ (P a ↔ P b)

include hT in
theorem completed_exists (excluded : Label n → Prop) (j : ℤ) :
    Nonempty (Completed A hh W excluded j) := by
  obtain ⟨K,sub,rank,sep,travel⟩ := stable_refund (L.lowPrefix (ceiling d j h))
    (available L h T excluded j) (position (A j) h) (orderKey W)
    (fun a => ((A j).point a).1) (fun a => ((A j).point a).2)
    _ ((A j).data hh).forest ((A j).data hh).kruskal.acyclic (by
    rw [forest_labels,coe_inj]
    apply image_congr
    intro a ha
    obtain ⟨left,right⟩ := position_contact A hh ha
    simp only [left,right]
    rfl) (by
    intro a ha b hb eq
    obtain ⟨p,q⟩ := position_contact A hh ha
    obtain ⟨r,s⟩ := position_contact A hh hb
    simp only [p,q,r,s] at eq
    rcases Sym2.eq_iff.mp eq with ⟨u,v⟩|⟨bad,_⟩
    · exact ((A j).data hh).kruskal.unique _ ha _ hb (Sum.inl.inj u) (Sum.inr.inj v)
    cases bad) (fun _ _ => position_low (A j) hh) (fun _ _ => position_closed (A j) hh)
  refine ⟨⟨K,⟨sub,?_,?_,?_⟩,?_⟩⟩
  case refine_3 =>
    intro a b m P lo fixed later
    exact travel a b m P lo fixed fun x y hy le => later _ _ hy (orderKey_le W le)
  case refine_4 =>
    intro a b
    refine ⟨fun m => ⟨sub m,sep a b m⟩,?_⟩
    rintro ⟨m,P,lo,fixed,earlier,blocked⟩
    by_contra miss
    refine blocked (travel a b m P lo fixed ?_)
    intro x y hy le
    refine earlier _ _ (sub hy) (lt_of_le_of_ne le ?_)
    exact fun eq => miss (orderKey_injective W eq ▸ hy)
  · have bound := rank (band L h T j) ∅
    rw [card_empty,zero_add,inter_eq_left.mpr (sub.trans (filter_subset _ _))] at bound
    apply bound
    intro a ha
    have mem := (mem_filter.mp (((A j).data hh).kruskal.sub ha)).1
    exact .inl (within hh hT ((A j).level _ ((A j).P.mem_contacts.mp mem).1)
      (d.band_eq.mpr ((A j).point_spec mem).2.2.2))
  intro B R cover
  refine rank B R ?_
  intro a ha
  obtain ⟨b,hb,mem,same,path⟩ := cover a ha
  exact .inr ⟨b,hb,by rw [(position_contact A hh ha).2,(position_contact A hh mem).2,same],path⟩

def complete (excluded : Label n → Prop) (j : ℤ) : Completed A hh W excluded j :=
  (completed_exists A hh hT W excluded j).some

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.complete
