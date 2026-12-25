import Reservations.TransferLaminar
import Reservations.TransferUnmarked
import Reservations.PaperRealization
import Reservations.DonorGraph

/-!
# Peeling an equal-top graph

Choose a minimal shore with a strict child, adjoining the entire space
as a possible parent. Its proper subshores are disjoint. An edge with
both ends inside such a parent can cross at most two subshores. If
both defining rows of the child crossed the parent, their adjacency
would be the parent's adjacency as well, contradicting strict inclusion.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Classical
set_option maxHeartbeats 1900000
variable {J V : Type} {E : J → J → Prop} {K : Finset J}

def neighbors (E : J → J → Prop) (K : Finset J) (j : J) :=
  K.filter (E j)

def across (p : V × V) (S : Set V) :=
  (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)

structure Shores (E : J → J → Prop) (K : Finset J) (V : Type) where
  ends : J → V × V
  side : J → J → Set V
  sym : ∀ i ∈ K, ∀ j ∈ K, E i j → side i j = side j i
  cross : ∀ i ∈ K, ∀ j ∈ K, E i j → ∀ t ∈ K,
    across (ends t) (side i j) ↔ t = i ∨ t = j
  nested : ∀ i ∈ K, ∀ j ∈ K, E i j → ∀ t ∈ K, ∀ u ∈ K, E t u →
    side i j ⊆ side t u ∨ side t u ⊆ side i j ∨ Disjoint (side i j) (side t u)

namespace Shores
variable (S : Shores E K V) {i j k : J}

def all : Finset (Set V) := K.biUnion fun i => (neighbors E K i).image (S.side i)

theorem inside (hi : i ∈ K) (hj : j ∈ K) (e : E i j) :
    S.side i j ∈ S.all :=
  mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,e⟩,rfl⟩⟩

theorem unpack {A : Set V} (h : A ∈ S.all) :
    ∃ i ∈ K, ∃ j ∈ K, E i j ∧ S.side i j = A := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact ⟨i,hi,j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,rfl⟩

theorem compare {A B : Set V} (ha : A ∈ S.all) (hb : B ∈ S.all) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  obtain ⟨i,hi,j,hj,e,rfl⟩ := S.unpack ha
  obtain ⟨k,hk,l,hl,f,rfl⟩ := S.unpack hb
  exact S.nested _ hi _ hj e _ hk _ hl f

theorem distinct (irr : ∀ i, ¬E i i) (hi : i ∈ K)
    (hj : j ∈ neighbors E K i) (hk : k ∈ neighbors E K i)
    (eq : S.side i j = S.side i k) : j = k := by
  obtain ⟨hj,e⟩ := mem_filter.mp hj
  obtain ⟨hk,f⟩ := mem_filter.mp hk
  have h := (S.cross _ hi _ hj e _ hj).mpr (.inr rfl)
  rw [eq,S.cross _ hi _ hk f _ hj] at h
  exact h.resolve_left fun he => irr i (he ▸ e)

/-- An edge can cross at most two pairwise disjoint shores. -/
theorem at_most_two (irr : ∀ i, ¬E i i) (hi : i ∈ K)
    (hd : ∀ j ∈ neighbors E K i, ∀ k ∈ neighbors E K i,
      S.side i j = S.side i k ∨ Disjoint (S.side i j) (S.side i k)) :
    (neighbors E K i).card ≤ 2 := by
  let f := fun j => decide ((S.ends i).1 ∈ S.side i j)
  have inj : Set.InjOn f (neighbors E K i) := by
    intro j hj k hk he
    rcases hd j hj k hk with eq|disj
    · exact S.distinct irr hi hj hk eq
    exfalso
    have a := (S.cross _ hi _ (mem_filter.mp hj).1 (mem_filter.mp hj).2 _ hi).mpr (.inl rfl)
    have b := (S.cross _ hi _ (mem_filter.mp hk).1 (mem_filter.mp hk).2 _ hi).mpr (.inl rfl)
    have same : (S.ends i).1 ∈ S.side i j ↔ (S.ends i).1 ∈ S.side i k := by
      simpa [f] using he
    by_cases x : (S.ends i).1 ∈ S.side i j
    · exact Set.disjoint_left.mp disj x (same.mp x)
    have y := mt same.mpr x
    exact Set.disjoint_left.mp disj
      (a.resolve_left (fun h => x h.1)).1 (b.resolve_left (fun h => y h.1)).1
  calc
    _ = ((neighbors E K i).image f).card := (card_image_of_injOn inj).symm
    _ ≤ (univ : Finset Bool).card := card_le_card (subset_univ _)
    _ = 2 := by decide

def children (A : Set V) := S.all.filter (fun B => B ⊂ A)

include S in
theorem peel (irr : ∀ i, ¬E i i) (non : K.Nonempty) :
    ∃ i ∈ K, (neighbors E K i).card ≤ 2 := by
  by_contra! big
  let parents := (insert (Set.univ : Set V) S.all).filter (fun A => (S.children A).Nonempty)
  have nonparents : parents.Nonempty := by
    obtain ⟨i,hi⟩ := non
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (neighbors E K i).card from by have := big i hi;omega)
    obtain ⟨hj,e⟩ := mem_filter.mp hj
    have proper : S.side i j ⊂ Set.univ := by
      refine ⟨Set.subset_univ _,fun h => ?_⟩
      have h1 := h (Set.mem_univ (S.ends i).1)
      have h2 := h (Set.mem_univ (S.ends i).2)
      rcases (S.cross _ hi _ hj e _ hi).mpr (.inl rfl) with a|a
      · exact a.2 h2
      exact a.2 h1
    exact ⟨_,mem_filter.mpr ⟨mem_insert_self _ _,_,mem_filter.mpr ⟨S.inside hi hj e,proper⟩⟩⟩
  obtain ⟨A,ha,min⟩ := exists_min_image parents (fun U => (S.children U).card) nonparents
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  have disjoint {B C : Set V} (hb : B ∈ S.children A) (hc : C ∈ S.children A)
      (lt : B ⊂ C) : False := by
    obtain ⟨hC,ca⟩ := mem_filter.mp hc
    have cp : C ∈ parents := mem_filter.mpr
      ⟨mem_insert_of_mem hC,B,mem_filter.mpr ⟨(mem_filter.mp hb).1,lt⟩⟩
    have ss : S.children C ⊂ S.children A := by
      constructor
      · intro X hx
        obtain ⟨hX,xc⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hX,xc.trans ca⟩
      intro h
      exact (mem_filter.mp (h hc)).2.2 (Set.Subset.rfl)
    exact (min C cp).not_gt (card_lt_card ss)
  have adjacent {B C : Set V} (hb : B ∈ S.children A) (hc : C ∈ S.children A) :
      B = C ∨ Disjoint B C := by
    have hd := S.compare (mem_filter.mp hb).1 (mem_filter.mp hc).1
    rcases hd with le|le|d
    · exact .inl (le.antisymm (by by_contra bad;exact disjoint hb hc ⟨le,bad⟩))
    · exact .inl (le.antisymm (by by_contra bad;exact disjoint hc hb ⟨le,bad⟩)).symm
    exact .inr d
  obtain ⟨B,hb⟩ := hc
  have sb := (mem_filter.mp hb).2
  obtain ⟨i,hi,j,hj,e,eq⟩ := S.unpack (mem_filter.mp hb).1
  subst B
  have crossing (t : J) (ht : t ∈ K) (inrow : t = i ∨ t = j) :
      across (S.ends t) A := by
    by_contra off
    have hc := (S.cross _ hi _ hj e _ ht).mpr inrow
    have both : (S.ends t).1 ∈ A ∧ (S.ends t).2 ∈ A := by
      rcases hc with u|u
      · have first := sb.1 u.1
        exact ⟨first,by by_contra no;exact off (.inl ⟨first,no⟩)⟩
      have second := sb.1 u.1
      exact ⟨by by_contra no;exact off (.inr ⟨second,no⟩),second⟩
    have sub (k) (hk : k ∈ neighbors E K t) : S.side t k ∈ S.children A := by
      obtain ⟨hk,et⟩ := mem_filter.mp hk
      have sk := S.inside ht hk et
      have x := (S.cross _ ht _ hk et _ ht).mpr (.inl rfl)
      refine mem_filter.mpr ⟨sk,?_,?_⟩
      · rcases mem_insert.mp ha with rfl|hA
        · exact Set.subset_univ _
        rcases S.compare sk hA with le|le|dis
        · exact le
        · exact False.elim (x.elim (fun a => a.2 (le both.2)) (fun a => a.2 (le both.1)))
        exact False.elim (x.elim (fun a => Set.disjoint_left.mp dis a.1 both.1)
          (fun a => Set.disjoint_left.mp dis a.1 both.2))
      intro le
      exact x.elim (fun a => a.2 (le both.2)) (fun a => a.2 (le both.1))
    exact (big _ ht).not_ge (S.at_most_two irr ht (fun k hk l hl => adjacent (sub k hk) (sub l hl)))
  have ci := crossing i hi (.inl rfl)
  have cj := crossing j hj (.inr rfl)
  rcases mem_insert.mp ha with rfl|hA
  · exact ci.elim (fun a => a.2 trivial) (fun a => a.2 trivial)
  obtain ⟨k,hk,l,hl,ek,rfl⟩ := S.unpack hA
  rw [S.cross _ hk _ hl ek _ hi] at ci
  rw [S.cross _ hk _ hl ek _ hj] at cj
  have ne : i ≠ j := fun h => irr _ (h ▸ e)
  rcases ci with rfl|rfl <;> rcases cj with rfl|rfl
  · contradiction
  · exact sb.2 Set.Subset.rfl
  · exact sb.2 (S.sym _ hk _ hl ek).subset
  contradiction
end Shores
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Shores.peel

end

/-!
# The equal-top graph from the cographic projection

A projected mark is an occurrence in the lower quotient. An adjacency
of two marks and a lower slot gives an actual triad there. We construct
the associated shores, then peel an owner with at most two neighbors.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
open Cover.CycleTree (Represents remain)
set_option maxHeartbeats 1800000
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {K : Finset J} {j k : J} {m : ℕ}

def linked (D : System I J A) (j k : J) : Prop :=
  D.slotRow (D.mark j + D.mark k)

theorem linked.symm (h : linked D j k) : linked D k j := by
  unfold linked
  rw [add_comm]
  exact h

theorem linked_irrefl (D : System I J A) (j : J) : ¬ linked D j j := by
  rintro ⟨i,b,h⟩
  rw [double_zero] at h
  exact one_ne_zero (((D.top i b).2).symm.trans (by rw [← h,map_zero]))

theorem linked_repr (h : linked D j k) : ∃ i b, D.mark j = D.mark k + D.value i b := by
  obtain ⟨i,b,h⟩ := h
  exact ⟨i,b,by rw [← h,add_comm (D.mark j),← add_assoc,double_zero,zero_add]⟩

theorem linked_of {i : J} {b : Bool} (h : D.mark j = D.mark k + D.value i b) : linked D j k :=
  ⟨i,b,cancel_left h⟩

def realized (D : System I J A) (m : ℕ) (R : Display V A) : Prop :=
  (∀ a ∈ R.rows, a ≠ 0) ∧ (∀ j : J, level D j = m → D.mark j ∈ R.rows) ∧
    (∀ i : J, D.ht i < m → ∀ b, D.value i b ∈ R.rows)

theorem chart [Fintype I] [Nonempty I] (reg : D.Regular) (hh : D.Distinct)
    {l : I → V × V} (hg : Represents l D.raw univ) (m : ℕ) :
    ∃ W : Type, ∃ R : Display W A, realized D m R := by
  let d : J → Bool := fun _ => false
  have hp := hg.project (D.project d m) (D.project_generated d m)
  have occ (a) (ha : a ∈ D.projectedSet d m) :
      ∃ e ∈ remain D.raw (D.project d m), (D.project d m ∘ D.raw) e = a := by
    obtain ⟨nz,i,h⟩ := D.projected_mem.mp ha
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun z => nz (h.symm.trans z)⟩,h⟩
  obtain ⟨W,R,eq⟩ := display_of_rows hp _ occ
  refine ⟨W,R,?_,?_,?_⟩
  · intro a ha
    rw [eq] at ha
    exact (D.projected_mem.mp ha).1
  · intro j e
    rw [eq,D.projected_mem,← e]
    have t := D.height_top reg (hh.nz j)
    exact ⟨hh.nz _,D.mark_present d (D.lower_top t (D.mark_lower j)) t.1⟩
  · intro i hi b
    rw [eq,D.projected_mem]
    exact ⟨D.slot_neP _ _,D.slot_present d hi.le b⟩

variable {R : Display V A}

theorem triad_for (reg : D.Regular) (hh : D.Distinct) (r : realized D m R)
    (ej : level D j = m) (ek : level D k = m) (e : linked D j k) :
    ∃ f : V → F,
      R.Triad (D.test m) (D.mark j) (D.mark j + D.mark k) f ∧
      ∀ x, f (R.rootAt x) = 0 := by
  obtain ⟨i,b,eq⟩ := linked_repr e
  have low := shared_below reg hh eq (ek.trans ej.symm)
  rw [ej] at low
  have el := cancel_left eq
  have low' : D.mark j + D.mark k ∈ R.rows := el.symm ▸ r.2.2 i low b
  have high : D.mark j + (D.mark j + D.mark k) = D.mark k := by
    rw [← add_assoc,double_zero,zero_add]
  let w := fun x => atom (D.mark j) x + atom (D.mark j + D.mark k) x + atom (D.mark k) x
  have dep : rowSum R.rows w = 0 := by
    unfold w
    rw [rowSum_add,rowSum_add,rowSum_atom (r.2.1 _ ej),rowSum_atom low',
        rowSum_atom (r.2.1 _ ek),high,double_zero]
  obtain ⟨f,hf⟩ := (R.cuts _).mp dep
  have ha : D.test m (D.mark j) = 1 := by
    rw [← ej]
    exact (D.height_top reg (hh.nz _)).2
  have hz : D.test m (D.mark j + D.mark k) = 0 := by
    rw [el]
    exact (D.top i b).1 _ low
  have hf' : R.Triad (D.test m) (D.mark j) (D.mark j + D.mark k) f :=
    ⟨r.2.1 _ ej,low',by rw [high];exact r.2.1 _ ek,ha,hz,r.1 _ low',
      fun x hx => by rw [high]; exact hf x hx⟩
  exact ⟨R.orient f,hf'.orient,R.orient_zero f⟩

theorem graph_shores (reg : D.Regular) (hh : D.Distinct)
    (r : realized D m R) (same : ∀ j ∈ K, level D j = m) :
    Nonempty (Shores (linked D) K V) := by
  have choose_pot (j k : J) : ∃ f : V → F, j ∈ K → k ∈ K → linked D j k →
      R.Triad (D.test m) (D.mark j) (D.mark j + D.mark k) f ∧
      ∀ x, f (R.rootAt x) = 0 := by
    by_cases good : j ∈ K ∧ k ∈ K ∧ linked D j k
    · obtain ⟨f,hf⟩ := triad_for reg hh r (same _ good.1) (same _ good.2.1) good.2.2
      exact ⟨f,fun _ _ _ => hf⟩
    exact ⟨fun _ => 0,fun a b c => (good ⟨a,b,c⟩).elim⟩
  choose f hf using choose_pot
  have slope (j k : J) (hj : j ∈ K) (hk : k ∈ K) (e : linked D j k)
      (x : A) (hx : x ∈ R.rows) :
      R.slope (f j k) x = atom (D.mark j) x + atom (D.mark j + D.mark k) x +
        atom (D.mark k) x := by
    rw [(hf j k hj hk e).1.eq x hx,← add_assoc (D.mark j),double_zero,zero_add]
  refine ⟨⟨fun t => R.edge (D.mark t),fun i j => {x | f i j x = 1},?_,?_,?_⟩⟩
  · intro j hj k hk e
    have h : f j k = f k j := by
      funext x
      apply sub_eq_zero.mp
      apply R.cancel_normalized (f := fun y => f j k y - f k j y) _ _ x
      · intro a ha
        have sl : R.slope (fun y => f j k y - f k j y) a =
            R.slope (f j k) a - R.slope (f k j) a := by
          unfold Display.slope Cover.CycleTree.diff
          ring
        rw [sl,slope j k hj hk e a ha,slope k j hk hj e.symm a ha,
          add_comm (D.mark k) (D.mark j)]
        abel
      intro y
      rw [(hf j k hj hk e).2,(hf k j hk hj e.symm).2,sub_self]
    rw [h]
  · intro j hj k hk e t ht
    have ne : j ≠ k := fun he => linked_irrefl D k (he ▸ e)
    have off : D.mark t ≠ D.mark j + D.mark k := by
      obtain ⟨i,b,eq⟩ := e
      rw [eq]
      exact hh.sep _ _ _
    have bit : across (R.edge (D.mark t)) {x | f j k x = 1} ↔ R.slope (f j k) (D.mark t) = 1 := by
      unfold across Display.slope Cover.CycleTree.diff
      simp only [Set.mem_setOf_eq]
      rcases binary (f j k (R.edge (D.mark t)).1) with b|b <;>
        rcases binary (f j k (R.edge (D.mark t)).2) with c|c <;> rw [b,c] <;> decide
    rw [bit,slope _ _ hj hk e _ (r.2.1 _ (same _ ht))]
    have inj (a : J) : D.mark t = D.mark a ↔ t = a :=
      ⟨fun h => hh.inj h,congrArg _⟩
    by_cases h : t = j
    · have h' : t ≠ k := h ▸ ne
      simp [atom,off,inj,h,h',ne,hh.nz _,show D.mark j ≠ D.mark k from fun e => ne (hh.inj e)]
    by_cases h' : t = k <;> simp [atom,off,inj,h,h',ne,ne.symm,hh.nz _,show D.mark k ≠ D.mark j from fun e => ne.symm (hh.inj e)]
  intro j hj k hk e a ha b hb d
  exact (hf j k hj hk e).1.laminar (hf a b ha hb d).1 r.1
    (hf j k hj hk e).2 (hf a b ha hb d).2

theorem peel_common [Fintype I] (reg : D.Regular) (hh : D.Distinct)
    {l : I → V × V} (hg : Represents l D.raw univ) (non : K.Nonempty)
    (same : ∀ j ∈ K, level D j = m) :
    ∃ j ∈ K, (neighbors (linked D) K j).card ≤ 2 := by
  obtain ⟨i,hi⟩ := non
  letI : Nonempty I := ⟨D.slot i true⟩
  obtain ⟨W,R,r⟩ := chart reg hh hg m
  obtain ⟨S⟩ := graph_shores reg hh r same
  exact S.peel (linked_irrefl _) ⟨i,hi⟩
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.peel_common

end

/-!
# Assigning all unmarked singleton tests

At the unmarked tops the ordinary occurrence count is at most two.
The equal-top orientation adds at most two more singletons there.
Thus the actual ordered physical system admits the singleton allocation
needed for the type-zero conditional means.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1650000
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype I] {l : I → V × V}

def sparseOrientation (D : System I J A) (K : Finset J) (p : J → Finset J) : Prop :=
  (∀ i ∈ K, (p i).card ≤ 2) ∧
  (∀ i ∈ K, ∀ j ∈ K, level D i = level D j → linked D i j → j ∈ p i ∨ i ∈ p j) ∧
  (∀ i ∈ K, ∀ j ∈ p i, level D i = level D j ∧ linked D i j)

theorem orient_graph (reg : D.Regular) (hh : D.Distinct) (hg : Represents l D.raw univ)
    (K : Finset J) : ∃ p, sparseOrientation D K p := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases non : K.Nonempty
    swap
    · exact ⟨fun _ => ∅,by simp [sparseOrientation,not_nonempty_iff_eq_empty.mp non]⟩
    obtain ⟨a,ha⟩ := non
    let W := K.filter (fun i => level D i = level D a)
    have mem : a ∈ W := mem_filter.mpr ⟨ha,rfl⟩
    obtain ⟨i,hi,cap⟩ := peel_common reg hh hg (K:=W) ⟨a,mem⟩
      (m:=level D a) (fun _ ht => (mem_filter.mp ht).2)
    obtain ⟨ik,ie⟩ := mem_filter.mp hi
    obtain ⟨p,pc,pe,pl⟩ := ih (K.erase i) (erase_ssubset ik)
    refine ⟨fun j => if j = i then neighbors (linked D) W i else p j,?_,?_,?_⟩
    · intro j hj
      dsimp only
      split
      · exact cap
      exact pc j (mem_erase.mpr ⟨by assumption,hj⟩)
    · intro j hj k hk eq link
      dsimp only
      by_cases ji : j = i
      · subst j
        left
        rw [if_pos rfl]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk,eq.symm.trans ie⟩,link⟩
      by_cases ki : k = i
      · subst k
        right
        rw [if_pos rfl]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,eq.trans ie⟩,link.symm⟩
      rw [if_neg ji,if_neg ki]
      exact pe _ (mem_erase.mpr ⟨ji,hj⟩) _ (mem_erase.mpr ⟨ki,hk⟩) eq link
    · intro j hj k hk
      dsimp only at hk
      split at hk
      next ji =>
        subst j
        obtain ⟨hw,edge⟩ := mem_filter.mp hk
        exact ⟨ie.trans (mem_filter.mp hw).2.symm,edge⟩
      exact pl j (mem_erase.mpr ⟨by assumption,hj⟩) k hk

variable [Fintype J]

def labelsAt (D : System I J A) (p : J → Finset J) (j : J) : Finset A :=
  ((univ.filter (fun a => D.Top (level D j) (D.raw a))).image D.raw) ∪
    (p j).image D.mark

def assigned (D : System I J A) (p : J → Finset J) (j : J) : Finset (J × Bool) :=
  univ.filter fun z => D.mark j + D.value z.1 z.2 ∈ labelsAt D p j

theorem assigned_card (hh : D.Distinct) (p : J → Finset J) (j : J)
    (bound : (univ.filter (fun a => D.Top (level D j) (D.raw a))).card ≤ 2)
    (cap : (p j).card ≤ 2) : (assigned D p j).card ≤ 4 := by
  let f := fun z : J × Bool => D.mark j + D.value z.1 z.2
  have inj : Function.Injective f := by
    intro a b h
    obtain ⟨h1,h2⟩ := value_inj hh (add_left_cancel h)
    exact Prod.ext h1 h2
  have sub : (assigned D p j).image f ⊆ labelsAt D p j := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hz).2
  rw [← card_image_of_injective _ inj]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add (card_image_le.trans bound) (card_image_le.trans cap)))

theorem tickets (reg : D.Regular) (hh : D.Distinct) (hg : Represents l D.raw univ)
    (ordinary : ∀ k, (univ.filter fun a => D.Top k (D.raw a)).card ≤ 2) :
    Nonempty (Tickets D) := by
  obtain ⟨p,cap,edge,ok⟩ := orient_graph reg hh hg (univ : Finset J)
  refine ⟨⟨assigned D p,fun j _ => assigned_card hh p j (ordinary _) (cap _ (mem_univ _)),
    ?_,?_,?_⟩⟩
  · intro j u z hz
    have ht : D.Top (level D j) (D.mark j + D.value z.1 z.2) := by
      rcases mem_union.mp (mem_filter.mp hz).2 with raw|mark
      · obtain ⟨a,ha,h⟩ := mem_image.mp raw
        rw [← h]
        exact (mem_filter.mp ha).2
      obtain ⟨k,hk,h⟩ := mem_image.mp mark
      rw [← h,(ok _ (mem_univ _) _ hk).1]
      exact D.height_top reg (hh.nz _)
    have le : D.Top (level D j) (D.mark j) := D.height_top reg (hh.nz j)
    apply D.lower_top (D.top z.1 z.2)
    intro t h
    have he : D.mark j + (D.mark j + D.value z.1 z.2) = D.value z.1 z.2 := by
      rw [← add_assoc,double_zero,zero_add]
    rw [← he,map_add]
    rcases h.eq_or_lt with e|lt
    · rw [← e,ht.2,le.2,double_zero]
    rw [ht.1 t lt,le.1 t lt,zero_add]
  · intro j u i b a ha ns eq
    have h := (unmarked_single reg hh u ha ns eq).2
    obtain ⟨r,rfl⟩ := ha
    exact mem_filter.mpr ⟨mem_univ _,mem_union.mpr (.inl
      (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,h⟩,(cancel_left eq).symm⟩))⟩
  intro j k i b u eq h
  rcases edge j (mem_univ _) k (mem_univ _) eq.symm (linked_of h) with hj|hk
  · exact .inl (mem_filter.mpr ⟨mem_univ _,mem_union.mpr (.inr
      (mem_image.mpr ⟨k,hj,(cancel_right h).symm⟩))⟩)
  exact .inr (mem_filter.mpr ⟨mem_univ _,mem_union.mpr (.inr (mem_image.mpr ⟨j,hk,h⟩))⟩)
end Reservations.Selection.System.Transfer

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Parity Selection.System.Transfer
open scoped Classical
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

theorem singleton_tickets (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) : Nonempty (Tickets o.system) :=
  tickets (A.regular o span cut) (A.system_distinct o del cut)
    (A.actual o span cut) (A.at_most_two o span cut)
end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.singleton_tickets

end
