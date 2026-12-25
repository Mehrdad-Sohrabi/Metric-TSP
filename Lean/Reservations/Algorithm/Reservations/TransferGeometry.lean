import Reservations.TransferCounts
import Reservations.DoubleEvents

/-!
# Geometry of the debit overrides in the second donor table

When the top of the upper mark equals the lower slot index, a
representation of the upper mark uses the partner of that slot. If
the residual row is double, its two possible upper slots force the
other summand below or at the top of the lower mark. Equality is
forced when both marks are represented.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity SelectiveScan Classical
set_option maxHeartbeats 1400000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

/-- A residual row with both upper-slot representations. -/
def twice (D : System I J A) (r : A) : Prop :=
  ∃ k, ∀ b, ∃ t c, D.ht t < D.ht k ∧ r = D.value k b + D.value t c

theorem twice.repr {r : A} (h : twice D r) : D.Represented r := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨t,c,ht,he⟩ := hk true
  exact ⟨k,t,true,c,ht,he⟩

theorem cancel_left {x y z : A} (e : x = y + z) : x + y = z := by
  rw [e,add_comm y,add_assoc,double_zero,add_zero]

theorem cancel_right {x y z : A} (e : x = y + z) : x + z = y := by
  rw [e,add_assoc,double_zero,add_zero]

/-- A nonslot residual excludes the matching upper slot in the other representation. -/
theorem other_bit {i k t : J} {b c d : Bool} {r : A}
    (hr : D.Nonslot (r + D.value i b))
    (eq : r = D.value k c + D.value t d) (he : k = i) :
    c = !b := by
  subst k
  have ne : c ≠ b := by
    intro h
    subst c
    exact hr _ _ (cancel_left eq)
  cases b <;> cases c <;> simp_all

/-- If the residual after adding a slot at the mark top is a nonslot,
the represented mark has a single representation through the partner. -/
theorem single_partner {k i : J} {b : Bool}
    (ht : D.Top (D.ht i) (D.mark k)) (rep : D.Represented (D.mark k))
    (off : D.Nonslot (D.mark k + D.value i b)) :
    ∃ p : D.SinglePair k, p.k = i ∧ p.c = !b := by
  have no : ¬D.Double k := by
    rintro ⟨l,t,u,c,d,e,hlt,hlu,eq,eq'⟩
    have h := D.inj (D.unique_top (D.repr_top c d hlt eq) ht)
    have h1 := other_bit off eq h
    have h2 := other_bit off eq' h
    cases c <;> cases b <;> contradiction
  obtain ⟨l,t,c,d,hlt,eq⟩ := rep
  have he := D.inj (D.unique_top (D.repr_top c d hlt eq) ht)
  have hl := D.lower_top (D.repr_top c d hlt eq) (D.mark_lower k)
  exact ⟨⟨t,l,d,c,hlt,hl,eq.trans (add_comm _ _),no⟩,he,other_bit off eq he⟩

variable (q : D.SinglePair j)
theorem row_off : D.Nonslot (row q) :=
  D.single_nonslot q.earlier (q.pair.trans (add_comm _ _)) q.single

theorem row_nz (hh : D.Distinct) : row q ≠ 0 := by
  intro e
  have h : D.mark q.k + D.value q.i q.b + D.value q.i q.b = D.value q.i q.b := by
    change row q + _ = _
    rw [e,zero_add]
  rw [add_assoc,double_zero,add_zero] at h
  exact hh.sep _ _ _ h

theorem mark_row {p : D.SinglePair q.k} (he : p.k = q.i) :
    row q = D.mark q.i + D.value p.i p.b := by
  have h := other_bit (row_off q) (p.pair.trans (add_comm _ _)) he
  unfold row
  rw [p.pair,h,he,add_assoc,add_comm (D.value q.i _),D.partner,add_comm]

theorem high_paired (reg : D.Regular) (hh : D.Distinct)
    (hi : D.height (D.mark q.k) < D.ht q.i) (repr : D.Represented (row q)) : paired q := by
  have low : D.Below (D.ht q.i) (D.mark q.k) :=
    fun k hk => (D.height_top reg (hh.nz q.k)).1 k (by omega)
  have ht : D.Top (D.ht q.i) (row q) := by
    rw [row,add_comm]
    exact top_add_below (D.top _ _) low
  obtain ⟨u,t,c,d,lt,eq⟩ := repr
  have he := D.inj (D.unique_top (D.repr_top c d lt eq) ht)
  have ho : D.Nonslot (row q + D.value q.i q.b) := by
    rw [row,add_assoc,double_zero,add_zero]
    exact hh.sep _
  have hb := other_bit ho eq he
  refine ⟨t,d,?_⟩
  rw [hb,he] at eq
  have ha := cancel_left eq
  rw [row,add_assoc,D.partner] at ha
  exact ha

theorem equal_upper (reg : D.Regular) (hh : D.Distinct)
    (eq : D.height (D.mark q.k) = D.ht q.i) (rep : D.Represented (D.mark q.k)) :
    ∃ p : D.SinglePair q.k, p.k = q.i := by
  have ht := D.height_top reg (hh.nz q.k)
  rw [eq] at ht
  obtain ⟨p,h,_⟩ := single_partner ht rep (row_off q)
  exact ⟨p,h⟩

theorem paired_35 (reg : D.Regular) (hh : D.Distinct)
    (hi : D.height (D.mark q.k) < D.ht q.i) (repr : D.Represented (row q))
    (lower : D.Represented (D.mark q.i)) : Case35 q := by
  obtain ⟨t,b,h⟩ := high_paired q reg hh hi repr
  exact .inl ⟨lower,t,b,(add_comm _ _).trans h⟩

theorem unpaired_35 (reg : D.Regular) (hh : D.Distinct)
    (eq : D.height (D.mark q.k) = D.ht q.i)
    (upper : D.Represented (D.mark q.k)) (lower : ¬ D.Represented (D.mark q.i))
    (repr : D.Represented (row q)) : Case35 q := by
  obtain ⟨p,he⟩ := equal_upper q reg hh eq upper
  exact .inr ⟨lower,p,he,by rw [← mark_row q he]; exact repr⟩

/-- The second summand cannot be above the top of the other mark.
Otherwise one of the two representations would identify that mark with a slot. -/
theorem twice_below (reg : D.Regular) (hh : D.Distinct)
    {p : D.SinglePair q.k} (he : p.k = q.i) (h : twice D (row q)) :
    D.ht p.i ≤ D.height (D.mark q.i) := by
  obtain ⟨k,hs⟩ := h
  by_contra! bad
  have lo : D.Below (D.ht p.i) (D.mark q.i) :=
    fun k hk => (D.height_top reg (hh.nz q.i)).1 k (by omega)
  have ht : D.Top (D.ht p.i) (row q) := by
    rw [mark_row q he,add_comm]
    exact top_add_below (D.top _ _) lo
  obtain ⟨t,c,lt,eq⟩ := hs p.b
  have he' := D.inj (D.unique_top (D.repr_top p.b c lt eq) ht)
  rw [he',mark_row q he,add_comm (D.mark q.i)] at eq
  exact hh.sep _ _ _ (add_left_cancel eq)

/-- When the lower mark is represented the two tops must coincide.
With distinct tops the three lower summands would be a dependent triple. -/
theorem twice_equal (reg : D.Regular) (hh : D.Distinct)
    {p : D.SinglePair q.k} (he : p.k = q.i) (h : twice D (row q))
    (lower : D.Represented (D.mark q.i)) : D.ht p.i = D.height (D.mark q.i) := by
  apply (twice_below q reg hh he h).antisymm
  obtain ⟨k,hs⟩ := h
  obtain ⟨u,t,c,d,lt,eq⟩ := lower
  have ht := D.height_top reg (hh.nz q.i)
  by_contra! bad
  have lo : D.Below (D.height (D.mark q.i)) (D.value p.i p.b) :=
    fun l hl => (D.top p.i p.b).1 l (by omega)
  have ht' : D.Top (D.height (D.mark q.i)) (row q) := by
    rw [mark_row q he]
    exact top_add_below ht lo
  obtain ⟨v,f,hv,ef⟩ := hs c
  have hu := D.unique_top (D.repr_top c d lt eq) ht
  have hk := D.unique_top (D.repr_top c f hv ef) ht'
  have hku := D.inj (hk.trans hu.symm)
  rw [hku,mark_row q he,eq,add_assoc] at ef
  exact slot_add_slot_ne hh _ _ _ _ _ _ (add_left_cancel ef)

theorem two_overrides (reg : D.Regular) (hh : D.Distinct)
    (eq : D.height (D.mark q.k) = D.ht q.i)
    (upper : D.Represented (D.mark q.k)) (h : twice D (row q)) :
    Override q 66 ∧ (D.Represented (D.mark q.i) → Override q 132) := by
  obtain ⟨p,he⟩ := equal_upper q reg hh eq upper
  have le := twice_below q reg hh he h
  refine ⟨⟨p,he,le,.inl le_rfl⟩,?_⟩
  intro lower
  have he' := twice_equal q reg hh he h lower
  have ht := D.height_top reg (hh.nz q.i)
  rw [← he'] at ht
  have off : D.Nonslot (D.mark q.i + D.value p.i p.b) := by
    rw [← mark_row q he]
    exact row_off q
  obtain ⟨v,hv,hb⟩ := single_partner ht lower off
  exact ⟨p,he,le,.inr ⟨le_rfl,v,by rw [hv,hb]⟩⟩
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.two_overrides
