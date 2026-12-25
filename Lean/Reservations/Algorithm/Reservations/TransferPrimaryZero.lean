import Reservations.TransferPrimary

/-!
# The primary count for n = 0

In the absence of a representation of r no triple is possible.
The only singleton is the other upper slot. Its positive-C test
costs 1/8, and the key-55 coverage saves 1/32. When the lower
slot lies above the upper mark, the ordinary test is impossible
and the other orientation at the lower donor also pays.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {Z : D.Family} {j i k : J} {b : Bool} {x : Mask A} {s : J → Bool}
  (reg : D.Regular) (hh : D.Distinct)
  (q : D.SinglePair j) (hz : Z j = .single q) (hpc : ¬D.pairedChild j)
  (un : ¬D.Represented (row q))

theorem row_identity : row q = D.mark j + D.value q.k (!q.c) := by
  rw [row,q.pair,add_assoc,D.partner,add_comm]

include hh un in
theorem no_triple (x : Mask A) (s : J → Bool) : ¬D.TripleEvent x s j := by
  have impossible {k l : J} {b c e : Bool} (ne : k ≠ l)
      (eq : D.mark j = D.value q.k b + (D.value k c + D.value l e)) : False := by
    by_cases same : b = q.c
    · rw [same] at eq
      have h := (cancel_right q.pair).symm.trans (cancel_left eq)
      exact slot_add_slot_ne hh _ _ _ _ _ _ h.symm
    have opp : b = !q.c := by cases b <;> cases h : q.c <;> simp_all
    rw [opp] at eq
    apply un
    rw [row_identity,cancel_left eq]
    exact D.repr_pair (fun t => ne (D.inj t)) c e
  rintro ⟨_,i,k,l,b,c,e,ik,il,kl,eq,_⟩
  have htop := D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  rcases triple_top_owner ik il kl eq htop with a|a|a
  · subst i
    exact impossible kl eq
  · subst k
    exact impossible il (b:=c) (c:=b) (e:=e) (by rw [eq];abel)
  subst l
  exact impossible ik (b:=e) (c:=b) (e:=c) (by rw [eq];abel)

include reg hh in
theorem strict_slot (eq : D.mark j = D.mark k + D.value i b)
    (lt : level D k < level D j) : i = q.k ∧ b = !q.c := by
  have same : D.ht q.k = level D j := D.unique_top
    (D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))) (D.height_top reg (hh.nz j))
  have e := D.inj ((strict_top reg hh eq lt).trans same.symm)
  subst i
  have ne : b ≠ q.c := by
    intro h
    rw [h] at eq
    exact hh.sep k q.i q.b ((cancel_right eq).symm.trans (cancel_right q.pair))
  exact ⟨rfl,by cases b <;> cases h : q.c <;> simp_all⟩

include reg hh hz hpc un in
theorem primary_slot (ev : primary Z j x s) : D.PositiveC x s q.k (!q.c) := by
  rcases ev.2 with (up|one|three)|⟨k,i,b,lt,h,_⟩
  · have h := up.1
    rw [hz,code_single q hpc] at h
    contradiction
  · obtain ⟨_,i,b,a,oa,ns,eq,pc⟩ := one
    obtain ⟨rfl,rfl⟩ := single_event_slot reg hh q oa ns eq
    exact pc
  · exact (no_triple hh q un x s three.event).elim
  obtain ⟨rfl,rfl⟩ := strict_slot reg hh q h.2.2.1 lt
  exact h.2.2.2

include reg hh in
theorem key_cost (hp : ¬D.pairedChild j) :
    D.chargeMean j ((Profile.single q).event 55) = 1/32 := by
  have read : D.Readable (D.ht j) ((Profile.single q).event 55) := by
    have a := readable_symbol_le (D:=D) (q.earlier.trans q.below) q.b
    have b := readable_symbol_le (D:=D) q.below q.c
    exact Readable.of_eq (a.comp₂ b (fun s t => ind (10*s + t = 55)))
      (fun x s => by unfold Profile.event; rw [single_key])
  rw [← stage_charge (early_of_readable read) true false]
  exact (Profile.single q).type1_freq reg hh (code_single q hp) _ _ _ 55 (by decide)

theorem key_properties (key : ((Profile.single q).item x s).key = 55) :
    D.PositiveC x s q.k (!q.c) ∧ x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
  obtain ⟨a,v⟩ := (key55_iff q x s).mp key
  obtain ⟨ma,_,na⟩ := symbol_five.mp a
  obtain ⟨mv,bit,neg⟩ := symbol_five.mp v
  have pc : s q.k = !q.c := by cases h : s q.k <;> cases e : q.c <;> simp_all
  exact ⟨⟨mv,by rw [← D.mark_partner q.k q.c,map_add,mv,add_zero,bit],pc⟩,ma,na⟩

theorem charge_unit (pc : D.PositiveC x s i b) : D.singleCharge i b x s = 1 := by
  simp [singleCharge,miss,ind,pc.1,pc.2.1,pc.2.2]

include hz hpc in
theorem no_primary55 (ev : primary Z j x s) : ((Profile.single q).item x s).key ≠ 55 := by
  intro key
  apply ev.1
  rw [hz]
  exact protected_of_identical _ (.inl (code_single q hpc)) (by rw [key]; decide)

include reg hh hz hpc un

theorem bound1536 : primaryCount Z j ≤ 1536 := by
  let m := fun x s => ind (primary Z j x s)
  let f := (Profile.single q).event 55
  have h : D.chargeMean j (fun x s => m x s + f x s) ≤ D.chargeMean j (D.singleCharge q.k (!q.c)) := by
    apply D.charge_mono
    intro x s
    by_cases ev : primary Z j x s
    · rw [charge_unit (primary_slot reg hh q hz hpc un ev)]
      simp [m,f,ind,Profile.event,ev,no_primary55 q hz hpc ev]
    by_cases key : ((Profile.single q).item x s).key = 55
    · rw [charge_unit (key_properties q key).1]
      simp [m,f,ind,Profile.event,ev,key]
    simp only [m,f,ind,Profile.event,ev,key,ite_false,zero_add]
    exact mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
  rw [D.charge_add,D.single_mean hh reg q.below,key_cost reg hh q hpc] at h
  change 16384 * D.chargeMean j m ≤ 1536
  linarith

theorem primary_high (lt : D.height (D.mark q.k) < D.ht q.i) (ev : primary Z j x s) :
    x (D.mark q.i) ≠ 0 := by
  intro hit
  have top : D.Top (D.ht q.i) (row q) := by
    rw [row,add_comm]
    exact top_add_below (D.top _ _) (fun l hl => (D.height_top reg (hh.nz q.k)).1 l (by omega))
  have pc := primary_slot reg hh q hz hpc un ev
  rcases ev.2 with (up|one|three)|⟨k,i,b,hl,h,_,off⟩
  · have h := up.1
    rw [hz,code_single q hpc] at h
    contradiction
  · obtain ⟨_,i,b,a,oa,ns,eq,_⟩ := one
    obtain ⟨rfl,rfl⟩ := single_event_slot reg hh q oa ns eq
    rw [row_identity,cancel_left eq] at top
    obtain ⟨r,rfl⟩ := oa
    obtain ⟨c,ec⟩ := reg.only _ _ top
    exact ns ⟨_,c,ec⟩
  · exact (no_triple hh q un x s three.event).elim
  obtain ⟨rfl,rfl⟩ := strict_slot reg hh q h.2.2.1 hl
  have eq : row q = D.mark k := (row_identity q).trans (cancel_right h.2.2.1)
  rw [eq] at top un
  apply (off.resolve_left (unlocked hz hit)).1
  exact ⟨no_code un,.inl ⟨h.2.1,q.i,q.b,top,by
    rw [← eq,row,add_assoc,double_zero,add_zero,pc.1],hit⟩⟩
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.bound1536
#print axioms Reservations.Selection.System.Transfer.primary_high
