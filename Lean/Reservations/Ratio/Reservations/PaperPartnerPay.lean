import Reservations.PaperPartnerMask

/-!
# Clipped entries used by a represented donor

The C keys 16,55,66 are full and the B key 44 gives at least half
for the actual single layouts. In particular the argument need not
appeal to a separate circuit exclusion of layout 200.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

def probeB (L : Layout) (t : Bool) (k : ℕ) : Int :=
  clipZ (((entries L 1 t).find? (fun z => z.key == k)).getD ⟨k,0,0,[]⟩ |>.neg t)

theorem table_B_probeB (L : Layout) (t : Bool) (k : ℕ) :
    tableSource L ⟨1,0,t,k⟩ = (probeB L t k : ℝ)/50000000000 := by
  let u : Data := (1,0,t)
  change tableSource L (decode ⟨u,k⟩) = _
  have eq : lookup (Reservations.Selection.table L u) k =
      ((Reservations.Selection.table L u).find? (fun z => z.key == k)).getD ⟨k,0,0,[]⟩ := by
    cases h : (Reservations.Selection.table L u).find? (fun z => z.key == k) with
    | none =>
      have miss : ¬ ∃ c ∈ Reservations.Selection.table L u, c.key = k := by
        rintro ⟨c,hc,e⟩
        exact List.find?_eq_none.mp h c hc (by simp [e])
      rw [lookup,dite_eq_right miss]
      rfl
    | some c =>
      have e : c.key = k := eq_of_beq (List.find?_some (p:=fun z : Cell => z.key == k) h)
      have h₁ := lookup_mem (actual_checked L) u (List.mem_of_find?_eq_some h)
      rw [e] at h₁
      exact h₁
  have r : rightBit u = t := by simp [rightBit,u]
  rw [tableSource_decode,eq,r]
  unfold u
  rw [table_B]
  rfl

theorem source_C_full (L : Layout) (h : L = .l100 ∨ L = .l200) (t : Bool) {k : ℕ}
    (hk : k = 16 ∨ k = 55 ∨ k = 66) : 1 ≤ tableSource L ⟨0,0,t,k⟩ := by
  rw [table_C_probe,le_div_iff₀ (by norm_num),one_mul]
  have test : 50000000000 ≤ probe L t k := by
    rcases h with rfl|rfl <;> cases t <;> rcases hk with rfl|rfl|rfl <;> decide +kernel
  exact_mod_cast test

theorem source_B_half (L : Layout) (h : L = .l100 ∨ L = .l200) (t : Bool) :
    1/2 ≤ tableSource L ⟨1,0,t,44⟩ := by
  rw [table_B_probeB,le_div_iff₀ (by norm_num)]
  have test : 25000000000 ≤ probeB L t 44 := by
    rcases h with rfl|rfl <;> cases t <;> decide +kernel
  norm_num
  exact_mod_cast test

theorem single_layout (p : D.SinglePair j) :
    (Profile.single p).code = .l100 ∨ (Profile.single p).code = .l200 := by
  by_cases h : D.pairedChild j <;> simp [Profile.code,h]

theorem partner_bit (q : D.SinglePair j) (p : D.SinglePair q.k) (pk : p.k = q.i) :
    p.c = !q.b := other_bit (row_off q) (p.pair.trans (add_comm _ _)) pk

theorem partner_slot (q : D.SinglePair j) (p : D.SinglePair q.k) (pk : p.k = q.i)
    (x : Mask A) (v : F)
    (a : x (D.mark q.i) = 0) (c : x (D.value q.i q.b) = v) (h : x (D.mark q.k) = 0) :
    x (D.value p.i p.b) = v := by
  have t : x (D.value p.k p.c) = v := by rw [pk,active_bit _ q.b a,c]
  have z := h
  rw [p.pair,map_add,t] at z
  exact add_right_cancel (z.trans (double_zero _).symm)

theorem partner_C_read (q : D.SinglePair j) (p : D.SinglePair q.k) (pk : p.k = q.i)
    (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = 55)
    (pos : x (D.mark p.i) ≠ 0 ∨ s p.i = p.b) :
    1 ≤ tableSource (Profile.single p).code ((Profile.single p).read x s) := by
  obtain ⟨l,r⟩ := (key55_iff q x s).mp a
  obtain ⟨la,lv,ln⟩ := symbol_five.mp l
  obtain ⟨ra,rv,_⟩ := symbol_five.mp r
  have z := partner_slot q p pk x 0 la lv ra
  have upper : D.symbol x s p.k p.c = 6 := by
    rw [symbol,pk,active_bit _ q.b la,lv,la,partner_bit q p pk,bool_neP ln]
    simp [digit]
  have lower : D.symbol x s p.i p.b = 1 ∨ D.symbol x s p.i p.b = 6 := by
    rcases binary (x (D.mark p.i)) with h | h
    · have pp := pos.resolve_left (not_not.mpr h)
      simp [symbol,digit,z,pp,h]
    simp [symbol,digit,z,h]
  simp only [Profile.read,singlePanel,ra,upper,(active_bit p.zero q.c ra).trans rv]
  apply source_C_full _ (single_layout p)
  rcases lower with h|h <;> rw [h] <;> decide

theorem partner_B_read (q : D.SinglePair j) (p : D.SinglePair q.k) (pk : p.k = q.i)
    (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = 33)
    (m : x (D.mark p.i) = 0) (pos : s p.i = p.b) :
    1/2 ≤ tableSource (Profile.single p).code ((Profile.single p).read x s) := by
  obtain ⟨l,r⟩ := (key33_iff q x s).mp a
  obtain ⟨la,lv,ln⟩ := symbol_three.mp l
  obtain ⟨ra,rv,_⟩ := symbol_three.mp r
  have z := partner_slot q p pk x 1 la lv ra
  have upper : D.symbol x s p.k p.c = 4 := by
    rw [symbol,pk,active_bit _ q.b la,lv,la,partner_bit q p pk,bool_neP ln]
    simp [digit]
  have lower : D.symbol x s p.i p.b = 4 := by simp [symbol,digit,z,pos,m]
  simp only [Profile.read,singlePanel,ra,upper,lower,(active_bit p.zero q.c ra).trans rv]
  exact source_B_half _ (single_layout p) _

variable [Fintype J]
theorem partner_C_pay (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) (p : D.SinglePair q.k) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = 55)
    (pos : x (D.mark p.i) ≠ 0 ∨ s p.i = p.b) :
    1 ≤ panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  have bnd := upper_table_point Z w q x s a
  rw [hp] at bnd
  exact (partner_C_read q p pk x s a pos).trans bnd

theorem partner_B_pay (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) (p : D.SinglePair q.k) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = 33)
    (m : x (D.mark p.i) = 0) (pos : s p.i = p.b) :
    1/2 ≤ panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  obtain ⟨hi,_,hs⟩ := symbol_three.mp ((key33_iff q x s).mp a).2
  have blind : (Z q.k).read x (flip j s) = (Z q.k).read x s := by
    apply (readable_read (Z q.k)).2
    intro t ht
    have ne : t ≠ j := by intro eq; rw [eq] at ht; have := q.below; omega
    simp only [flip,ne,↓reduceIte]
  have bound := src_ge_table_all Z w (D.ht_ne q.below) hi hs blind
    (w.floor_nonneg _ _ _ _) (w.floor_nonneg _ _ _ _)
  rw [hp] at bound
  unfold panelExcess clipSum Profile.event
  rw [ind_oneP a,one_mul]
  exact le_min (by norm_num)
    (le_add_of_le_of_nonneg ((partner_B_read q p pk x s a m pos).trans bound)
      (w.src_range _ _ _ _ _).1)

end Reservations.Selection.System.Transfer
