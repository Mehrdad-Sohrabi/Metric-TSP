import Reservations.PaperPartnerLong

/-!
# Payments by a single lower donor using the opposite of w

The lower witness z agrees in first bit with w on an active pair.
An inactive z or a positive z pays on J_C. An active positive z
gives half a unit on J_B. Keeping the signs of z separate gives
the precise two mask means needed below.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {i j : J}

theorem slot_pair (p : D.SinglePair i) (x : Mask A) (h : x (D.mark i) = 0) :
    x (D.value p.i p.b) = x (D.value p.k p.c) := by
  rw [p.pair,map_add] at h
  exact add_right_cancel (h.trans (double_zero _).symm)

theorem single_good_C (p : D.SinglePair i) (x : Mask A) (s : J → Bool) {d : Bool}
    (act : D.symbol x s i d = 5) (a : x (D.mark p.k) = 0)
    (v : x (D.value p.k p.c) = 0) (pos : s p.k = p.c)
    (keep : x (D.mark p.i) ≠ 0 ∨ s p.i = p.b) :
    1 ≤ tableSource (Profile.single p).code ((Profile.single p).read x s) := by
  obtain ⟨on,va,_⟩ := symbol_five.mp act
  have b := (slot_pair p x on).trans v
  have u : D.symbol x s p.k p.c = 6 := by simp [symbol,digit,a,v,pos]
  have l : D.symbol x s p.i p.b = 1 ∨ D.symbol x s p.i p.b = 6 := by
    rcases binary (x (D.mark p.i)) with h | h
    · have pp := keep.resolve_left (not_not.mpr h)
      simp [symbol,digit,b,pp,h]
    simp [symbol,digit,b,h]
  simp only [Profile.read,singlePanel,on,u,(active_bit p.zero d on).trans va]
  apply source_C_full _ (single_layout p)
  rcases l with h|h <;> rw [h] <;> decide

theorem single_good_B (p : D.SinglePair i) (x : Mask A) (s : J → Bool) {d : Bool}
    (act : D.symbol x s i d = 3) (a : x (D.mark p.k) = 0)
    (v : x (D.value p.k p.c) = 1) (pos : s p.k = p.c)
    (on : x (D.mark p.i) = 0) (keep : s p.i = p.b) :
    1/2 ≤ tableSource (Profile.single p).code ((Profile.single p).read x s) := by
  obtain ⟨m,va,_⟩ := symbol_three.mp act
  have b := (slot_pair p x m).trans v
  have u : D.symbol x s p.k p.c = 4 := by simp [symbol,digit,a,v,pos]
  have l : D.symbol x s p.i p.b = 4 := by simp [symbol,digit,b,on,keep]
  simp only [Profile.read,singlePanel,m,u,l,(active_bit p.zero d m).trans va]
  exact source_B_half _ (single_layout p) _

def twin_C (D : System I J A) (z : J) (c : Bool) (x : Mask A) (s : J → Bool) :=
  1 - miss (D.mark z) x * ind (s z = !c)

def twin_B (D : System I J A) (z : J) (c : Bool) (x : Mask A) (s : J → Bool) :=
  (1/2 : ℝ) * (miss (D.mark z) x * ind (s z = c))

theorem twin_read {z : J} (lt : D.ht z < D.ht i) (c : Bool) :
    D.Readable (D.ht i) (twin_C D z c) ∧ D.Readable (D.ht i) (twin_B D z c) := by
  have h := ((readable_mark (D:=D) z).mono lt.le).comp₂ (Readable.coin lt) Prod.mk
  exact ⟨h.comp (fun p => 1 - ind (p.1=0) * ind (p.2 = !c)),
    h.comp (fun p => 1/2 * (ind (p.1=0) * ind (p.2=c)))⟩

variable [Fintype J]

theorem lower_source_point (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) {x : Mask A} {s : J → Bool} {n : ℕ}
    (h : n = 55 ∨ n = 33) (a : ((Profile.single q).item x s).key = n) :
    tableSource (Z q.i).code ((Z q.i).read x s) ≤
      panelExcess (Profile.single q) n (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  have hn : x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
    rcases h with rfl|rfl
    · obtain ⟨m,_,k⟩ := symbol_five.mp ((key55_iff q x s).mp a).1
      exact ⟨m,k⟩
    obtain ⟨m,_,k⟩ := symbol_three.mp ((key33_iff q x s).mp a).1
    exact ⟨m,k⟩
  have ji := q.earlier.trans q.below
  have blind : (Z q.i).read x (flip j s) = (Z q.i).read x s := by
    apply (readable_read (Z q.i)).2
    intro t ht
    have ne : t ≠ j := by intro eq;rw [eq] at ht;omega
    simp only [flip,ne,↓reduceIte]
  have le := src_ge_table_all Z w (D.ht_ne ji) hn.1 hn.2 blind
    (w.floor_nonneg _ _ _ _) (w.floor_nonneg _ _ _ _)
  unfold panelExcess Profile.event
  rw [ind_oneP a,one_mul]
  exact le_min (tableSource_range _ _).2
    (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 le)

theorem twin_offers (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) (p : D.SinglePair q.k) (pk : p.k = q.i)
    (h : D.SinglePair q.i) (hz : Z q.i = .single h) (hk : h.k = p.i) (hc : h.c = !p.b) :
    OffersPartner w q p true (twin_C D h.i h.b) ∧
      OffersPartner w q p false (twin_B D h.i h.b) := by
  constructor
  · intro x s e m n
    have he : ((Profile.single q).item x s).key = 55 := e
    have pay := lower_source_point Z w q (Or.inl rfl) he
    rw [hz] at pay
    refine le_trans ?_ pay
    by_cases keep : x (D.mark h.i) ≠ 0 ∨ s h.i = h.b
    · obtain ⟨a,c⟩ := (key55_iff q x s).mp he
      obtain ⟨on,v,_⟩ := symbol_five.mp a
      have bit := partner_slot q p pk x 0 on v (symbol_five.mp c).1
      have full := single_good_C h x s a (by rw [hk];exact m)
        (by rw [hk,active_bit _ p.b m,bit]) (by rw [hk,hc,bool_neP n]) keep
      exact (sub_le_self _ (mul_nonneg (ind_nonneg _) (ind_nonneg _))).trans full
    push Not at keep
    rw [twin_C,show miss (D.mark h.i) x = 1 from ind_oneP keep.1,ind_oneP (bool_neP keep.2),
      mul_one,sub_self]
    exact (tableSource_range _ _).1
  intro x s e m n
  have he : ((Profile.single q).item x s).key = 33 := e
  have pay := lower_source_point Z w q (Or.inr rfl) he
  rw [hz] at pay
  refine le_trans ?_ pay
  by_cases keep : x (D.mark h.i) = 0 ∧ s h.i = h.b
  · obtain ⟨a,c⟩ := (key33_iff q x s).mp he
    obtain ⟨on,v,_⟩ := symbol_three.mp a
    have bit := partner_slot q p pk x 1 on v (symbol_three.mp c).1
    rw [twin_B,show miss (D.mark h.i) x = 1 from ind_oneP keep.1,ind_oneP keep.2,mul_one,mul_one]
    exact single_good_B h x s a (by rw [hk];exact m)
      (by rw [hk,active_bit _ p.b m,bit]) (by rw [hk,hc,bool_neP n]) keep.1 keep.2
  rw [twin_B,miss,ind_mul_ind,ind_zeroP keep,mul_zero]
  exact (tableSource_range _ _).1

end Reservations.Selection.System.Transfer
