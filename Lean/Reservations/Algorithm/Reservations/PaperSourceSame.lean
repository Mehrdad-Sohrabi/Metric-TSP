import Reservations.TransferCategory

/-!
# Source estimates when the lower donor is the upper mark's top

The upper single has to use the partner of the lower donor. On J_C
the other witness has bit zero. Pairing its two orientations gives
one full contribution in total, whether its mark is active or not.
This avoids any independence requirement on that mark.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 3000000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- Computable equivalent of the choice-based lookup. -/
def probe (L : Layout) (t : Bool) (k : ℕ) : Int :=
  clipZ (((entries L 2 t).find? (fun z => z.key == k)).getD ⟨k,0,0,[]⟩ |>.neg t)

theorem table_C_probe (L : Layout) (t : Bool) (k : ℕ) :
    tableSource L ⟨0,0,t,k⟩ = (probe L t k : ℝ)/50000000000 := by
  let u : Data := (0,0,t)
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
  rw [table_C]
  rfl

/-- Keys 16 and 66 have the needed half and full payments, respectively. -/
theorem c_source_values (L : Layout) (h : L = .l100 ∨ L = .l200) (t : Bool) :
    1/2 ≤ tableSource L ⟨0,0,t,16⟩ ∧ 1 ≤ tableSource L ⟨0,0,t,66⟩ := by
  rw [table_C_probe,table_C_probe]
  have test : 25000000000 ≤ probe L t 16 ∧ 50000000000 ≤ probe L t 66 := by
    rcases h with rfl|rfl <;> cases t <;> decide +kernel
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    norm_num
    exact_mod_cast test.1
  rw [le_div_iff₀ (by norm_num),one_mul]
  exact_mod_cast test.2

theorem c_source_pair (L : Layout) (h : L = .l100 ∨ L = .l200) (t : Bool) (x : F) (a e : Bool) :
    1 ≤ tableSource L ⟨0,0,t,10 * digit 0 x (decide (a = e)) + 6⟩ +
      tableSource L ⟨0,0,t,10 * digit 0 x (decide ((!a) = e)) + 6⟩ := by
  obtain ⟨h1,h2⟩ := c_source_values L h t
  have hn := (tableSource_range L ⟨0,0,t,56⟩).1
  rcases binary x with rfl|rfl <;> cases a <;> cases e <;>
    norm_num [digit] <;> linarith only [h1,h2,hn]

theorem wrong_upper_slot {j : J} (q : D.SinglePair j) {k : J} {e : Bool}
    (lt : D.ht k < D.ht q.i) :
    D.mark q.k ≠ D.value q.i q.b + D.value k e := by
  intro eq
  apply q.single
  refine ⟨q.k,q.i,k,q.c,q.b,e,q.earlier,lt.trans q.earlier,
    q.pair.trans (add_comm _ _),?_⟩
  have u : D.value q.i q.b = D.mark q.k + D.value k e := by
    rw [eq,add_assoc,double_zero,add_zero]
  rw [q.pair,u,←D.partner q.k q.c]
  calc
    _ = D.value q.k q.c + D.value q.k q.c + (D.value q.k (!q.c) + D.value k e) := by abel
    _ = _ := by rw [double_zero,zero_add]

theorem same_top_single {j : J} (q : D.SinglePair j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) : ¬D.Double q.k := by
  rintro ⟨m,a,k,u,v,e,am,km,h,g⟩
  have eq : m = q.i := D.inj (D.unique_top (D.repr_top u v am h) top)
  subst m
  by_cases f : u = q.b
  · rw [f] at h
    exact wrong_upper_slot q am h
  rw [bool_neP f,Bool.not_not] at g
  exact wrong_upper_slot q km g

theorem same_source_pair {j : J} (q : D.SinglePair j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (p : D.SinglePair q.k)
    (x : Mask A) (s : J → Bool) (act : ((Profile.single q).item x s).key = 55) :
    1 ≤ tableSource (Profile.single p).code ((Profile.single p).read x s) +
      tableSource (Profile.single p).code ((Profile.single p).read x (flip p.i s)) := by
  obtain ⟨a,b⟩ := (key55_iff q x s).mp act
  obtain ⟨lo,lv,ls⟩ := symbol_five.mp a
  obtain ⟨hi,hv,_⟩ := symbol_five.mp b
  have rep := p.pair.trans (add_comm _ _)
  have ki : p.k = q.i := D.inj (D.unique_top (D.repr_top p.c p.b p.earlier rep) top)
  have pc : p.c ≠ q.b := by
    intro e
    have h := p.earlier
    rw [ki,e] at rep
    rw [ki] at h
    exact wrong_upper_slot q h rep
  have upper : x (D.value p.k p.c) = 0 := by rw [ki,active_bit _ q.b lo,lv]
  have low : x (D.value p.i p.b) = 0 := by
    have h := hi
    rw [p.pair,map_add,upper,add_zero] at h
    exact h
  have own := (active_bit p.zero q.c hi).trans hv
  have label : D.symbol x s p.k p.c = 6 := by
    have sign : s p.k = p.c := by rw [ki,bool_neP ls,bool_neP pc]
    have lab : x (D.mark p.k) = 0 := ki.symm ▸ lo
    simp [symbol,digit,upper,lab,sign]
  have ne := D.ht_ne p.earlier
  have nei := D.ht_ne (p.earlier.trans p.below)
  have same : D.symbol x (flip p.i s) p.k p.c = 6 := by
    simpa only [symbol,flip,ne,↓reduceIte] using label
  have layout : (Profile.single p).code = .l100 ∨ (Profile.single p).code = .l200 := by
    by_cases h : D.pairedChild q.k <;> simp [Profile.code,h]
  simp only [Profile.read,singlePanel,own,hi,label,same]
  simp only [symbol,low,flip,nei,↓reduceIte]
  exact c_source_pair _ layout _ _ _ _

variable [Fintype J]

theorem upper_table_point (Z : D.Family) (w : OwnerPlan Z) {j : J}
    (q : D.SinglePair j) (x : Mask A) (s : J → Bool)
    (act : ((Profile.single q).item x s).key = 55) :
    tableSource (Z q.k).code ((Z q.k).read x s) ≤
      panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  obtain ⟨hi,_,hs⟩ := symbol_five.mp ((key55_iff q x s).mp act).2
  have blind : (Z q.k).read x (flip j s) = (Z q.k).read x s := by
    apply (readable_read (Z q.k)).2
    intro t ht
    have ne : t ≠ j := by intro eq; rw [eq] at ht; have := q.below; omega
    simp only [flip,ne,↓reduceIte]
  have bound := src_ge_table_all Z w (D.ht_ne q.below) hi hs blind
    (w.floor_nonneg _ _ _ _) (w.floor_nonneg _ _ _ _)
  unfold panelExcess clipSum Profile.event
  rw [ind_oneP act,one_mul]
  exact le_min (tableSource_range _ _).2
    (le_add_of_le_of_nonneg bound (w.src_range _ _ _ _ _).1)

theorem meanBounds_same_slot (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k))
    (hα : (w.numbers j).α ≤ 192) (hβ : (w.numbers j).β = 0)
    (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have easy (k : ℕ) (x : Mask A) (s : J → Bool) :
      0 ≤ panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s :=
    mul_nonneg (ind_nonneg _) (le_min zero_le_one
      (add_nonneg (w.src_range j q.k q.c x s).1 (w.src_range j q.i q.b x s).1))
  refine ⟨?_,meanB_of_beta_zero (w.numbers j) hβ j b C (easy 33)⟩
  let f := panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
  unfold Totals.takeC
  cases hz : Z q.k with
  | empty no =>
    have bound : D.stageMean j b C (!C) ((Profile.single q).event 55) ≤ D.stageMean j b C (!C) f := by
      apply D.stage_mono
      intro x s
      by_cases act : ((Profile.single q).item x s).key = 55
      · obtain ⟨a,c⟩ := (key55_iff q x s).mp act
        obtain ⟨low,vl,_⟩ := symbol_five.mp a
        obtain ⟨high,_,hs⟩ := symbol_five.mp c
        have h0 : number (Z q.k).code = 0 := by rw [hz];rfl
        have pay := src_upper_one reg hh Z w hw hfr q q.b top h0 high hs
          (by rw [map_add,high,vl,zero_add]) low
        unfold f panelExcess clipSum
        rw [show (Profile.single q).event 55 x s = 1 from ind_oneP act,one_mul]
        exact le_min le_rfl (le_add_of_le_of_nonneg pay (w.src_range _ _ _ _ _).1)
      exact (ind_zeroP act).le.trans (easy 55 x s)
    unfold f at bound
    linarith only [bound,hα,freq]
  | single p =>
    have ji := D.ht_ne (p.earlier.trans (p.below.trans q.below))
    have bound : D.stageMean j b C (!C) ((Profile.single q).event 55) ≤
        D.stageMean j b C (!C) (fun x s => f x s + f x (flip p.i s)) := by
      apply D.stage_mono
      intro x s
      by_cases act : ((Profile.single q).item x s).key = 55
      · have ki : p.k = q.i := D.inj (D.unique_top
          (D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _))) top)
        have lower : q.i ≠ p.i := by rw [←ki];exact D.ht_ne p.earlier
        have upper := D.ht_ne (p.earlier.trans p.below)
        have act' : ((Profile.single q).item x (flip p.i s)).key = 55 := by
          apply (key55_iff q x _).mpr
          simpa only [symbol,flip,lower,upper,↓reduceIte] using (key55_iff q x s).mp act
        have p₀ := upper_table_point Z w q x s act
        have p₁ := upper_table_point Z w q x (flip p.i s) act'
        rw [hz] at p₀ p₁
        exact (ind_le_one _).trans ((same_source_pair q top p x s act).trans (add_le_add p₀ p₁))
      exact (ind_zeroP act).le.trans (add_nonneg (easy 55 x s) (easy 55 x (flip p.i s)))
    rw [D.stage_add,stage_flip ji.symm b C (!C) f] at bound
    unfold f at bound
    linarith only [bound,hα,freq]
  | double p =>
    exact (same_top_single q top ⟨_,_,_,_,_,_,p.lt,p.lt',p.left,p.right⟩).elim

end Reservations.Selection.System.Transfer
