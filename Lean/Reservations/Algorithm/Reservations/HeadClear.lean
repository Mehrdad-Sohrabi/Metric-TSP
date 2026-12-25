import Reservations.CutRewrite
import Reservations.TightGrid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The clearing bound (head:clear)

Both pools of a paid link are cleared when one of its two children contains the root. The link's
price is its region's price (`paid_price`), its common portions sit on labels between its two
children (`paid_between`), and a link with a removed child carries none (`paid_accept`). So at a
region `R` the cleared links are those at the child `U ∋ root`, their portions cross `δU`, and the
portions of all links on one label are at most its mass. Hence (`clearedTotal_le_regions`)

  `C_r ≤ ∑_R ∑_{U ∈ R.children, root ∈ U, U remaining} 2·s_R·x(δU)`,

and, since at most one child of `R` contains the root (`clearedTotal_le_headClear`),

  `C_r ≤ 4·∑_{R ∋ root} s_R + 2·∑_R ∑_{U ∋ root remaining} s_R·e(U)`,

the paper's `C_r ≤ 4S₀ + 2∑_{D remaining, r ∈ D} s⁺(D)e(D)` over all regions, the top one included.
With the grid's root allowance (`Grid.sum_rootFee`) the proper regions cost at most
`2·chargeTotal(roots)` (`clearedTotal_le_roots`).
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

/-- On the cut edges the mass is the LP value. -/
theorem sum_cut_mass (U : Finset (Fin n)) :
    ∑ e : Label n, (if e ∈ cutEdges U then Grid.mass x e else 0) = cutSum x U := by
  rw [sum_ite_mem,univ_inter]
  unfold cutSum
  refine sum_congr rfl fun e he => ?_
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  have hne : u ≠ v := fun h => (mem_compl.mp hv) (h ▸ hu)
  unfold Grid.mass
  rw [ite_eq_left (by simp [edgeFinset,hne])]

/-- The weight of a child at the root: twice the region price at a remaining child containing
the root. -/
def rootWeight {hx : x ∈ subtourLP n} (L : d.Schedules hx) (root : Fin n) (R : d.Region)
    (U : Finset (Fin n)) : ℝ :=
  if root ∈ U ∧ U ∉ L.removals then 2 * R.price else 0

theorem rootWeight_nonneg {hx : x ∈ subtourLP n} (L : d.Schedules hx) (root : Fin n)
    (R : d.Region) (U : Finset (Fin n)) : 0 ≤ rootWeight L root R U := by
  unfold rootWeight
  split_ifs
  · exact mul_nonneg zero_le_two (d.positive R.level).le
  · exact le_rfl

section Clear
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The price of paid link `j` is the price of its region. -/
theorem paid_price (j : Fin (Fintype.card C.Edge)) :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) = (adjOf C j).parent.price := by
  have key : ∀ j' : Fin C.prescription.count,
      ((C.fullPrescription T).link (Fin.castAdd (zeroEdges c T).card j')).price =
        (C.prescription.link j').price := by
    intro j'
    unfold ChildTrees.fullPrescription Prescription.withFree
    dsimp only
    rw [Fin.addCases_left]
  exact key j

/-- A paid link carries common portions only when its adjacency is accepted. -/
theorem paid_accept (j : Fin (Fintype.card C.Edge)) {e : Label n}
    (h : 0 < portionAt (T := T) C L hc hK (Fin.castAdd _ j) e) : (adjOf C j).accept L := by
  have hb := ((C.fullPrescription T).links L hc hK).supported _ h
  have key : ∀ j' : Fin C.prescription.count,
      e ∈ ((C.fullPrescription T).link (Fin.castAdd (zeroEdges c T).card j')).bundle L →
        e ∈ (C.prescription.link j').bundle L := by
    intro j' he
    unfold ChildTrees.fullPrescription Prescription.withFree at he
    dsimp only at he
    rw [Fin.addCases_left] at he
    exact he
  have hb' : e ∈ (adjOf C j).bundle L := key j hb
  exact ((adjOf C j).selected L hb').1

/-- The common portions of a paid link sit on labels between its two children. -/
theorem paid_between (j : Fin (Fintype.card C.Edge)) {e : Label n}
    (h : 0 < portionAt (T := T) C L hc hK (Fin.castAdd _ j) e) :
    ∃ u ∈ (adjOf C j).U, ∃ v ∈ (adjOf C j).V, e = s(u,v) := by
  have hlab := (portionAt_low C L hc hK (Fin.castAdd _ j) e h).1
  unfold fullLabels at hlab
  rw [Fin.addCases_left] at hlab
  exact (mem_filter.mp hlab).2

/-- The common portions of paid link `j` on labels crossing `δU`. -/
def cutPor (j : Fin (Fintype.card C.Edge)) (U : Finset (Fin n)) : ℝ :=
  ∑ e : Label n, if e ∈ cutEdges U then portionAt (T := T) C L hc hK (Fin.castAdd _ j) e else 0

theorem cutPor_nonneg (j : Fin (Fintype.card C.Edge)) (U : Finset (Fin n)) :
    0 ≤ cutPor C L hc hK (T := T) j U :=
  sum_nonneg fun e _ => by
    split_ifs
    · exact ((C.fullPrescription T).links L hc hK).nn _ e
    · exact le_rfl

/-- **One cleared link**: its cleared amount is at most the weight of the root child of its
region times its portions crossing the cut of that child. -/
theorem cleared_link_le (root : Fin n) (j : Fin (Fintype.card C.Edge)) :
    (if Cleared C root j then 2 * (((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j)) else 0) ≤
    ∑ U ∈ (adjOf C j).parent.children,
      rootWeight L root (adjOf C j).parent U * cutPor C L hc hK (T := T) j U := by
  have hnn : 0 ≤ ∑ U ∈ (adjOf C j).parent.children,
      rootWeight L root (adjOf C j).parent U * cutPor C L hc hK (T := T) j U :=
    sum_nonneg fun U _ => mul_nonneg (rootWeight_nonneg L root _ U) (cutPor_nonneg C L hc hK j U)
  split_ifs with hcl
  · obtain ⟨U0,hU0,hrU0,hside⟩ : ∃ U0 ∈ (adjOf C j).parent.children, root ∈ U0 ∧
        (U0 = (adjOf C j).U ∨ U0 = (adjOf C j).V) := by
      rcases hcl with h | h
      · exact ⟨_,(adjOf C j).left,h,.inl rfl⟩
      · exact ⟨_,(adjOf C j).right,h,.inr rfl⟩
    have hm : ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) =
        ∑ e, portionAt (T := T) C L hc hK (Fin.castAdd _ j) e := rfl
    have hs := paid_price C L hc hK (T := T) j
    by_cases hrem : U0 ∈ L.removals
    · have hzero : ∀ e, portionAt (T := T) C L hc hK (Fin.castAdd _ j) e = 0 := by
        intro e
        by_contra hne
        have hpos := lt_of_le_of_ne (((C.fullPrescription T).links L hc hK).nn _ e) (Ne.symm hne)
        have hacc := paid_accept C L hc hK j hpos
        have hU0e : U0 ∈ (adjOf C j).endpoints := by
          unfold Adjacency.endpoints
          rcases hside with h | h
          · rw [h]
            exact mem_insert_self _ _
          · rw [h]
            exact mem_insert_of_mem (mem_singleton_self _)
        exact disjoint_left.mp hacc hU0e hrem
      rw [hm,sum_congr rfl fun e _ => hzero e,sum_const_zero,mul_zero,mul_zero]
      exact hnn
    · have hw : rootWeight L root (adjOf C j).parent U0 = 2 * (adjOf C j).parent.price := by
        unfold rootWeight
        rw [ite_eq_left ⟨hrU0,hrem⟩]
      have hsupp : ∑ e, portionAt (T := T) C L hc hK (Fin.castAdd _ j) e ≤
          cutPor C L hc hK (T := T) j U0 := by
        unfold cutPor
        refine sum_le_sum fun e _ => ?_
        have hnn' := ((C.fullPrescription T).links L hc hK).nn (Fin.castAdd _ j) e
        rcases hnn'.lt_or_eq with hpos | h0
        · obtain ⟨u,hu,v,hv,he⟩ := paid_between C L hc hK j hpos
          have hsep := (adjOf C j).sep
          have hcut : e ∈ cutEdges U0 := by
            rcases hside with h | h
            · rw [h]
              exact mem_filter.mpr ⟨mem_univ _,u,hu,v,
                mem_compl.mpr fun hvU => disjoint_left.mp hsep hvU hv,he⟩
            · rw [h]
              exact mem_filter.mpr ⟨mem_univ _,v,hv,u,
                mem_compl.mpr fun huV => disjoint_left.mp hsep hu huV,he.trans Sym2.eq_swap⟩
          rw [ite_eq_left hcut]
        · have h0' : portionAt (T := T) C L hc hK (Fin.castAdd _ j) e = 0 := h0.symm
          rw [h0']
          split_ifs
          · exact le_rfl
          · exact le_rfl
      calc 2 * (((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
            ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j))
          = rootWeight L root (adjOf C j).parent U0 *
              ∑ e, portionAt (T := T) C L hc hK (Fin.castAdd _ j) e := by
            rw [hw,hs,hm]
            ring
        _ ≤ rootWeight L root (adjOf C j).parent U0 * cutPor C L hc hK (T := T) j U0 :=
            mul_le_mul_of_nonneg_left hsupp (rootWeight_nonneg L root _ U0)
        _ ≤ _ := single_le_sum (f := fun U => rootWeight L root (adjOf C j).parent U *
              cutPor C L hc hK (T := T) j U)
            (fun U _ => mul_nonneg (rootWeight_nonneg L root _ U) (cutPor_nonneg C L hc hK j U)) hU0
  · exact hnn

/-- The links of one region carry at most the cut mass of any set. -/
theorem sum_cutPor_le (R : d.Region) (U : Finset (Fin n)) :
    ∑ j : Fin (Fintype.card C.Edge),
      (if (adjOf C j).parent = R then cutPor C L hc hK (T := T) j U else 0) ≤ cutSum x U := by
  calc _ ≤ ∑ j : Fin (Fintype.card C.Edge), cutPor C L hc hK (T := T) j U :=
        sum_le_sum fun j _ => by
          split_ifs
          · exact le_rfl
          · exact cutPor_nonneg C L hc hK j U
    _ = ∑ e : Label n, (if e ∈ cutEdges U then
          ∑ j : Fin (Fintype.card C.Edge), portionAt (T := T) C L hc hK (Fin.castAdd _ j) e
          else 0) := by
        unfold cutPor
        rw [Finset.sum_comm]
        refine sum_congr rfl fun e _ => ?_
        by_cases h : e ∈ cutEdges U
        · simp only [h,↓reduceIte]
        · simp only [h,↓reduceIte,sum_const_zero]
    _ ≤ ∑ e : Label n, (if e ∈ cutEdges U then Grid.mass x e else 0) :=
        sum_le_sum fun e _ => by
          split_ifs
          · exact paid_portion_le C L hc hK e
          · exact le_rfl
    _ = cutSum x U := sum_cut_mass U

/-- **The clearing bound by regions**: `C_r ≤ ∑_R ∑_{U ∈ R.children} w(R,U)·x(δU)` with
`w(R,U) = 2·s_R` at a remaining child containing the root and `0` otherwise. -/
theorem clearedTotal_le_regions (root : Fin n) :
    clearedTotal C L hc hK (T := T) root ≤
      ∑ R : d.Region, ∑ U ∈ R.children, rootWeight L root R U * cutSum x U := by
  unfold clearedTotal
  calc _ ≤ ∑ j : Fin (Fintype.card C.Edge), ∑ U ∈ (adjOf C j).parent.children,
          rootWeight L root (adjOf C j).parent U * cutPor C L hc hK (T := T) j U :=
        sum_le_sum fun j _ => cleared_link_le C L hc hK root j
    _ = ∑ j : Fin (Fintype.card C.Edge), ∑ R : d.Region, (if (adjOf C j).parent = R then
          ∑ U ∈ R.children, rootWeight L root R U * cutPor C L hc hK (T := T) j U else 0) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_ite_eq,ite_eq_left (mem_univ _)]
    _ = ∑ R : d.Region, ∑ j : Fin (Fintype.card C.Edge), (if (adjOf C j).parent = R then
          ∑ U ∈ R.children, rootWeight L root R U * cutPor C L hc hK (T := T) j U else 0) :=
        Finset.sum_comm
    _ = ∑ R : d.Region, ∑ U ∈ R.children, rootWeight L root R U *
          ∑ j : Fin (Fintype.card C.Edge),
            (if (adjOf C j).parent = R then cutPor C L hc hK (T := T) j U else 0) := by
        refine sum_congr rfl fun R _ => ?_
        have hj : ∀ j : Fin (Fintype.card C.Edge), (if (adjOf C j).parent = R then
            ∑ U ∈ R.children, rootWeight L root R U * cutPor C L hc hK (T := T) j U else 0) =
            ∑ U ∈ R.children, rootWeight L root R U *
              (if (adjOf C j).parent = R then cutPor C L hc hK (T := T) j U else 0) := by
          intro j
          by_cases h : (adjOf C j).parent = R <;> simp [h]
        rw [sum_congr rfl fun j _ => hj j,Finset.sum_comm]
        refine sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum]
    _ ≤ _ := sum_le_sum fun R _ => sum_le_sum fun U _ =>
        mul_le_mul_of_nonneg_left (sum_cutPor_le C L hc hK R U) (rootWeight_nonneg L root R U)

/-- **head:clear**: `C_r ≤ 4·∑_{R ∋ root} s_R + 2·∑_R ∑_{U ∈ R.children remaining, root ∈ U} s_R·e(U)`,
with `e(U) = x(δU) − 2`, over all regions including the top one. -/
theorem clearedTotal_le_headClear (root : Fin n) :
    clearedTotal C L hc hK (T := T) root ≤
      4 * ∑ R : d.Region, (if root ∈ R.P then R.price else 0) +
        2 * ∑ R : d.Region, ∑ U ∈ R.children,
          (if root ∈ U ∧ U ∉ L.removals then R.price * (cutSum x U - 2) else 0) := by
  refine (clearedTotal_le_regions C L hc hK root).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have hsplit : ∑ U ∈ R.children, rootWeight L root R U * cutSum x U =
      ∑ U ∈ R.children, (if root ∈ U ∧ U ∉ L.removals then 4 * R.price else 0) +
      2 * ∑ U ∈ R.children,
        (if root ∈ U ∧ U ∉ L.removals then R.price * (cutSum x U - 2) else 0) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    unfold rootWeight
    split_ifs <;> ring
  rw [hsplit]
  refine add_le_add ?_ le_rfl
  by_cases hex : ∃ U0 ∈ R.children, root ∈ U0 ∧ U0 ∉ L.removals
  · obtain ⟨U0,hU0,hr0,hn0⟩ := hex
    have hrR : root ∈ R.P := (R.mem_children.mp hU0).2 hr0
    rw [sum_eq_single_of_mem U0 hU0,ite_eq_left ⟨hr0,hn0⟩,ite_eq_left hrR]
    intro U hU hne
    refine ite_eq_right fun h => ?_
    exact disjoint_left.mp (R.children_disjoint hU hU0 hne) h.1 hr0
  · push Not at hex
    rw [sum_eq_zero fun U hU => ite_eq_right fun h => h.2 (hex U hU h.1)]
    have : 0 ≤ (if root ∈ R.P then R.price else 0) := by
      split_ifs
      · exact (d.positive R.level).le
      · exact le_rfl
    linarith

/-- **head:clear with the grid's root allowance**: the proper regions containing the root cost at
most `2·chargeTotal(roots)`; the top region is separate. -/
theorem clearedTotal_le_roots (root : Fin n) :
    clearedTotal C L hc hK (T := T) root ≤
      2 * chargeTotal hc d.u (roots c root) +
        4 * ∑ R : d.Region, (if R.P = univ then R.price else 0) +
        2 * ∑ R : d.Region, ∑ U ∈ R.children,
          (if root ∈ U ∧ U ∉ L.removals then R.price * (cutSum x U - 2) else 0) := by
  refine (clearedTotal_le_headClear C L hc hK root).trans ?_
  have h1 := Grid.sum_rootFee hc root d
  have h2 : ∑ R : d.Region, (if root ∈ R.P then R.price else 0) ≤
      (1/2) * ∑ P : d.Region, P.price * rootFee root P.P +
        ∑ R : d.Region, (if R.P = univ then R.price else 0) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun R _ => ?_
    have hp := (d.positive R.level).le
    have hpr : R.price = d.s R.level := rfl
    unfold rootFee
    by_cases hr : root ∈ R.P
    · by_cases hu : R.P = univ
      · rw [ite_eq_left hr,ite_eq_right (fun h => h.2 hu),ite_eq_left hu]
        linarith
      · rw [ite_eq_left hr,ite_eq_left ⟨hr,hu⟩,ite_eq_right hu]
        linarith
    · have hu : ¬ R.P = univ := fun h => hr (h ▸ mem_univ root)
      rw [ite_eq_right hr,ite_eq_right (fun h => hr h.1),ite_eq_right hu]
      linarith
  linarith

end Clear

end Reservations.Laminar
