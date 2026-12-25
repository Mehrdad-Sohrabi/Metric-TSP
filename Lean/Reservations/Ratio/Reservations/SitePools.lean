import Reservations.PaperHeads

/-!
# Supplementary site pools: the paper's `A + I`

A link of the full prescription with a removed member at an end has no common portion: its
bundle is empty (`Adjacency.accept`), so its common mass `m_i` is zero. This is the paper's
"on the attachments at a site take `m_i = 0`" (Draft line 3018). The paper then uses
supplementary directed portions on these attachments and saves `A + I`, the price-weighted
supplementary masses (Draft lines 3035 and 3129).

Here every paid link gets the low labels between its two children, scaled to total at most one
(`sitePortion`). On accepted links this is exactly the common portion; on attachments it is the
supplementary pool. With the paper's heads this gives a `PrimaryFlow` (`sitePool`). Its loss
against the common masses is the loss of the paper's pool minus the price-weighted
supplementary volume carried by the attachment directions (`sitePool_loss`); this `siteCredit`
is the Lean form of `A + I`, entering with a negative sign.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

section Portion

/-- The low labels between the two children of an adjacency. -/
def lowAll (A : Adjacency d) : Finset (Label n) :=
  A.labels.filter fun e => c e < (Column.mu:ℝ) * A.parent.price

/-- Their mass. -/
def lowAllMass (A : Adjacency d) : ℝ := ∑ e ∈ lowAll A, x e

/-- The factor scaling that mass to at most one. -/
def allFactor (A : Adjacency d) : ℝ := if lowAllMass A ≤ 1 then 1 else (lowAllMass A)⁻¹

/-- The low labels of an adjacency, scaled to total at most one. -/
def allPortion (A : Adjacency d) (e : Label n) : ℝ :=
  if e ∈ lowAll A then allFactor A * x e else 0

theorem allFactor_mem (A : Adjacency d) : 0 ≤ allFactor A ∧ allFactor A ≤ 1 := by
  unfold allFactor
  split
  · norm_num
  · rename_i h
    have h₁ : 1 < lowAllMass A := lt_of_not_ge h
    exact ⟨inv_nonneg.mpr (zero_le_one.trans h₁.le),inv_le_one_of_one_le₀ h₁.le⟩

theorem allPortion_nn (hx0 : ∀ e, 0 ≤ x e) (A : Adjacency d) (e : Label n) :
    0 ≤ allPortion A e := by
  unfold allPortion
  split
  · exact mul_nonneg (allFactor_mem A).1 (hx0 e)
  · exact le_rfl

theorem allPortion_le (hx0 : ∀ e, 0 ≤ x e) (A : Adjacency d) (e : Label n) :
    allPortion A e ≤ x e := by
  unfold allPortion
  split
  · exact mul_le_of_le_one_left (hx0 e) (allFactor_mem A).2
  · exact hx0 e

theorem allPortion_total (A : Adjacency d) :
    ∑ e, allPortion A e ≤ 1 := by
  have h : ∑ e, allPortion A e = allFactor A * lowAllMass A := by
    unfold allPortion lowAllMass
    rw [mul_sum,← sum_filter]
    congr 1
    ext e
    simp
  rw [h]
  unfold allFactor
  split
  · rename_i hle
    rw [one_mul]
    exact hle
  · rename_i hgt
    have hpos : 0 < lowAllMass A := zero_lt_one.trans (lt_of_not_ge hgt)
    rw [inv_mul_cancel₀ hpos.ne']

theorem allPortion_pos {A : Adjacency d} {e : Label n} (h : 0 < allPortion A e) :
    e ∈ A.labels ∧ c e < (Column.mu:ℝ) * A.parent.price := by
  unfold allPortion at h
  split at h
  · rename_i hm
    exact mem_filter.mp hm
  · exact absurd h (lt_irrefl 0)

variable (C : ChildTrees d)

/-- Every paid link gets the low labels between its two children, scaled to total at most one;
free links get nothing. On accepted links this is the common portion, on site attachments the
supplementary pool. -/
def sitePortion (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (e : Label n) : ℝ :=
  Fin.addCases (motive := fun _ => ℝ)
    (fun j => allPortion (C.adj ((Fintype.equivFin C.Edge).symm j).1
      ((Fintype.equivFin C.Edge).symm j).2) e)
    (fun _ => 0) i

theorem sitePortion_paid (j : Fin (Fintype.card C.Edge)) (e : Label n) :
    sitePortion (T := T) C (Fin.castAdd _ j) e =
      allPortion (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2) e := by
  unfold sitePortion
  rw [Fin.addCases_left]

theorem sitePortion_free (k : Fin (zeroEdges c T).card) (e : Label n) :
    sitePortion (T := T) C (Fin.natAdd _ k) e = 0 := by
  unfold sitePortion
  rw [Fin.addCases_right]

theorem sitePortion_nn (hx0 : ∀ e, 0 ≤ x e) (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card))
    (e : Label n) : 0 ≤ sitePortion (T := T) C i e := by
  induction i using Fin.addCases with
  | left j =>
    rw [sitePortion_paid]
    exact allPortion_nn hx0 _ e
  | right k =>
    rw [sitePortion_free]

theorem sitePortion_total (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) :
    ∑ e, sitePortion (T := T) C i e ≤ 1 := by
  induction i using Fin.addCases with
  | left j =>
    simp only [sitePortion_paid]
    exact allPortion_total _
  | right k =>
    simp only [sitePortion_free,sum_const_zero]
    norm_num

/-- Labels of two distinct paid links are distinct. -/
theorem paid_labels_unique (hc : IsMetric c) {j j' : Fin (Fintype.card C.Edge)} {e : Label n}
    (h : e ∈ (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).labels)
    (h' : e ∈ (C.adj ((Fintype.equivFin C.Edge).symm j').1
      ((Fintype.equivFin C.Edge).symm j').2).labels) : j = j' := by
  have hend := Adjacency.same _ hc h h'
  have := C.adj_inj hend
  exact (Fintype.equivFin C.Edge).symm.injective this

theorem sitePortion_used (hx0 : ∀ e, 0 ≤ x e) (hc : IsMetric c) (e : Label n) :
    ∑ i, sitePortion (T := T) C i e ≤ x e := by
  rw [Fin.sum_univ_add]
  simp only [sitePortion_paid,sitePortion_free,sum_const_zero,add_zero]
  by_cases hex : ∃ j₀, e ∈ lowAll (C.adj ((Fintype.equivFin C.Edge).symm j₀).1
      ((Fintype.equivFin C.Edge).symm j₀).2)
  · obtain ⟨j₀,hj₀⟩ := hex
    rw [sum_eq_single j₀]
    · exact allPortion_le hx0 _ e
    · intro j _ hne
      unfold allPortion
      split
      · rename_i hm
        exact absurd (paid_labels_unique C hc (mem_filter.mp hm).1 (mem_filter.mp hj₀).1) hne
      · rfl
    · intro h
      exact absurd (mem_univ j₀) h
  · push Not at hex
    have hz : ∀ j, allPortion (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2) e = 0 := fun j => by
      unfold allPortion
      rw [ite_eq_right (hex j)]
    simp only [hz,sum_const_zero]
    exact hx0 e

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- Positive site portions sit on allowed low labels. -/
theorem sitePortion_low (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (e : Label n)
    (h : 0 < sitePortion (T := T) C i e) :
    e ∈ fullLabels d C (T := T) i ∧
      c e < (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s i := by
  induction i using Fin.addCases with
  | left j =>
    rw [sitePortion_paid] at h
    have hs := full_s_paid C L hc hK (T := T) j
    have eqL : fullLabels d C (T := T) (Fin.castAdd _ j) = (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2).labels := by
      unfold fullLabels
      rw [Fin.addCases_left]
    rw [eqL]
    exact ⟨(allPortion_pos h).1,
      (allPortion_pos h).2.trans_eq (congrArg (fun t => (Column.mu:ℝ) * t) hs.symm)⟩
  | right k =>
    rw [sitePortion_free] at h
    exact absurd h (lt_irrefl 0)

/-- The bundle of a paid link of the full prescription is the bundle of its adjacency. -/
theorem bundle_paid (j : Fin (Fintype.card C.Edge)) :
    ((C.fullPrescription T).links L hc hK).bundle (Fin.castAdd (zeroEdges c T).card j) =
      (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).bundle L := by
  have h : ∀ j' : Fin C.prescription.count,
      ((C.fullPrescription T).links L hc hK).bundle (Fin.castAdd (zeroEdges c T).card j') =
        (C.prescription.link j').bundle L := by
    intro j'
    change ((C.fullPrescription T).link (Fin.castAdd (zeroEdges c T).card j')).bundle L = _
    unfold ChildTrees.fullPrescription Prescription.withFree
    dsimp only
    rw [Fin.addCases_left]
  exact h j

/-- A free link of the full prescription has an empty bundle. -/
theorem bundle_free (k : Fin (zeroEdges c T).card) :
    ((C.fullPrescription T).links L hc hK).bundle (Fin.natAdd (Fintype.card C.Edge) k) = ∅ := by
  have h : ∀ k' : Fin (zeroEdges c T).card,
      ((C.fullPrescription T).links L hc hK).bundle (Fin.natAdd C.prescription.count k') = ∅ := by
    intro k'
    change ((C.fullPrescription T).link (Fin.natAdd C.prescription.count k')).bundle L = _
    unfold ChildTrees.fullPrescription Prescription.withFree
    dsimp only
    rw [Fin.addCases_right]
    rfl
  exact h k

/-- The common portion of a paid link: the site portion when the adjacency is accepted, zero
at a site attachment. -/
theorem portion_paid (j : Fin (Fintype.card C.Edge)) (e : Label n) :
    ((C.fullPrescription T).links L hc hK).portion (Fin.castAdd _ j) e =
      if (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).accept L
      then allPortion (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2) e
      else 0 := by
  have hb := bundle_paid C L hc hK (T := T) j
  have hs := full_s_paid C L hc hK (T := T) j
  generalize C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2 = A
    at hb hs ⊢
  by_cases ha : A.accept L
  · have hlow : ((C.fullPrescription T).links L hc hK).lowSet (Fin.castAdd _ j) = lowAll A := by
      unfold CommonLinks.lowSet lowAll
      rw [hb,hs]
      unfold Adjacency.bundle
      rw [ite_eq_left ha]
    rw [ite_eq_left ha]
    unfold CommonLinks.portion CommonLinks.factor CommonLinks.lowMass allPortion allFactor lowAllMass
    rw [hlow]
  · have hlow : ((C.fullPrescription T).links L hc hK).lowSet (Fin.castAdd _ j) = ∅ := by
      unfold CommonLinks.lowSet
      rw [hb]
      unfold Adjacency.bundle
      rw [ite_eq_right ha]
      rfl
    rw [ite_eq_right ha]
    unfold CommonLinks.portion
    rw [hlow]
    simp

theorem portion_free (k : Fin (zeroEdges c T).card) (e : Label n) :
    ((C.fullPrescription T).links L hc hK).portion (Fin.natAdd (Fintype.card C.Edge) k) e = 0 := by
  have hlow : ((C.fullPrescription T).links L hc hK).lowSet (Fin.natAdd (Fintype.card C.Edge) k) = ∅ := by
    unfold CommonLinks.lowSet
    rw [bundle_free C L hc hK (T := T) k]
    rfl
  unfold CommonLinks.portion
  rw [hlow]
  simp

theorem portionAt_eq (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (e : Label n) :
    portionAt (T := T) C L hc hK i e = ((C.fullPrescription T).links L hc hK).portion i e := rfl

/-- A site attachment: a paid link whose adjacency has a removed member at an end. -/
def Attach (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) : Prop :=
  ∃ j, i = Fin.castAdd _ j ∧
    ¬ (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).accept L

/-- Off the site attachments the site portions are the common portions. -/
theorem sitePortion_eq (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card))
    (h : ¬ Attach (T := T) C L i) : sitePortion (T := T) C i = portionAt (T := T) C L hc hK i := by
  funext e
  rw [portionAt_eq]
  induction i using Fin.addCases with
  | left j =>
    have ha : (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).accept L := by
      by_contra hn'
      exact h ⟨j,rfl,hn'⟩
    rw [sitePortion_paid]
    exact ((portion_paid C L hc hK j e).trans (ite_eq_left ha)).symm
  | right k =>
    rw [sitePortion_free,portion_free]

/-- At a site attachment the common portion vanishes. -/
theorem portion_attach (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card))
    (h : Attach (T := T) C L i) (e : Label n) : portionAt (T := T) C L hc hK i e = 0 := by
  obtain ⟨j,rfl,ha⟩ := h
  rw [portionAt_eq]
  exact (portion_paid C L hc hK j e).trans (ite_eq_right ha)

/-- At a site attachment the common mass of the ledger vanishes. -/
theorem ledger_attach (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card))
    (h : Attach (T := T) C L i) : ((C.fullPrescription T).links L hc hK).ledger.m i = 0 := by
  have h' := portion_attach C L hc hK i h
  change ∑ e, ((C.fullPrescription T).links L hc hK).portion i e = 0
  refine sum_eq_zero fun e _ => ?_
  have := h' e
  rw [portionAt_eq] at this
  exact this

end Portion

section With
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d)
variable (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)

/-- The paper's heads for any portion function. -/
def paperHeadsWith (hT : IsKruskal (-c) T) (root : Fin n) :
    Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle) :=
  Fin.addCases
    (fun j => paperPaid hn (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (por (Fin.castAdd _ j))) root)
    (fun k => freeHeads d hn hT k)

theorem paperHeadsWith_paid (hT : IsKruskal (-c) T) (root : Fin n) (j : Fin (Fintype.card C.Edge)) :
    paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root
      (Fin.castAdd _ j) =
    paperPaid hn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (por (Fin.castAdd _ j))) root := by
  unfold paperHeadsWith
  rw [Fin.addCases_left]

theorem paperHeadsWith_free (hT : IsKruskal (-c) T) (root : Fin n) (k : Fin (zeroEdges c T).card) :
    paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root
      (Fin.natAdd _ k) = freeHeads d hn hT k := by
  unfold paperHeadsWith
  rw [Fin.addCases_right]

theorem paperHeadsWith_spec (hT : IsKruskal (-c) T) (root : Fin n) :
    HeadSpec hn C (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
      root) where
  paid R e := by
    rw [paperHeadsWith_paid,Equiv.symm_apply_apply]
    have h := paperPaid_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) (C.adj R e)
      (clearAt (C.adj R e) root (por (Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩)))) root
    exact ⟨h.1,h.2.1,h.2.2.2.2⟩
  free k := by
    rw [paperHeadsWith_free]
    exact ⟨(freeHeads_spec d hn hT k).1,(freeHeads_spec d hn hT k).2,freeHeads_owner d hn hT k⟩

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- Completion labels for the paper's heads with any portion function whose positive labels are
allowed and low. -/
theorem paper_pick_with (hT : IsKruskal (-c) T) (root : Fin n)
    (hlow : ∀ i e, 0 < por i e → e ∈ fullLabels d C (T := T) i ∧
      c e < (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s i)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) :
    ∃ uv : Fin n × Fin n, s(uv.1,uv.2) ∈ fullLabels d C (T := T) dd.1 ∧
      uv.1 ∈ ((paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root
        dd.1).head dd.2).val ∧
      uv.2 ∈ (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root
        dd.1).side (!dd.2) ∧
      Cover.p * twinCost c root s(uv.1.castSucc,uv.2.castSucc) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s dd.1 := by
  obtain ⟨i,b⟩ := dd
  induction i using Fin.addCases with
  | left j =>
    have hs := full_s_paid C L hc hK (T := T) j
    have eqL : fullLabels d C (T := T) (Fin.castAdd _ j) = (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2).labels := by
      unfold fullLabels
      rw [Fin.addCases_left]
    have hlow' := hlow (Fin.castAdd _ j)
    simp only
    rw [paperHeadsWith_paid,eqL]
    rw [eqL] at hlow'
    generalize C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2 = A
      at hs hlow' ⊢
    set g := por (Fin.castAdd _ j) with hg
    rcases headCity_cases hn (keep := keep) (htop := htop) (hsingle := hsingle) A (clearAt A root g)
      root b with ⟨pos,_⟩|⟨npos,hcity⟩
    · have hbest := paperPaid_head_best hn A (clearAt A root g) root b pos
      obtain ⟨e,hpred,hpos⟩ : ∃ e, (∃ u ∈ (best hn (keep := keep) (htop := htop) (hsingle := hsingle)
          A (clearAt A root g) root b).val, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e) ∧
          0 < clearAt A root g e := by
        by_contra hcon
        push Not at hcon
        have : massIn A (clearAt A root g) root b (best hn (keep := keep) (htop := htop)
            (hsingle := hsingle) A (clearAt A root g) root b).val ≤ 0 :=
          Finset.sum_nonpos fun e _ => by
            split_ifs with h
            · exact hcon e h
            · exact le_rfl
        linarith
      obtain ⟨u,hu,v,hv,_,_,rfl⟩ := hpred
      have hgp : 0 < g s(u,v) := by
        unfold clearAt at hpos
        split at hpos
        · exact absurd hpos (lt_irrefl 0)
        · exact hpos
      have hus : u ∈ sideOf A b := (mem_filter.mp (best_spec hn (keep := keep) (htop := htop)
        (hsingle := hsingle) A (clearAt A root g) root b).1).2 hu
      have hne : u ≠ v := by
        intro h
        subst h
        cases b
        · exact disjoint_left.mp A.sep hus hv
        · exact disjoint_left.mp A.sep hv hus
      refine ⟨(u,v),(hlow' _ hgp).1,?_,?_,?_⟩
      · rw [hbest]
        exact hu
      · rw [paperPaid_side]
        exact hv
      · change Cover.p * twinCost c root s(u.castSucc,v.castSucc) ≤ _
        rw [twinCost_castSucc c root hne,J_eq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlow' _ hgp).2.le (by norm_num [Cover.p])
    · have hne : (least_ends d A).choose.1 ≠ (least_ends d A).choose.2 := fun e =>
        disjoint_left.mp A.sep (least_ends d A).choose_spec.1 (e ▸ (least_ends d A).choose_spec.2.1)
      have cost : Cover.p * c A.least ≤ (Column.J:ℝ) * A.parent.price := by
        rw [J_eq,mul_assoc]
        exact mul_le_mul_of_nonneg_left A.range.2.le (by norm_num [Cover.p])
      have cost' := cost.trans (le_of_eq (congrArg (fun t => (Column.J:ℝ) * t) hs.symm))
      have city := paperPaid_city hn (keep := keep) (htop := htop) (hsingle := hsingle) A
        (clearAt A root g) root b
      rw [hcity] at city
      cases b
      · refine ⟨((least_ends d A).choose.1,(least_ends d A).choose.2),?_,city,?_,?_⟩
        · rw [← (least_ends d A).choose_spec.2.2]
          exact A.cheapest.1
        · rw [paperPaid_side]
          exact (least_ends d A).choose_spec.2.1
        · change Cover.p * twinCost c root s(((least_ends d A).choose.1).castSucc,
            ((least_ends d A).choose.2).castSucc) ≤ _
          rw [twinCost_castSucc c root hne,← (least_ends d A).choose_spec.2.2]
          exact cost'
      · refine ⟨((least_ends d A).choose.2,(least_ends d A).choose.1),?_,city,?_,?_⟩
        · rw [Sym2.eq_swap,← (least_ends d A).choose_spec.2.2]
          exact A.cheapest.1
        · rw [paperPaid_side]
          exact (least_ends d A).choose_spec.1
        · change Cover.p * twinCost c root s(((least_ends d A).choose.2).castSucc,
            ((least_ends d A).choose.1).castSucc) ≤ _
          rw [twinCost_castSucc c root (Ne.symm hne),Sym2.eq_swap,← (least_ends d A).choose_spec.2.2]
          exact cost'
  | right k =>
    have hs := full_s_free C L hc hK (T := T) k
    have eqL : fullLabels d C (T := T) (Fin.natAdd _ k) =
        {((zeroEdges c T).equivFin.symm k).val} := by
      unfold fullLabels
      rw [Fin.addCases_right]
    obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
    obtain ⟨hne,hz⟩ := zero_edge hT k
    have out : s(((zeroEdges c T).equivFin.symm k).val.out.1,
        ((zeroEdges c T).equivFin.symm k).val.out.2) = ((zeroEdges c T).equivFin.symm k).val :=
      Quot.out_eq _
    have inHead : ∀ bb : Bool, ∀ w, (freeHeads d hn (keep := keep) (htop := htop)
        (hsingle := hsingle) hT k).side bb = {w} →
        w ∈ ((freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).head bb).val := by
      intro bb w hw
      obtain ⟨y,hy⟩ := (Ret d hn keep htop hsingle).ne _
        ((freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).head bb).2
      have := (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).inside bb hy
      rw [hw,mem_singleton] at this
      rw [this] at hy
      exact hy
    have cost0 : twinCost c root s((((zeroEdges c T).equivFin.symm k).val.out.1).castSucc,
        (((zeroEdges c T).equivFin.symm k).val.out.2).castSucc) = 0 := by
      rw [twinCost_castSucc c root hne]
      exact hz
    simp only
    rw [paperHeadsWith_free,eqL]
    have zero : (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s
        (Fin.natAdd (Fintype.card C.Edge) k) = 0 := by
      rw [hs,mul_zero]
    cases b
    · refine ⟨(((zeroEdges c T).equivFin.symm k).val.out.1,
        ((zeroEdges c T).equivFin.symm k).val.out.2),?_,inHead false _ s0,?_,?_⟩
      · rw [out]
        exact mem_singleton_self _
      · simp only [Bool.not_false]
        rw [s1]
        exact mem_singleton_self _
      · rw [cost0,mul_zero]
        exact zero.symm.le
    · refine ⟨(((zeroEdges c T).equivFin.symm k).val.out.2,
        ((zeroEdges c T).equivFin.symm k).val.out.1),?_,inHead true _ s1,?_,?_⟩
      · rw [Sym2.eq_swap,out]
        exact mem_singleton_self _
      · simp only [Bool.not_true]
        rw [s0]
        exact mem_singleton_self _
      · rw [Sym2.eq_swap,twinCost_castSucc c root hne,hz,mul_zero]
        exact zero.symm.le

/-- The pool of the paper's heads for any admissible portion function, with root clearing. -/
def paperPoolWith (hT : IsKruskal (-c) T) (root : Fin n) (pnn : ∀ i e, 0 ≤ por i e)
    (pone : ∀ i, ∑ e, por i e ≤ 1) (pused : ∀ e, ∑ i, por i e ≤ x e)
    (hlow : ∀ i e, 0 < por i e → e ∈ fullLabels d C (T := T) i ∧
      c e < (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s i) :
    PrimaryFlow (offer root (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      por hT root) (fullLabels d C (T := T))) x c ((C.fullPrescription T).links L hc hK).s :=
  poolOf (fullLabels d C (T := T))
    (rootFree (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
      root por)
    (rootFree_nn pnn)
    (fun i => (sum_le_sum fun e _ => rootFree_le pnn i e).trans (pone i))
    (fun e => (sum_le_sum fun i _ => rootFree_le pnn i e).trans (pused e))
    (fun i e h => (hlow i e (rootFree_pos h).1).1)
    hx.1 (paper_pick_with hn C por L hc hK hT root hlow)

theorem paperPoolWith_a (hT : IsKruskal (-c) T) (root : Fin n) (pnn pone pused hlow) :
    (paperPoolWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por L hc hK hT root
      pnn pone pused hlow).a =
    poolFlow root (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
      root) (rootFree (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
        root) root por) := rfl

theorem paperPoolWith_cheap (hT : IsKruskal (-c) T) (root : Fin n) (pnn pone pused hlow) :
    ∀ l, 0 < (paperPoolWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por L hc hK
      hT root pnn pone pused hlow).weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1 :=
  pool_cheap_of _ _ rfl fun i u v _ hpos => by
    rw [J_eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlow i _ (rootFree_pos hpos).1).2.le
      (by norm_num [Cover.p])

end With

section Pools
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The pool with the supplementary site portions: common portions on accepted links, the low
labels of the adjacency on site attachments, carried from the paper's heads with root clearing. -/
def sitePool (hT : IsKruskal (-c) T) (root : Fin n) :
    PrimaryFlow (offer root (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      (sitePortion (T := T) C) hT root) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s :=
  paperPoolWith hn C (sitePortion (T := T) C) L hc hK hT root (sitePortion_nn C hx.1)
    (sitePortion_total C) (sitePortion_used C hx.1 hc) (sitePortion_low C L hc hK)

/-- Off the site attachments the heads of the site pool are the paper's heads. -/
theorem siteHeads_eq (hT : IsKruskal (-c) T) (root : Fin n)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (h : ¬ Attach (T := T) C L i) :
    paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C (sitePortion (T := T) C)
      hT root i = paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root i := by
  have heq := sitePortion_eq C L hc hK i h
  induction i using Fin.addCases with
  | left j =>
    rw [paperHeadsWith_paid,paperHeads_paid,heq]
  | right k =>
    rw [paperHeadsWith_free,paperHeads_free]

/-- Two pools agree in a direction when their heads and portions agree on its link. -/
theorem pool_congr {L' : Family n} {count : ℕ} (root : Fin n) {heads heads' : Fin count → Heads L'}
    {por por' : Fin count → Label n → ℝ} (dd : Dir (Fin count)) (hh : heads dd.1 = heads' dd.1)
    (hp : por dd.1 = por' dd.1) : poolFlow root heads por dd = poolFlow root heads' por' dd := by
  funext h t
  unfold poolFlow PoolPair
  rw [hh,hp]

theorem rootFree_congr {L' : Family n} {count : ℕ} (root : Fin n) {heads heads' : Fin count → Heads L'}
    {por por' : Fin count → Label n → ℝ} (i : Fin count) (hh : heads i = heads' i)
    (hp : por i = por' i) : rootFree heads root por i = rootFree heads' root por' i := by
  funext e
  unfold rootFree
  rw [hh,hp]

/-- The price-weighted volume the site pool carries in the directions of the site attachments:
the Lean form of the paper's `A + I`. -/
def siteCredit (hT : IsKruskal (-c) T) (root : Fin n) : ℝ :=
  ∑ dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)),
    if Attach (T := T) C L dd.1 then ((C.fullPrescription T).links L hc hK).s dd.1 *
      volume ((sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).a dd)
    else 0

theorem siteCredit_nonneg (hT : IsKruskal (-c) T) (root : Fin n) :
    0 ≤ siteCredit hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root := by
  refine sum_nonneg fun dd _ => ?_
  split
  · refine mul_nonneg (((C.fullPrescription T).links L hc hK).pos _) ?_
    unfold volume
    exact sum_nonneg fun h _ => sum_nonneg fun t _ =>
      (sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).nn dd h t
  · exact le_rfl

/-- **The supplementary credit.** Against the common masses, the site pool loses exactly what
the paper's pool loses, minus the price-weighted supplementary volume `siteCredit`. -/
theorem sitePool_loss (hT : IsKruskal (-c) T) (root : Fin n) :
    (sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m =
      (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m -
      siteCredit hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root := by
  unfold PrimaryFlow.loss siteCredit
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun dd _ => ?_
  by_cases h : Attach (T := T) C L dd.1
  · rw [ite_eq_left h,ledger_attach C L hc hK dd.1 h]
    have hz : (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
        root).a dd = 0 := by
      change poolFlow root _ (rootFree _ root (portionAt (T := T) C L hc hK)) dd = 0
      funext hh t
      unfold poolFlow
      refine Fin.lastCases ?_ (fun u => ?_) hh
      · simp
      · refine Fin.lastCases ?_ (fun v => ?_) t
        · simp
        · simp only [Fin.lastCases_castSucc]
          split_ifs
          · unfold rootFree
            split_ifs
            · rfl
            · exact portion_attach C L hc hK dd.1 h _
          · rfl
    have hv : volume ((paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
        root).a dd) = 0 := by
      rw [hz]
      simp [volume]
    rw [hv]
    ring
  · rw [ite_eq_right h]
    have hh := siteHeads_eq hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root
      dd.1 h
    have hp : rootFree (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) root (sitePortion (T := T) C) dd.1 =
        rootFree (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
          root (portionAt (T := T) C L hc hK) dd.1 :=
      rootFree_congr root dd.1 hh (sitePortion_eq C L hc hK dd.1 h)
    have hpool : (sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
        root).a dd = (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
        root).a dd :=
      pool_congr root dd hh hp
    rw [hpool]
    ring

theorem sitePool_cheap (hT : IsKruskal (-c) T) (root : Fin n) :
    ∀ l, 0 < (sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root).weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1 :=
  paperPoolWith_cheap hn C (sitePortion (T := T) C) L hc hK hT root (sitePortion_nn C hx.1)
    (sitePortion_total C) (sitePortion_used C hx.1 hc) (sitePortion_low C L hc hK)

section Flows
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix

/-- `Diagram.OnFlows` for the threshold diagram on the initial retention with the site pool:
common portions on accepted links and the supplementary pools on site attachments, carried
from the paper's heads with root clearing. What remains is the signed input and the scalar
inequality, whose loss is `paperPool`'s loss minus `siteCredit` (`sitePool_loss`). -/
theorem siteFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (est : (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
        (sitePortion (T := T) C) hT root)
      hn2 hT hc).ProjAt c)
    (final : (Column.J:ℝ) * (sitePool hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
        root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
          (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
            (sitePortion (T := T) C) hT root)
          hn2 hT hc),
        tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
          (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
            (sitePortion (T := T) C) hT root)
          hn2 hT hc)
          (sitePool hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
            root) U *
          PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine OnFlows.of_prices hz (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn C (sitePortion (T := T) C) hT root) hn2 hT hc)
    (diagramWith_admissible hn root _ _ hn2 hT hc) (diagramWith_nested hn root _ _ hn2 hT hc)
    (C.full_count hn hc hT) (all_with hn root _ _ hn2 hT hc) (good_gen hn root L hc hK hT)
    (C.full_off L hc hT hK)
    (spanning_gen hn root _ L hc hK (paperHeadsWith_spec hn C (sitePortion (T := T) C) hT root) hT)
    (sitePool hn C L hc hK hT root) est (diagramWith_virtual hn root _ _ hn2 hT hc)
    (tailUnitPos _ _) (tailUnitPos_nonneg _ _)
    (tailUnitPos_price _ _ (sitePool_cheap hn C L hc hK hT root))
    (fun _ => 0) (fun _ => le_rfl) ?_ ?_
  · intro r one large
    exact absurd large (not_lt.mpr (initial_supply_with hn C hc hx hz root _ _ hn2 hT r one))
  · simp only [zero_mul,sum_const_zero,add_zero]
    exact final

end Flows

end Pools

section MaximalHead
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

/-- A retained member inside one child `S` of the region of an adjacency, maximal among the
retained members inside `S`, is a child of the owner. -/
theorem maximal_child_of (A : Adjacency d) {S O : Finset (Fin n)} (hS : S ∈ A.parent.children)
    (hO : O ∈ A.parent.children) (hSO : S ≠ O) (hown : S ∪ O = A.U ∪ A.V)
    (E : (Ret d hn keep htop hsingle).Node) (hE : E.val ⊆ S)
    (hmax : ∀ F : (Ret d hn keep htop hsingle).Node, E.val ⊆ F.val → F.val ⊆ S → F = E) :
    E ∈ (Ret d hn keep htop hsingle).children (ownerOf hn A) := by
  have hspec := (Ret d hn keep htop hsingle).least_spec (A.U ∪ A.V)
    ((A.parent.mem_children.mp A.left).1.nonempty.mono subset_union_left)
  have hcov : S ∪ O ⊆ (ownerOf hn (keep := keep) (htop := htop) (hsingle := hsingle) A).val := by
    rw [hown]
    exact hspec.1
  obtain ⟨o,ho⟩ := (A.parent.mem_children.mp hO).1.nonempty
  obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ E.2
  have disjSO : Disjoint S O := A.parent.children_disjoint hS hO hSO
  have hSmem : S ∈ (ofBands d hn).sets :=
    (mem_ofBands d hn).mpr (.inl ⟨_,(A.parent.mem_children.mp hS).1⟩)
  rw [(Ret d hn keep htop hsingle).mem_children]
  refine ⟨?_,?_⟩
  · rw [(Ret d hn keep htop hsingle).lt_iff]
    refine ⟨hE.trans (subset_union_left.trans hcov),fun h => ?_⟩
    exact disjoint_left.mp disjSO (hE (h (hcov (mem_union_right _ ho)))) ho
  · intro r hEr hro
    rw [(Ret d hn keep htop hsingle).lt_iff] at hEr hro
    rcases (ofBands d hn).laminar _ ((Family.mem_restrict (ofBands d hn)).mp r.2).1 _ hSmem with
      h1|h2|h3
    · have := hmax r hEr.1 h1
      subst this
      exact (lt_irrefl _) hEr
    · rcases eq_or_ssubset_of_subset h2 with heq|hlt
      · have := hmax r hEr.1 (heq ▸ subset_rfl)
        subst this
        exact (lt_irrefl _) hEr
      · have hOr := above_child_restrict d hn A.parent hS hO r hlt
        have hle := hspec.2 r (hown ▸ union_subset h2 hOr)
        exact (not_subset_of_ssubset hro) hle
    · exact disjoint_left.mp h3 (hEr.1 hw) (hE hw)

/-- **The paper's head is a candidate.** In each direction of a paid adjacency, a retained
member inside the side that is maximal among the retained members inside the side is a child of
the owner inside the side, so `paper_vol_ge` applies to it. The paper's designated head `A*` is
such a member: the cells strictly between `A*` and the side form its chain of discarded cells. -/
theorem maximal_cand (A : Adjacency d) (b : Bool) (E : (Ret d hn keep htop hsingle).Node)
    (hE : E.val ⊆ sideOf A b)
    (hmax : ∀ F : (Ret d hn keep htop hsingle).Node, E.val ⊆ F.val → F.val ⊆ sideOf A b → F = E) :
    E ∈ cands hn (keep := keep) (htop := htop) (hsingle := hsingle) A b := by
  refine mem_filter.mpr ⟨?_,hE⟩
  cases b
  · exact maximal_child_of hn A A.left A.right A.adjacent.ne rfl E hE hmax
  · exact maximal_child_of hn A A.right A.left A.adjacent.ne.symm (union_comm _ _) E hE hmax

end MaximalHead

section MaximalLoss
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- In each paid direction the paper's pool loses at most what a designated head `E` maximal
among the retained members inside the side would lose; the paper's `A*` is such a member. -/
theorem paper_loss_le_maximal (hT : IsKruskal (-c) T) (root : Fin n) (j : Fin (Fintype.card C.Edge))
    (b : Bool) (E : (Ret d hn keep htop hsingle).Node)
    (hE : E.val ⊆ sideOf (C.adj ((Fintype.equivFin C.Edge).symm j).1
      ((Fintype.equivFin C.Edge).symm j).2) b)
    (hmax : ∀ F : (Ret d hn keep htop hsingle).Node, E.val ⊆ F.val →
      F.val ⊆ sideOf (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2) b → F = E)
    (m : ℝ) :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
        (m - volume ((paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
          root).a (Fin.castAdd _ j,b))) ≤
      ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
        (m - massIn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
          (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
            root (portionAt (T := T) C L hc hK (Fin.castAdd _ j))) root b E.val) :=
  paper_loss_le hn C L hc hK hT root j b E (maximal_cand hn _ b E hE hmax) m

end MaximalLoss

end Reservations.Laminar
