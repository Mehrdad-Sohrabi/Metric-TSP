import Reservations.HeadSpec

/-!
# The paper's head choice and its pool

For each direction of a paid link, the designated head is the child of the owner inside the
side that carries the largest root-cleared portion mass into the opposite side (`best`). If
no child carries positive mass, the head is the child containing the end of the cheapest label,
which then supplies the completion label, as in the paper's rule for empty directions.

The resulting pool is the paper's pool with root clearing. Its volume in each direction is the
mass landing in the designated head, and this is at least the mass landing in any other child
of the owner inside the side (`paper_vol_ge`). In particular it is at least the mass that
survives the paper's level-by-level largest-share process, whose final head is such a child.
So the signed loss of this pool is at most the paper's cleared amount `C_r` plus its discarding
loss `L` (`paper_loss_le`).
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

/-- Side `b` of an adjacency. -/
def sideOf (A : Adjacency d) (b : Bool) : Finset (Fin n) := if b then A.V else A.U

/-- Portions cleared when a side of the adjacency contains the root. -/
def clearAt (A : Adjacency d) (root : Fin n) (f : Label n → ℝ) : Label n → ℝ :=
  fun e => if root ∈ A.U ∨ root ∈ A.V then 0 else f e

/-- The mass of direction `b` of `A` landing in `E`: portions on labels from `E` into the
opposite side, neither end the root. -/
def massIn (A : Adjacency d) (por : Label n → ℝ) (root : Fin n) (b : Bool)
    (E : Finset (Fin n)) : ℝ :=
  ∑ e, if (∃ u ∈ E, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e) then por e else 0

theorem massIn_nonneg (A : Adjacency d) {por : Label n → ℝ} (pnn : ∀ e, 0 ≤ por e) (root : Fin n)
    (b : Bool) (E : Finset (Fin n)) : 0 ≤ massIn A por root b E :=
  sum_nonneg fun e _ => by
    split_ifs
    · exact pnn e
    · exact le_rfl

/-- The owner of an adjacency in the retained family. -/
abbrev ownerOf (A : Adjacency d) : (Ret d hn keep htop hsingle).Node :=
  (Ret d hn keep htop hsingle).least (A.U ∪ A.V)
    ((A.parent.mem_children.mp A.left).1.nonempty.mono subset_union_left)

/-- The candidate heads of direction `b`: the children of the owner inside side `b`. -/
def cands (A : Adjacency d) (b : Bool) : Finset (Ret d hn keep htop hsingle).Node :=
  ((Ret d hn keep htop hsingle).children (ownerOf hn A)).filter fun E => E.val ⊆ sideOf A b

theorem cands_nonempty (A : Adjacency d) (b : Bool) :
    (cands hn (keep := keep) (htop := htop) (hsingle := hsingle) A b).Nonempty := by
  have hne : A.U ≠ A.V := A.adjacent.ne
  cases b
  · obtain ⟨u,hu⟩ := (A.parent.mem_children.mp A.left).1.nonempty
    obtain ⟨e,he,_,hsub⟩ := head_child d hn A.parent (keep := keep) (htop := htop)
      (hsingle := hsingle) A.left A.right hne hu
    exact ⟨e,mem_filter.mpr ⟨he,hsub⟩⟩
  · obtain ⟨v,hv⟩ := (A.parent.mem_children.mp A.right).1.nonempty
    obtain ⟨e,he,_,hsub⟩ := head_child d hn A.parent (keep := keep) (htop := htop)
      (hsingle := hsingle) A.right A.left (Ne.symm hne) hv
    have he' : e ∈ (Ret d hn keep htop hsingle).children (ownerOf hn A) := by
      convert he using 3
      exact least_congr hn _ _ (union_comm _ _) _ _
    exact ⟨e,mem_filter.mpr ⟨he',hsub⟩⟩

/-- The candidate head with the largest mass. -/
def best (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    (Ret d hn keep htop hsingle).Node :=
  ((cands hn A b).exists_max_image (fun E => massIn A f root b E.val) (cands_nonempty hn A b)).choose

theorem best_spec (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈ cands hn A b ∧
      ∀ E ∈ cands hn (keep := keep) (htop := htop) (hsingle := hsingle) A b,
        massIn A f root b E.val ≤ massIn A f root b
          (best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val :=
  ((cands hn A b).exists_max_image (fun E => massIn A f root b E.val)
    (cands_nonempty hn A b)).choose_spec

/-- The head city of direction `b`: a city of the best candidate if its mass is positive, the
end of the cheapest label otherwise. -/
def headCity (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) : Fin n :=
  if 0 < massIn A f root b (best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val
  then ((Ret d hn keep htop hsingle).ne _ (best hn (keep := keep) (htop := htop)
    (hsingle := hsingle) A f root b).2).choose
  else if b then (least_ends d A).choose.2 else (least_ends d A).choose.1

theorem headCity_cases (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    (0 < massIn A f root b (best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val ∧
      headCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈
        (best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val) ∨
    (¬ 0 < massIn A f root b (best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val ∧
      headCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b =
        if b then (least_ends d A).choose.2 else (least_ends d A).choose.1) := by
  by_cases h : 0 < massIn A f root b
      (best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val
  · refine .inl ⟨h,?_⟩
    unfold headCity
    rw [ite_eq_left h]
    exact ((Ret d hn keep htop hsingle).ne _ (best hn (keep := keep) (htop := htop)
      (hsingle := hsingle) A f root b).2).choose_spec
  · refine .inr ⟨h,?_⟩
    unfold headCity
    rw [ite_eq_right h]

theorem headCity_mem (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    headCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈ sideOf A b := by
  rcases headCity_cases hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b with
    ⟨_,h⟩|⟨_,h⟩
  · exact (mem_filter.mp (best_spec hn A f root b).1).2 h
  · rw [h]
    cases b
    · exact (least_ends d A).choose_spec.1
    · exact (least_ends d A).choose_spec.2.1

/-- The paper's heads of a paid adjacency, for portion function `f`. -/
def paperPaid (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) :
    Heads (Ret d hn keep htop hsingle) :=
  (exists_heads_at d hn (keep := keep) (htop := htop) (hsingle := hsingle) A
    (headCity_mem hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root false)
    (headCity_mem hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root true)).choose

theorem paperPaid_spec (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) :
    (paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).side false = A.U ∧
    (paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).side true = A.V ∧
    headCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root false ∈
      ((paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head false).val ∧
    headCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root true ∈
      ((paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head true).val ∧
    (paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).owner =
      ownerOf hn A :=
  (exists_heads_at d hn (keep := keep) (htop := htop) (hsingle := hsingle) A
    (headCity_mem hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root false)
    (headCity_mem hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root true)).choose_spec

theorem paperPaid_side (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    (paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).side b =
      sideOf A b := by
  cases b
  · exact (paperPaid_spec hn A f root).1
  · exact (paperPaid_spec hn A f root).2.1

theorem paperPaid_city (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    headCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈
      ((paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head b).val := by
  cases b
  · exact (paperPaid_spec hn A f root).2.2.1
  · exact (paperPaid_spec hn A f root).2.2.2.1

/-- When the best candidate carries positive mass, it is the designated head. -/
theorem paperPaid_head_best (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool)
    (pos : 0 < massIn A f root b
      (best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val) :
    (paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head b =
      best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b := by
  have hc := paperPaid_city hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b
  have hb : headCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈
      (best hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val := by
    rcases headCity_cases hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b with
      ⟨_,h⟩|⟨h,_⟩
    · exact h
    · exact absurd pos h
  have c1 := (paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).isChild b
  rw [(paperPaid_spec hn A f root).2.2.2.2] at c1
  have c2 := (mem_filter.mp (best_spec hn (keep := keep) (htop := htop) (hsingle := hsingle)
    A f root b).1).1
  by_contra ne
  exact disjoint_left.mp ((Ret d hn keep htop hsingle).children_disjoint c1 c2 ne) hc hb

variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The common portions of the full prescription, indexed by the links of the offer. -/
def portionAt (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (e : Label n) : ℝ :=
  ((C.fullPrescription T).links L hc hK).portion (Fin.cast rfl i) e

/-- The paper's heads for all links of the full prescription. -/
def paperHeads (hT : IsKruskal (-c) T) (root : Fin n) :
    Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle) :=
  Fin.addCases
    (fun j => paperPaid hn (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (portionAt (T := T) C L hc hK (Fin.castAdd _ j))) root)
    (fun k => freeHeads d hn hT k)

theorem paperHeads_paid (hT : IsKruskal (-c) T) (root : Fin n) (j : Fin (Fintype.card C.Edge)) :
    paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root
      (Fin.castAdd _ j) =
    paperPaid hn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (portionAt (T := T) C L hc hK (Fin.castAdd _ j))) root := by
  unfold paperHeads
  rw [Fin.addCases_left]

theorem paperHeads_free (hT : IsKruskal (-c) T) (root : Fin n) (k : Fin (zeroEdges c T).card) :
    paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root
      (Fin.natAdd _ k) = freeHeads d hn hT k := by
  unfold paperHeads
  rw [Fin.addCases_right]

theorem paperHeads_spec (hT : IsKruskal (-c) T) (root : Fin n) :
    HeadSpec hn C (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root) where
  paid R e := by
    rw [paperHeads_paid,Equiv.symm_apply_apply]
    have h := paperPaid_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) (C.adj R e)
      (clearAt (C.adj R e) root (portionAt (T := T) C L hc hK (Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩))))
      root
    exact ⟨h.1,h.2.1,h.2.2.2.2⟩
  free k := by
    rw [paperHeads_free]
    exact ⟨(freeHeads_spec d hn hT k).1,(freeHeads_spec d hn hT k).2,freeHeads_owner d hn hT k⟩

/-- Positive common portions sit on allowed low labels. -/
theorem portionAt_low (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (e : Label n)
    (h : 0 < portionAt (T := T) C L hc hK i e) :
    e ∈ fullLabels d C (T := T) i ∧ c e < (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s i := by
  refine ⟨full_bundle C L hc hK i (((C.fullPrescription T).links L hc hK).supported _ h),?_⟩
  have hp : 0 < ((C.fullPrescription T).links L hc hK).portion (Fin.cast rfl i) e := h
  unfold CommonLinks.portion at hp
  split at hp
  · rename_i hm
    exact (mem_filter.mp hm).2
  · exact absurd hp (lt_irrefl 0)

/-- Completion labels for the paper's heads: a positive label from the best head, or the cheapest
label when the direction is empty. -/
theorem paper_pick (hT : IsKruskal (-c) T) (root : Fin n)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) :
    ∃ uv : Fin n × Fin n, s(uv.1,uv.2) ∈ fullLabels d C (T := T) dd.1 ∧
      uv.1 ∈ ((paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root
        dd.1).head dd.2).val ∧
      uv.2 ∈ (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root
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
    have hlow := portionAt_low C L hc hK (T := T) (Fin.castAdd _ j)
    simp only
    rw [paperHeads_paid,eqL]
    rw [eqL] at hlow
    generalize C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2 = A
      at hs hlow ⊢
    set g := portionAt (T := T) C L hc hK (Fin.castAdd _ j) with hg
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
      refine ⟨(u,v),(hlow _ hgp).1,?_,?_,?_⟩
      · rw [hbest]
        exact hu
      · rw [paperPaid_side]
        exact hv
      · change Cover.p * twinCost c root s(u.castSucc,v.castSucc) ≤ _
        rw [twinCost_castSucc c root hne,J_eq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlow _ hgp).2.le (by norm_num [Cover.p])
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
    rw [paperHeads_free,eqL]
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

/-- The paper's pool: root-cleared common portions carried from the paper's heads. -/
def paperPool (hT : IsKruskal (-c) T) (root : Fin n) :
    PrimaryFlow (offer root (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc
      hK hT root) (fullLabels d C (T := T))) x c ((C.fullPrescription T).links L hc hK).s :=
  poolOf (fullLabels d C (T := T))
    (rootFree (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      root (portionAt (T := T) C L hc hK))
    (rootFree_nn fun _ e => ((C.fullPrescription T).links L hc hK).nn _ e)
    (fun i => (sum_le_sum fun e _ => rootFree_le
      (fun _ e => ((C.fullPrescription T).links L hc hK).nn _ e) i e).trans
        ((((C.fullPrescription T).links L hc hK).total (Fin.cast rfl i)).trans_le
          (min_le_left _ _)))
    (fun e => (sum_le_sum fun i _ => rootFree_le
      (fun _ e => ((C.fullPrescription T).links L hc hK).nn _ e) i e).trans
        ((((C.fullPrescription T).links L hc hK).used e).trans (mass_le_self hx e)))
    (fun i e h => (portionAt_low C L hc hK i e (rootFree_pos h).1).1)
    hx.1 (paper_pick hn C L hc hK hT root)

theorem paperPool_cheap (hT : IsKruskal (-c) T) (root : Fin n) :
    ∀ l, 0 < (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
      hT root).weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1 :=
  pool_cheap_of _ _ rfl fun i u v _ hpos => by
    rw [J_eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (portionAt_low C L hc hK i _ (rootFree_pos hpos).1).2.le
      (by norm_num [Cover.p])

/-- **Comparison with any other head.** In a paid direction, the paper's pool carries at least the
mass that any child of the owner inside the side would carry as designated head. -/
theorem paper_vol_ge (hT : IsKruskal (-c) T) (root : Fin n) (j : Fin (Fintype.card C.Edge))
    (b : Bool) (E : (Ret d hn keep htop hsingle).Node)
    (hE : E ∈ cands hn (keep := keep) (htop := htop) (hsingle := hsingle)
      (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2) b) :
    massIn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (portionAt (T := T) C L hc hK (Fin.castAdd _ j))) root b E.val ≤
    volume ((paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).a
      (Fin.castAdd _ j,b)) := by
  have eqH := paperHeads_paid hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
    root j
  have hv := pool_volume_eq (root := root)
    (heads := paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
    (rootFree (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      root (portionAt (T := T) C L hc hK)) (Fin.castAdd _ j,b)
  change _ ≤ volume (poolFlow root (paperHeads hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) (rootFree (paperHeads hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C L hc hK hT root) root (portionAt (T := T) C L hc hK))
    (Fin.castAdd _ j,b))
  rw [hv]
  set A := C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2 with hA
  set f := clearAt A root (portionAt (T := T) C L hc hK (Fin.castAdd _ j)) with hf
  have hrf : ∀ e, rootFree (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc
      hK hT root) root (portionAt (T := T) C L hc hK) (Fin.castAdd _ j) e = f e := by
    intro e
    unfold rootFree
    rw [eqH,(paperPaid_spec hn A f root).1,(paperPaid_spec hn A f root).2.1]
    rfl
  have hcar : ∀ e, (∃ u ∈ ((paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f
      root).head b).val, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e) →
      Carried root (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
        root) (Fin.castAdd _ j,b) e := by
    rintro e ⟨u,hu,v,hv,hur,hvr,he⟩
    refine ⟨u,v,⟨?_,?_,hur,hvr⟩,he⟩
    · change u ∈ ((paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
        root (Fin.castAdd _ j)).head b).val
      rw [eqH]
      exact hu
    · change v ∈ (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
        root (Fin.castAdd _ j)).side (!b)
      rw [eqH,paperPaid_side]
      exact hv
  have hnn : ∀ e, 0 ≤ rootFree (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      L hc hK hT root) root (portionAt (T := T) C L hc hK) (Fin.castAdd _ j) e :=
    fun e => rootFree_nn (fun i e => ((C.fullPrescription T).links L hc hK).nn _ e) _ e
  have hmono : massIn A f root b ((paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A
      f root).head b).val ≤ ∑ e, if Carried root (paperHeads hn (keep := keep) (htop := htop)
        (hsingle := hsingle) C L hc hK hT root) (Fin.castAdd _ j,b) e then
        rootFree (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
          root (portionAt (T := T) C L hc hK) (Fin.castAdd _ j) e else 0 := by
    refine sum_le_sum fun e _ => ?_
    by_cases h1 : ∃ u ∈ ((paperPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f
        root).head b).val, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e
    · rw [ite_eq_left h1,ite_eq_left (hcar e h1),hrf e]
    · rw [ite_eq_right h1]
      split_ifs
      · exact hnn e
      · exact le_rfl
  rcases headCity_cases hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b with
    ⟨pos,_⟩|⟨npos,_⟩
  · rw [paperPaid_head_best hn A f root b pos] at hmono
    exact ((best_spec hn A f root b).2 E hE).trans hmono
  · have h0 : massIn A f root b E.val ≤ 0 :=
      ((best_spec hn A f root b).2 E hE).trans (not_lt.mp npos)
    refine h0.trans (sum_nonneg fun e _ => ?_)
    split_ifs
    · exact hnn e
    · exact le_rfl

/-- **The loss comparison.** In each paid direction, the signed loss of the paper's pool is at
most the loss with any other child of the owner inside the side as designated head, for the same
common mass `m`. -/
theorem paper_loss_le (hT : IsKruskal (-c) T) (root : Fin n) (j : Fin (Fintype.card C.Edge))
    (b : Bool) (E : (Ret d hn keep htop hsingle).Node)
    (hE : E ∈ cands hn (keep := keep) (htop := htop) (hsingle := hsingle)
      (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2) b)
    (m : ℝ) :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
        (m - volume ((paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
          root).a (Fin.castAdd _ j,b))) ≤
      ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
        (m - massIn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
          (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
            root (portionAt (T := T) C L hc hK (Fin.castAdd _ j))) root b E.val) :=
  mul_le_mul_of_nonneg_left (by linarith [paper_vol_ge hn C L hc hK hT root j b E hE])
    (((C.fullPrescription T).links L hc hK).pos _)

section Flows
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix

/-- Under the initial retention no row needs a supplementary column, for any heads. -/
theorem initial_supply_with (hxs : x ∈ subtourLP n) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (root : Fin n) {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) →
      Heads (Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
        (initKeep_single x root _))}
    (labels : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Finset (Label n))
    (hs : HeadSpec hn C heads) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (r : Rows (testsWith hn root labels hs hn2 hT hc)) (one : r.snd.val.wallSize = 1) :
    cutSum (splitPoint x root)
      (outer (Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
        (initKeep_single x root _)).cells r \
       inner (Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
        (initKeep_single x root _)).cells r) ≤ 2 + Retention.eta z := by
  obtain ⟨q,X⟩ := r
  have valid := (all_with hn root labels hs hn2 hT hc q X.val).mp X.property
  obtain ⟨w,hw⟩ := wall_lift valid.1.sub one
  change cutSum (splitPoint x root)
    ((Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
      (initKeep_single x root _)).cells.expand X.val.outside \
     (Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
      (initKeep_single x root _)).cells.expand X.val.inside) ≤ _
  rw [hw]
  exact initial_child_cut hn hxs root (eta_nonneg hz) q w

/-- `Diagram.OnFlows` for the threshold diagram with the paper's heads on the initial retention,
with the paper's pool (root clearing, best heads). What remains is the signed input and the
scalar inequality. -/
theorem paperFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (est : (diagramWith hn root (fullLabels d C (T := T))
      (paperHeads_spec hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT root)
      hn2 hT hc).ProjAt c)
    (final : (Column.J:ℝ) * (paperPool hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
        root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
          (paperHeads_spec hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT root)
          hn2 hT hc),
        tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
          (paperHeads_spec hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT root)
          hn2 hT hc)
          (paperPool hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
            root) U *
          PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine OnFlows.of_prices hz (diagramWith hn root (fullLabels d C (T := T))
      (paperHeads_spec hn C L hc hK hT root) hn2 hT hc)
    (diagramWith_admissible hn root _ _ hn2 hT hc) (diagramWith_nested hn root _ _ hn2 hT hc)
    (C.full_count hn hc hT) (all_with hn root _ _ hn2 hT hc) (good_gen hn root L hc hK hT)
    (C.full_off L hc hT hK) (spanning_gen hn root _ L hc hK (paperHeads_spec hn C L hc hK hT root) hT)
    (paperPool hn C L hc hK hT root) est (diagramWith_virtual hn root _ _ hn2 hT hc)
    (tailUnitPos _ _) (tailUnitPos_nonneg _ _)
    (tailUnitPos_price _ _ (paperPool_cheap hn C L hc hK hT root))
    (fun _ => 0) (fun _ => le_rfl) ?_ ?_
  · intro r one large
    exact absurd large (not_lt.mpr (initial_supply_with hn C hc hx hz root _ _ hn2 hT r one))
  · simp only [zero_mul,sum_const_zero,add_zero]
    exact final

end Flows

end Reservations.Laminar
