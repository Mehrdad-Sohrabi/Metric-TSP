import JoinRepairProgram

/-! # Representation of the odd multiset, simultaneous tests and modified prices -/

namespace Reservations.Price
open MetricTSP Finset
open RecursiveTSP.Pricing hiding Edges

variable {n m : ℕ} {c : Fin n → Fin n → ℕ} {r : Rules n m}

lemma oddList_spec {es : Edges} {F : Multiset (Sym2 (Fin n))} (hr : Represents es F) :
    Join.terminals n (oddList n es) = oddSet F := by
  ext v
  have ht : touches v.val = fun e => decide (v.val ∈ Join.label e) := by
    funext e
    rw [Bool.eq_iff_iff]
    simp only [touches,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
      Join.label,Sym2.mem_iff]
    exact or_congr eq_comm eq_comm
  have hh := congrArg (Multiset.filter (fun e => v.val ∈ e)) hr
  change Multiset.filter _ ((es : Multiset Prim.Pair).map Join.label) =
    Multiset.filter _ (F.map (Sym2.map Fin.val)) at hh
  have hv (e : Sym2 (Fin n)) : v.val ∈ Sym2.map Fin.val e ↔ v ∈ e := by
    rw [Sym2.mem_map]
    exact ⟨fun ⟨i,hi,hi'⟩ => Fin.ext hi' ▸ hi,fun h => ⟨v,h,rfl⟩⟩
  rw [Multiset.filter_map,Multiset.filter_map, Multiset.filter_congr
    (p := (fun e => v.val ∈ e) ∘ Sym2.map Fin.val) (q := fun e => v ∈ e)
    (fun e _ => hv e)] at hh
  have hd := congrArg Multiset.card hh
  rw [Multiset.card_map,Multiset.card_map,Multiset.filter_coe,Multiset.coe_card] at hd
  have hdeg : (es.filter (touches v.val)).length = TSPGap.mdeg F v := by
    rw [ht]
    exact hd
  simp only [Join.terminals,oddList,oddSet,mem_filter,mem_univ,true_and,List.mem_filter,
    List.mem_range,v.isLt,oddAt,beq_iff_eq,hdeg,Nat.odd_iff]

lemma uses_iff (bad : Edges) (e : Prim.Pair) :
    uses bad e = true ↔ Join.label e ∈ bad.map Join.label := by
  simp only [uses,Bool.or_eq_true,List.contains_iff_mem,List.mem_map,Join.label,Sym2.eq_iff]
  constructor
  · rintro (h|h)
    · exact ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,h,Or.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨⟨a,b⟩,h,(⟨ha,hb⟩|⟨ha,hb⟩)⟩
    · left
      exact (show (a,b) = e from Prod.ext ha hb) ▸ h
    · right
      exact (show (a,b) = (e.2,e.1) from Prod.ext ha hb) ▸ h

lemma hit_iff {js : Edges} {J : Prim.Links n} (hj : Represents js J.val)
    (r : Rules n m) (i : Fin m) :
    hit js (r.item i) = true ↔ (J ∩ r.B i).Nonempty := by
  have hm (q : Sym2 ℕ) : q ∈ js.map Join.label ↔ ∃ e ∈ J, Sym2.map Fin.val e = q := by
    change q ∈ js.map (fun p => s(p.1,p.2)) ↔ _
    rw [← Multiset.mem_coe,hj,Multiset.mem_map]
    simp only [Finset.mem_val]
  have he : hit js (r.item i) = true ↔ ∃ p ∈ js, uses (r.bad i) p = true := by
    change (! (js.filter (uses (r.bad i))).isEmpty) = true ↔ _
    have iffne (l : Edges) : (!l.isEmpty) = true ↔ ∃ p, p ∈ l := by
      cases l with
      | nil => simp
      | cons a l => exact iff_of_true rfl ⟨a,List.mem_cons_self ..⟩
    rw [iffne]
    simp only [List.mem_filter]
  rw [he]
  constructor
  · rintro ⟨p,hp,hb⟩
    obtain ⟨e,hj',he⟩ := (hm _).mp (List.mem_map.mpr ⟨p,hp,rfl⟩)
    exact ⟨e,mem_inter.mpr ⟨hj',mem_filter.mpr ⟨mem_univ _,he.symm ▸ (uses_iff _ _).mp hb⟩⟩⟩
  · rintro ⟨e,he⟩
    obtain ⟨hj',hb⟩ := mem_inter.mp he
    obtain ⟨p,hp,hp'⟩ := List.mem_map.mp ((hm _).mpr ⟨e,hj',rfl⟩)
    exact ⟨p,hp,(uses_iff _ _).mpr (hp'.symm ▸ (mem_filter.mp hb).2)⟩

lemma restore_repr {js : Edges} {J : Prim.Links n} (hj : Represents js J.val)
    (r : Rules n m) :
    Represents (restore js r.raw) (copies (triggered univ r.B J) r.label) := by
  let f := fun i => decide ((J ∩ r.B i).Nonempty)
  have h : (hit js) ∘ r.item = f := by
    funext i
    rw [Function.comp_apply,Bool.eq_iff_iff,hit_iff hj]
    simp only [f,decide_eq_true_eq]
  have hu : (univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := by
    rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  unfold Represents
  rw [restore,Rules.raw,List.ofFn_eq_map,List.filter_map,h,copies,triggered,Finset.filter_val,
    hu,Multiset.filter_coe,Multiset.map_coe,Multiset.map_coe]
  simp only [List.map_map]
  rfl

lemma changed_correct (c : Fin n → Fin n → ℕ) (r : Rules n m) (a b : Fin n) :
    changed (instanceList c) r.raw (a.val,b.val) = alter c r a b := by
  rw [changed,Prim.lookup_valid,Rules.raw,List.map_ofFn,Fin.sum_ofFn,alter]
  congr 1
  apply sum_congr rfl
  intro i _
  have he : uses (r.bad i) (a.val,b.val) = true ↔ s(a,b) ∈ r.B i := by
    rw [uses_iff,Rules.B,mem_filter]
    exact (and_iff_right (mem_univ _)).symm
  simp only [Function.comp_apply,charge,Rules.item,Rules.pair,Prim.lookup_valid,he]

lemma priced_correct (c : Fin n → Fin n → ℕ) (r : Rules n m) :
    priced (instanceList c) r.raw = instanceList (alter c r) := by
  unfold priced
  rw [Prim.cities_correct]
  simp only [Prim.pairs,instanceList,List.map_flatMap,List.map_map,
    ← List.map_coe_finRange_eq_range,List.flatMap_map,Function.comp_def]
  congr 2
  funext i
  exact List.map_congr_left (fun j _ => changed_correct c r i j)

lemma alter_symm (hc : IsMetric c) (r : Rules n m) (a b : Fin n) :
    alter c r a b = alter c r b a := by
  unfold alter
  rw [hc.1,Sym2.eq_swap]

lemma symCost_alter (hc : IsMetric c) (hrep : ∀ i, ¬ (r.label i).IsDiag)
    (hb : ∀ i, r.B i ⊆ completeEdges (Fin n)) :
    symCost (alter c r) = RecursiveTSP.Pricing.price (symCost c) univ r.label r.B := by
  funext e
  induction e using Sym2.ind with
  | _ a b =>
    by_cases he : a = b
    · subst b
      have h (i) : s(a,a) ∉ r.B i := fun hm => mem_completeEdges_mk.mp (hb i hm) rfl
      simp [RecursiveTSP.Pricing.price,h]
    rw [symCost_mk (alter_symm hc r) he,alter,RecursiveTSP.Pricing.price,symCost_mk hc.1 he,
      Nat.cast_add,Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    have hi : r.left i ≠ r.right i := Sym2.mk_isDiag_iff.not.mp (hrep i)
    rw [Rules.label,symCost_mk hc.1 hi]
    split <;> simp

end Reservations.Price
