import Parity

/-!
# From a join to a matching of the same cost

Each vertex has a set of copies. Give a terminal an odd number of
copies and every other vertex an even number. An edge of the join
uses one copy of each endpoint. Unused copies can be paired at zero
cost, because their number at each vertex is even.
-/

namespace Reservations.Join
open MetricTSP Finset

variable {n N : ℕ} {π : Fin N → Fin n} {d : Prim.Cost n}

def copies (π : Fin N → Fin n) (A : Prim.Vertices N) (v : Fin n) : ℕ :=
  (A.filter (fun i => π i = v)).card

def Enough (π : Fin N → Fin n) (A : Prim.Vertices N) (J : Prim.Links n) : Prop :=
  ∀ v, degreeIn J v ≤ copies π A v ∧ copies π A v % 2 = degreeIn J v % 2

noncomputable def lifted (π : Fin N → Fin n) (d : Prim.Cost n) : Prim.Cost N :=
  fun e => d (Sym2.map π e)

lemma copies_insert {a : Fin N} {A : Prim.Vertices N} (ha : a ∉ A) (v : Fin n) :
    copies π (insert a A) v = (if π a = v then 1 else 0) + copies π A v := by
  unfold copies
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
    omega
  · omega

lemma degree_insert {e : Sym2 (Fin n)} {J : Prim.Links n} (he : e ∉ J) (v : Fin n) :
    degreeIn (insert e J) v = (if v ∈ e then 1 else 0) + degreeIn J v := by
  unfold degreeIn
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => he (mem_filter.mp h).1)]
    omega
  · omega

lemma two_remove {A : Prim.Vertices N} {a b : Fin N}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ∃ B : Prim.Vertices N, B ⊂ A ∧ a ∉ B ∧ b ∉ B ∧ A = insert a (insert b B) := by
  have hb' := mem_erase.mpr ⟨hab.symm,hb⟩
  exact ⟨(A.erase a).erase b, (erase_subset _ _).trans_ssubset (erase_ssubset ha),
    fun h => notMem_erase a A (mem_of_mem_erase h), notMem_erase _ _,
    by rw [insert_erase hb', insert_erase ha]⟩

lemma filler (π : Fin N → Fin n) (hd : ∀ v, d s(v,v) = 0)
    (A : Prim.Vertices N) (h : ∀ v, copies π A v % 2 = 0) :
    ∃ M : Prim.Links N, IsPerfectMatchingOn A M ∧ ∑ e ∈ M, lifted π d e = 0 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hA | ⟨a,ha⟩
    · subst A
      exact ⟨∅,by simp [IsPerfectMatchingOn],sum_empty⟩
    have hpos : 0 < copies π A (π a) := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    have htwo : 1 < copies π A (π a) := by have := h (π a); omega
    obtain ⟨b,hb,hba⟩ := exists_mem_ne htwo a
    obtain ⟨hb,hpi⟩ := mem_filter.mp hb
    obtain ⟨B,hlt,hna,hnb,heq⟩ := two_remove ha hb hba.symm
    have hna' : a ∉ insert b B := by simp [hba.symm,hna]
    have hB : ∀ v, copies π B v % 2 = 0 := by
      intro v
      have hmod := h v
      rw [heq, copies_insert hna', copies_insert hnb, hpi] at hmod
      split at hmod <;> omega
    obtain ⟨M,hM,hcost⟩ := ih B hlt hB
    obtain ⟨hm,hnew⟩ := IsPerfectMatchingOn.insert_pair hba.symm hna hnb hM
    refine ⟨insert s(a,b) M, heq.symm ▸ hm, ?_⟩
    rw [sum_insert hnew,hcost,lifted,Sym2.map_mk,hpi,hd,add_zero]

lemma lift_edge {A : Prim.Vertices N} {J : Prim.Links n} {u v : Fin n}
    (hne : u ≠ v) (he : s(u,v) ∉ J) (h : Enough π A (insert s(u,v) J)) :
    ∃ (a b : Fin N) (B : Prim.Vertices N), a ≠ b ∧ a ∉ B ∧ b ∉ B ∧
      A = insert a (insert b B) ∧ π a = u ∧ π b = v ∧ Enough π B J := by
  have hp (w : Fin n) (hw : w ∈ s(u,v)) : 0 < copies π A w := by
    have hle := (h w).1
    rw [degree_insert he, ite_eq_left hw] at hle
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (hp u (Sym2.mem_mk_left _ _))
  obtain ⟨b,hb⟩ := card_pos.mp (hp v (Sym2.mem_mk_right _ _))
  obtain ⟨ha,hua⟩ := mem_filter.mp ha
  obtain ⟨hb,hvb⟩ := mem_filter.mp hb
  have hab : a ≠ b := fun e => hne (hua.symm.trans ((congrArg π e).trans hvb))
  obtain ⟨B,_,hna,hnb,heq⟩ := two_remove ha hb hab
  refine ⟨a,b,B,hab,hna,hnb,heq,hua,hvb,fun w => ?_⟩
  have hna' : a ∉ insert b B := by simp [hab,hna]
  have hw := h w
  rw [heq,copies_insert hna',copies_insert hnb,hua,hvb,degree_insert he] at hw
  simp only [Sym2.mem_iff] at hw
  by_cases hu : u = w
  · subst w
    simp only [hne.symm,ite_false,ite_true,true_or] at hw
    omega
  by_cases hv : v = w
  · subst w
    simp [hu] at hw
    omega
  simp [hu,hv,Ne.symm hu,Ne.symm hv] at hw
  exact hw

theorem lift (π : Fin N → Fin n) (hd : ∀ v, d s(v,v) = 0)
    {J : Prim.Links n} (hJ : J ⊆ completeEdges (Fin n))
    {A : Prim.Vertices N} (h : Enough π A J) :
    ∃ M : Prim.Links N, IsPerfectMatchingOn A M ∧ ∑ e ∈ M, lifted π d e = ∑ e ∈ J, d e := by
  induction J using Finset.induction_on generalizing A with
  | empty =>
    rw [sum_empty]
    exact filler π hd A (fun v => by simpa [degreeIn] using (h v).2)
  | @insert e J he ih =>
    induction e using Sym2.ind with
    | _ u v =>
      have hne := mem_completeEdges_mk.mp (hJ (mem_insert_self _ _))
      obtain ⟨a,b,B,hab,hna,hnb,hA,ha,hb,hB⟩ := lift_edge hne he h
      obtain ⟨M,hM,hcost⟩ := ih ((subset_insert _ _).trans hJ) hB
      obtain ⟨hm,hnew⟩ := IsPerfectMatchingOn.insert_pair hab hna hnb hM
      refine ⟨insert s(a,b) M, hA.symm ▸ hm, ?_⟩
      rw [sum_insert hnew,hcost,sum_insert he,lifted,Sym2.map_mk,ha,hb]

end Reservations.Join
