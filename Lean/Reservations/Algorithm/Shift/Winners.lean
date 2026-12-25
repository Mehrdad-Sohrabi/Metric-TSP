import Shift.Trials

/-! # The stable maximum implements the paper's priority rule exactly -/

namespace Reservations.ShiftMachine
open Incidence MetricTSP Bands.Region

variable {A : Pool} {B : Finset Trial} {r : Rated} {tail : Pool}

lemma pool_test (h : RepresentsPool A B) (test : Rated → Bool) (P : Trial → Prop)
    (ht : ∀ r, test r = true ↔ P (asTrial r.2)) :
    existsHit (A.filter eligible) test = true ↔
      ∃ t ∈ B, t.eligible paperPolicy ∧ P t := by
  rw [existsHit_iff]
  constructor
  · rintro ⟨r,hr,hp⟩
    obtain ⟨ha,he⟩ := List.mem_filter.mp hr
    exact ⟨_, (h _).mpr ⟨r,ha,rfl⟩,(eligible_iff _).mp he,(ht _).mp hp⟩
  · rintro ⟨t,hm,he,hp⟩
    obtain ⟨r,hr,rfl⟩ := (h t).mp hm
    exact ⟨r,List.mem_filter.mpr ⟨hr,(eligible_iff _).mpr he⟩,(ht _).mpr hp⟩

lemma special_iff (h : RepresentsPool A B) :
    special A = true ↔
      (∃ t ∈ B, t.eligible paperPolicy ∧ paperPolicy.fH ≤ t.z) ∧
      (∃ t ∈ B, t.eligible paperPolicy ∧ t.preferred paperPolicy) := by
  rw [special,Bool.and_eq_true]
  exact and_congr (pool_test h high _ high_iff) (pool_test h preferred _ preferred_iff)

lemma winners_perm (A : Pool) : (winners A).Perm (restricted A) :=
  List.perm_insertionSort _ _

lemma winners_nil (h : RepresentsPool A B) (he : winners A = []) :
    ∀ t ∈ B, ¬ t.eligible paperPolicy := by
  have hp := winners_perm A
  rw [he] at hp
  have hr : restricted A = [] := hp.symm.eq_nil
  unfold restricted at hr
  split at hr <;> rename_i hs
  · have hx := (Bool.and_eq_true _ _ |>.mp hs).2
    obtain ⟨r,hm,hp⟩ := existsHit_iff.mp hx
    exact (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hm,hp⟩) hr).elim
  intro t ht he
  obtain ⟨r,hm,rfl⟩ := (h t).mp ht
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hm,(eligible_iff r).mpr he⟩) hr

lemma winners_max (he : winners A = r :: tail) :
    r ∈ restricted A ∧ ∀ b ∈ restricted A, rate b.2 ≤ rate r.2 := by
  let rel := fun u v : Rated => rate v.2 ≤ rate u.2
  let _ : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans Rated rel := ⟨fun _ _ _ huv hvw => le_trans hvw huv⟩
  have hp := winners_perm A
  have hs : (winners A).Pairwise rel := List.pairwise_insertionSort rel _
  rw [he] at hp hs
  refine ⟨hp.mem_iff.mp (List.mem_cons_self ..),fun b hb => ?_⟩
  rcases List.mem_cons.mp (hp.mem_iff.mpr hb) with rfl|hmem
  · exact le_rfl
  · exact (List.pairwise_cons.mp hs).1 b hmem

lemma winners_cons (h : RepresentsPool A B) (he : winners A = r :: tail) :
    r ∈ A ∧ Selected paperPolicy B (asTrial r.2) := by
  obtain ⟨hm,hbest⟩ := winners_max he
  have hcost (b : Rated) (hb : b ∈ restricted A) : (asTrial b.2).z ≤ (asTrial r.2).z := by
    rw [← rate_eq, ← rate_eq]
    exact Rat.cast_le.mpr (hbest _ hb)
  by_cases hs : special A = true
  · rw [restricted,ite_eq_left hs] at hm
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hm
    obtain ⟨ha,hg⟩ := List.mem_filter.mp hm
    refine ⟨ha,(h _).mpr ⟨r,ha,rfl⟩,(eligible_iff _).mp hg,?_⟩
    rw [ite_eq_left ((special_iff h).mp hs)]
    refine ⟨(preferred_iff _).mp hp,fun t ht hel hpr => ?_⟩
    obtain ⟨b,hb,rfl⟩ := (h t).mp ht
    apply hcost
    rw [restricted,ite_eq_left hs]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hb,(eligible_iff _).mpr hel⟩,
      (preferred_iff _).mpr hpr⟩
  · rw [restricted,ite_eq_right hs] at hm
    obtain ⟨ha,hg⟩ := List.mem_filter.mp hm
    refine ⟨ha,(h _).mpr ⟨r,ha,rfl⟩,(eligible_iff _).mp hg,?_⟩
    rw [ite_eq_right ((special_iff h).not.mp hs)]
    intro t ht hel
    obtain ⟨b,hb,rfl⟩ := (h t).mp ht
    apply hcost
    rw [restricted,ite_eq_right hs]
    exact List.mem_filter.mpr ⟨hb,(eligible_iff _).mpr hel⟩

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {q : Cells.Query} {R : Bands.Region d} {L : Nodes}

theorem chosen_step (hq : Ready q R) (hL : ValidNodes n L) (hs : family n L ⊆ R.children)
    (he : winners (listing (q,xs) L) = r :: tail) :
    (interpret n L r.1).Chosen R ∧ r.1.1.1 ∈ L ∧ r.1.1.2 ∈ L := by
  obtain ⟨hr,hsel⟩ := winners_cons (listing_spec hq hL hs) he
  obtain ⟨ha,hval⟩ := listing_sound hq hL hs hr
  rw [hval] at hsel
  refine ⟨⟨ha,hsel⟩,?_⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hm := triples_iff.mp (List.mem_filter.mp hp).1
  exact ⟨hm.1,hm.2.1⟩

theorem exhausted (hq : Ready q R) (hL : ValidNodes n L) (hs : family n L ⊆ R.children)
    (he : winners (listing (q,xs) L) = []) :
    ∀ t : Step n, t.live = family n L → t.Available R →
      ¬ (t.trial (edgeVec n xs)).eligible paperPolicy := by
  intro t hl ha
  exact winners_nil (listing_spec hq hL hs) he _ ((Step.mem_pool ..).mpr ⟨t,hl,ha,rfl⟩)

end Reservations.ShiftMachine
