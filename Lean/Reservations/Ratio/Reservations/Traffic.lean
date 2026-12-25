import Reservations.LaminarEdits

/-!
# Accounting for an original exit across seven edited positions

Each added fresh copy is counted separately even when its label is
identical to a deleted original. The only nonlinear term in the parity
of a singleton exit comes from its unique owner. The proof is independent
of the depth of the hierarchy.
-/
noncomputable section
namespace Reservations.Exterior
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical

instance : Fintype Position :=
  ⟨{.a,.b,.c,.d,.e,.f,.g},by intro p; cases p <;> simp⟩

theorem pos_card : Fintype.card Position = 7 := by decide

namespace Exchange
variable {n : ℕ} {ι : Type} {G : Edges n} {D : Finset ι} {P U : ι → Shore n}

def bit (n : ℕ) : Bool := decide (n % 2 = 1)

theorem bit_add (a b : ℕ) : bit (a+b) = (bit a ^^ bit b) := by
  rw [bit,bit,bit, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;> rw [ha,hb] <;> decide

theorem bit_true (a : ℕ) : bit a = true ↔ Odd a := by
  simp [bit,Nat.odd_iff]

theorem bit_one : bit 1 = true := rfl
theorem bit_zero : bit 0 = false := rfl

theorem count_sum (D : Finset ι) (A : ι → Edges n) (E : Finset (Label n)) :
    count (∑ i ∈ D, A i) E = ∑ i ∈ D, count (A i) E := by
  induction D using Finset.induction_on with
  | empty => simp [count]
  | @insert i D hi ih => rw [sum_insert hi, sum_insert hi, count_add,ih]

def Touch (G : Edges n) (P U : Shore n) (E : Finset (Label n)) : Prop :=
  ∃ e ∈ G, e ∈ inner P U ∧ e ∈ E

theorem singleton_label {E : Finset (Label n)} (one : count G E = 1) :
    ∃ f, ∀ e ∈ G, e ∈ E → e = f := by
  obtain ⟨f,he⟩ := Multiset.card_eq_one.mp one
  refine ⟨f,fun e h h' => ?_⟩
  have hm : e ∈ G.filter fun e => e ∈ E := Multiset.mem_filter.mpr ⟨h,h'⟩
  rw [he] at hm
  exact Multiset.mem_singleton.mp hm

theorem unique_touch (h : Hierarchy D P U) {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    (hne : i ≠ j) {E : Finset (Label n)} (one : count G E = 1)
    (ht : Touch G (P i) (U i) E) : ¬Touch G (P j) (U j) E := by
  obtain ⟨f,hf⟩ := singleton_label one
  obtain ⟨e,he,hin,he'⟩ := ht
  rintro ⟨a,ha,han,ha'⟩
  have eqa := (hf e he he').trans (hf a ha ha').symm
  subst a
  exact nested_unique h hi hj hne hin han

structure Traffic (G : Edges n) (P U : Shore n)
    (m : Position → Move n) (extra : Position → Edges n) : Prop where
  valid : ∀ p, (m p).Sound G P U
  pattern : ∀ E : Finset (Label n), count G E = 1 →
    ∃ (rs : List Position) (l : Loss), (¬Touch G P U E → l = .none) ∧
      ∀ p, bit (count (m p).del E + count (m p).add E) =
        (repairParity rs p ^^ l.lost p ^^ bit (count (extra p) E))

variable {m : ι → Position → Move n} {extra : ι → Position → Edges n}

def fresh (D : Finset ι) (extra : ι → Position → Edges n) (p : Position) :=
  ∑ i ∈ D, extra i p

def trafficAt (D : Finset ι) (m : ι → Position → Move n)
    (p : Position) (E : Finset (Label n)) :=
  ∑ i ∈ D, (count (m i p).del E + count (m i p).add E)

theorem repo_append (rs ts : List Position) (p : Position) :
    repairParity (rs ++ ts) p = (repairParity rs p ^^ repairParity ts p) := by
  induction rs with
  | nil => simp [repairParity]
  | cons r rs ih =>
    change (Exterior.support r p ^^ repairParity (rs ++ ts) p) =
      ((Exterior.support r p ^^ repairParity rs p) ^^ repairParity ts p)
    rw [ih,Bool.xor_assoc]

theorem combine_traffic (h : Hierarchy D P U)
    (hs : ∀ i ∈ D, Traffic G (P i) (U i) (m i) (extra i))
    {E : Finset (Label n)} (one : count G E = 1) :
    ∃ (rs : List Position) (l : Loss),
      ((∀ i ∈ D, ¬Touch G (P i) (U i) E) → l = .none) ∧
      ∀ p, bit (trafficAt D m p E) =
        (repairParity rs p ^^ l.lost p ^^ bit (count (fresh D extra p) E)) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨[],.none,fun _ => rfl,fun p => ?_⟩
    simp [trafficAt, fresh, count, Loss.lost, repairParity, bit]
  | @insert i D hi ih =>
    have hp : Hierarchy D P U :=
      ⟨fun i hi => h.child i (mem_insert_of_mem hi),
        fun i hi j hj => h.apart i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩
    obtain ⟨rs,l,hl,he⟩ := ih hp (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨ts,k,hk,hf⟩ := (hs i (mem_insert_self ..)).pattern E one
    have exc : k = .none ∨ l = .none := by
      by_cases ht : Touch G (P i) (U i) E
      · refine .inr (hl fun j hj => unique_touch h (mem_insert_self ..)
          (mem_insert_of_mem hj) ?_ one ht)
        exact fun hij => hi (hij.symm ▸ hj)
      · exact .inl (hk ht)
    suffices ∃ loss : Loss, (k = .none → l = .none → loss = .none) ∧
        ∀ p, loss.lost p = (k.lost p ^^ l.lost p) by
      obtain ⟨loss,hzero,hxor⟩ := this
      refine ⟨ts ++ rs,loss,fun hn => hzero (hk (hn i (mem_insert_self ..)))
        (hl (fun j hj => hn j (mem_insert_of_mem hj))),fun p => ?_⟩
      have st : trafficAt (insert i D) m p E =
          count (m i p).del E + count (m i p).add E + trafficAt D m p E :=
        sum_insert hi
      have sf : fresh (insert i D) extra p = extra i p + fresh D extra p := sum_insert hi
      rw [st,sf,count_add,bit_add,he,hf,repo_append,hxor,bit_add]
      simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]
    rcases exc with rfl|rfl
    · exact ⟨l,fun _ h => h,by simp [Loss.lost]⟩
    · exact ⟨k,fun h _ => h,by simp [Loss.lost]⟩

theorem actual_parity (h : Hierarchy D P U)
    (hs : ∀ i ∈ D, Traffic G (P i) (U i) (m i) (extra i))
    {E : Finset (Label n)} (one : count G E = 1) :
    ∃ (rs : List Position) (l : Loss),
      ∀ p, bit (count (result G D (fun i => m i p)) E) =
        (oddAt rs l p ^^ bit (count (fresh D extra p) E)) := by
  obtain ⟨rs,l,_,he⟩ := combine_traffic h hs one
  refine ⟨rs,l,fun p => ?_⟩
  let L := ∑ i ∈ D, (m i p).del
  let A := ∑ i ∈ D, (m i p).add
  have hsub : L ≤ G := del_le h (fun i hi => (hs i hi).valid p)
  have hcount := congrArg (fun F => count F E) (Multiset.sub_add_cancel hsub)
  simp only [count_add,one] at hcount
  have eq : bit (count (G-L) E + count A E) = (true ^^ bit (trafficAt D m p E)) := by
    have htr : trafficAt D m p E = count L E + count A E := by
      simp only [trafficAt,L,A,count_sum,sum_add_distrib]
    rw [htr,← bit_one,← hcount,← bit_add]
    unfold bit
    congr 2
    omega
  change bit (count (G-L+A) E) = _
  rw [count_add,eq,he,oddAt]
  simp

def counter (D : Finset ι) (extra : ι → Position → Edges n) (E : Finset (Label n)) :=
  ∑ p, count (fresh D extra p) E

def available (G : Edges n) (D : Finset ι) (m : ι → Position → Move n)
    (E : Finset (Label n)) (p : Position) :=
  Odd (count (result G D (fun i => m i p)) E)

/-- With no extra copies two distinct positions are available. With at
most one extra copy at least one position remains available. -/
theorem two_and_one (h : Hierarchy D P U)
    (hs : ∀ i ∈ D, Traffic G (P i) (U i) (m i) (extra i))
    {E : Finset (Label n)} (one : count G E = 1) :
    (counter D extra E = 0 → ∃ p q, p ≠ q ∧ available G D m E p ∧ available G D m E q) ∧
    (counter D extra E ≤ 1 → ∃ p, available G D m E p) := by
  obtain ⟨rs,l,he⟩ := actual_parity h hs one
  obtain ⟨p,q,hpq,hp,hq⟩ := exists_pair (two_odd rs l)
  let r := fun p => count (fresh D extra p) E
  have hsum : r p + r q ≤ counter D extra E := by
    have hh := sum_le_sum_of_subset (show ({p,q} : Finset Position) ⊆ univ from subset_univ _)
      (f := r)
    rw [sum_pair hpq] at hh
    exact hh
  have ok (w : Position) (ha : oddAt rs l w = true) (hz : r w = 0) :
      available G D m E w := by
    unfold available
    rw [← bit_true,he,ha,show count (fresh D extra w) E = 0 from hz]
    rfl
  constructor
  · intro hz
    exact ⟨p,q,hpq,ok p hp (by omega),ok q hq (by omega)⟩
  · intro hz
    by_cases h : r p = 0
    · exact ⟨p,ok p hp h⟩
    · exact ⟨q,ok q hq (by omega)⟩

theorem result_count {m : ι → Move n} (h : Hierarchy D P U)
    (hs : ∀ i ∈ D, (m i).Sound G (P i) (U i)) (E : Finset (Label n)) :
    count (result G D m) E + (∑ i ∈ D, count (m i).del E) =
      count G E + (∑ i ∈ D, count (m i).add E) := by
  have hh := congrArg (fun F => count F E) (Multiset.sub_add_cancel (del_le h hs))
  simp only [count_add,count_sum] at hh
  simp only [result,edited,count_add,count_sum]
  omega

theorem nonancestor (h : Hierarchy D P U) {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    (hna : ¬ P i ⊂ P j) {f : Label n} (hf : f ∈ internalEdges (P j)) :
    f ∉ outer (P i) (U i) := by
  rw [outer_eq (h.child i hi)]
  intro he
  obtain ⟨hc,hn⟩ := mem_sdiff.mp he
  by_cases hij : i = j
  · subst j; exact hn hf
  rcases h.apart i hi j hj hij with hd | ⟨hlt,_⟩ | ⟨hlt,_⟩
  · exact side_no_cross (.inr (hd.symm.mono_right (h.child i hi))) hf hc
  · exact hn (internalEdges_mono hlt.1 hf)
  · exact hna hlt

theorem hierarchy_restrict {D' : Finset ι} (h : Hierarchy D P U) (sub : D' ⊆ D) :
    Hierarchy D' P U :=
  ⟨fun i hi => h.child i (sub hi),fun i hi j hj => h.apart i (sub hi) j (sub hj)⟩

/-- Once the ancestors have been processed, no subsequent decision
changes the measured exterior count. -/
theorem ancestor_count {m : ι → Move n} (h : Hierarchy D P U)
    (hs : ∀ i ∈ D, (m i).Sound G (P i) (U i)) {i : ι} (hi : i ∈ D)
    {D' : Finset ι} (sub : D' ⊆ D) (all : ∀ j ∈ D, P i ⊂ P j → j ∈ D') :
    count (result G D m) (outer (P i) (U i)) =
      count (result G D' m) (outer (P i) (U i)) := by
  let E := outer (P i) (U i)
  have hdel : ∑ j ∈ D', count (m j).del E = ∑ j ∈ D, count (m j).del E := by
    refine sum_subset sub fun j hj hout => count_zero fun f hf => ?_
    exact nonancestor h hi hj (fun hh => hout (all j hj hh))
      (mem_inter.mp ((hs j hj).rem f hf)).2
  have hadd : ∑ j ∈ D', count (m j).add E = ∑ j ∈ D, count (m j).add E := by
    refine sum_subset sub fun j hj hout => count_zero fun f hf => ?_
    exact nonancestor h hi hj (fun hh => hout (all j hj hh)) ((hs j hj).ins f hf)
  have h1 := result_count h hs E
  have h2 := result_count (hierarchy_restrict h sub) (fun j hj => hs j (sub hj)) E
  rw [hdel,hadd] at h2
  exact Nat.add_right_cancel (h1.trans h2.symm)

end Exchange
end Reservations.Exterior
