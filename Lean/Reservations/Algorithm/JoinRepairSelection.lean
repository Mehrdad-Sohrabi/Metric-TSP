import JoinRepairMenu

/-!
# What remains to prove about the generation of trials

For every finite input list of trials, even an empty list, the machine
compares the baseline with every valid completion and satisfies the
all-size LP bound. One family of tests with sufficient savings implies
the stronger decimal conclusion. Other trials need no certificates.
-/

namespace Reservations.Price
open MetricTSP Turing Turing.MultiTapeTM
open RecursiveTSP.Pricing hiding Edges
variable {n : ℕ} {d : Prices n} {ts : Trials} {x : Prim.Cost n}

def Saving (d : Prices n) (x : Prim.Cost n) (ts : Trials) : Prop :=
  ∃ (m : ℕ) (a : TestsAt n m) (es : Edges) (F : Multiset (Sym2 (Fin n))),
    (es,a.raw) ∈ ts ∧ Represents es F ∧ Conditions a F ∧
    cost (realCost d) F + (∑ i, realCost d (a.rules.label i) * ∑ e ∈ a.rules.B i, x e) ≤
      (1 - 4350669 / 43317200000) * TSPGap.lpCost (realCost d) x

lemma saving_bound (hn : 3 ≤ n) (hd : Metric d) (hx : x ∈ TSPGap.subtourLP n)
    (hs : Saving d x ts) (ht : IsTour n (select (input d,ts))) :
    Bound (cycleCost d ht) (TSPGap.lpCost (realCost d) x) := by
  obtain ⟨m,a,es,F,hin,hr,ha,hb⟩ := hs
  obtain ⟨ht',hc⟩ := solve_spec hn hd hx hr ha.admissible
  have hv : IsTour n (run (input d,es,a.raw)) := by rw [a.run_input]; exact ht'
  have hmem := candidate_mem hin hv
  have hle := (select_spec hn hd ts).choose_spec _ hmem hv
  have hsame : cycleCost d hv = cycleCost d ht' := by
    have hex := a.run_input d es
    generalize run (input d,es,a.raw) = u at hv hex
    subst u
    rfl
  rw [hsame] at hle
  have hp : 0 ≤ TSPGap.lpCost (realCost d) x :=
    Finset.sum_nonneg fun e _ => mul_nonneg ((real_metric hd).1 e) (hx.1 e)
  refine to_target hp (hle.trans (hc.trans ?_))
  unfold margin
  linarith only [hb]

lemma bound_mono {a b L : ℝ} (h : a ≤ b) (hb : Bound b L) : Bound a L :=
  ⟨h.trans hb.1,fun hp => h.trans_lt (hb.2 hp)⟩

theorem batch_machine :
    Machine (encPair matrixEncoding batchEnc) natEncoding select ∧
    ∀ {k : ℕ}, 3 ≤ k → ∀ b : Prices k, Metric b →
      ∀ y ∈ TSPGap.subtourLP k, ∀ trials : Trials,
      ∃ ht : IsTour k (select (input b,trials)),
        cycleCost b ht ≤ (3 / 2 - 1 / (k : ℝ)) * TSPGap.lpCost (realCost b) y ∧
        (Christofides.CheapTree b y ∨ Saving b y trials →
          Bound (cycleCost b ht) (TSPGap.lpCost (realCost b) y)) := by
  refine ⟨compile select_poly,?_⟩
  intro k hn b hb y hy trials
  obtain ⟨ht,hmin⟩ := select_spec hn hb trials
  obtain ⟨hv,hbase,hcheap⟩ := Christofides.all_sizes_machine.2 hn b hb y hy
  have hle := hmin _ (List.mem_cons_self ..) hv
  refine ⟨ht,hle.trans hbase,?_⟩
  rintro (hc|hs)
  · exact bound_mono hle (hcheap hc)
  · exact saving_bound hn hb hy hs ht

end Reservations.Price
