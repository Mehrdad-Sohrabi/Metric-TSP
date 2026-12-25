import Reservations.PathDebits
import Reservations.PathEasyBlocks

/-! # Counting the missed edges once, even when both ends are ordinary -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

theorem heavy_end (hj : J ∈ q.cyclic) (he : e ∈ q.heavyPool J) :
    ∃ U V, U ∈ J ∩ q.ordinary ∧ V ∈ usable R.graph J U ∧ Sym2.map q.U e = s(U,V) := by
  obtain ⟨_,i,j,rfl,ho,_⟩ := mem_filter.mp (mem_inter.mp he).1
  obtain ⟨hf,hu,_⟩ := q.block_mem.mp (mem_inter.mp he).2
  exact ⟨_,_,mem_inter.mpr ⟨hu,ho⟩,q.indexed_pool_core hj (q.adj_of_mem
    (inter_subset_right.trans (q.block_sub _)) he),rfl⟩

theorem good_end (hj : J ∈ q.cyclic) (he : e ∈ q.heavyPool J) (T) :
    ∃ U V, U ∈ J ∩ q.ordinary ∧ V ∈ usable R.graph J U ∧ Sym2.map q.U e = s(U,V) ∧
      (e ∈ q.trialEdges T J → V ∈ q.options T J U) := by
  by_cases h : e ∈ q.trialEdges T J
  · obtain ⟨U,V,hv,hh⟩ := (mem_filter.mp h).2
    obtain ⟨_,ho,S,a,_⟩ := q.options_mem.mp hv
    exact ⟨_,_,mem_inter.mpr ⟨a.inside,ho⟩,q.options_sub hv,hh,fun _ => hv⟩
  obtain ⟨U,V,hu,hv,hh⟩ := q.heavy_end hj he
  exact ⟨_,_,hu,hv,hh,fun hh => (h hh).elim⟩

theorem fixed_debit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (h : H ⊆ q.heavyPool J) (T) :
    (∑ e ∈ H, (1-q.cap e)) ≤
      2*q.blockLosses J + q.overcharge J + q.opportunities T J +
        (H \ q.trialEdges T J).card*Incidence.paperPolicy.f := by
  choose! u v hv using fun e he => q.good_end hj (h (x := e) he) T
  let f := fun e => (⟨u e,v e⟩ : Σ _ : Piece n, Piece n)
  have inj : Set.InjOn f H := by
    intro e he g hg eq
    have h₁ : u e = u g := congrArg Sigma.fst eq
    have h₂ : v e = v g := congrArg (fun p : Σ _ : Piece n, Piece n => p.2) eq
    apply Sym2.map.injective q.U_inj
    rw [(hv _ he).2.2.1,(hv _ hg).2.2.1,h₁,h₂]
  have range : H.image f ⊆ (J ∩ q.ordinary).sigma (usable R.graph J) := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact mem_sigma.mpr ⟨(hv e he).1,(hv e he).2.1⟩
  let w := fun a : Σ _ : Piece n, Piece n => q.debitAt T J a.1 a.2
  have le := sum_le_sum_of_subset_of_nonneg range (f := w) (fun a ha _ =>
    q.debitAt_nn hx (mem_inter.mp (mem_sigma.mp ha).1).2 ..)
  rw [sum_image inj,sum_sigma] at le
  refine le_trans ?_ (add_le_add (le.trans (q.debit_total hx hj T)) le_rfl)
  have dd : H \ q.trialEdges T J = H.filter (· ∉ q.trialEdges T J) := by ext; simp
  rw [dd,← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hu,hh,hg,hm⟩ := hv _ he
  rw [cap,q.oriented_mass hg]
  refine le_trans (q.incident_face hx hq hj (mem_inter.mp hu).1 (mem_inter.mp hu).2 hh T)
    (add_le_add le_rfl ?_)
  by_cases ht : e ∈ q.trialEdges T J
  · rw [ite_eq_left (hm ht),ite_eq_right (not_not.mpr ht)]
  rw [ite_eq_left ht]
  split
  · exact Incidence.paperPolicy.nonneg
  exact le_rfl

theorem fixed_charge (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    (∑ e ∈ H, (1-q.cap e)) ≤
      2*q.blockLosses J + q.overcharge J + q.opportunities T J +
        2*Incidence.paperPolicy.f*((T \ H).card + (q.strings J).card - (1:ℝ)) := by
  refine (q.fixed_debit hx hq hj h.1.sub T).trans (add_le_add le_rfl ?_)
  have hn : ((H \ q.trialEdges T J).card:ℝ) + 2 ≤
      2*((T \ H).card + ((q.strings J).card:ℝ)) := by exact_mod_cast q.missed_count hj h t keeps
  linarith only [mul_le_mul_of_nonneg_right hn Incidence.paperPolicy.nonneg]

end Reservations.Bands.Region.Schedule
