import Reservations.RoutePairCases

/-! # An explicit ceiling for both choices, with only one tracked pair label -/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {U V W A : Piece n} {D : Finset (Piece n)} {w : Vec n} {G : Edges n}

def quote (R : Region d) (s : Step n) (w : Vec n) :=
  max (Bands.least w (betweenEdges s.U s.V) +
    Bands.least c (offers s.U s.C)*((s.trial x).x+(s.trial x).b))
    (ceiling*R.price + (Column.mu:ℝ)*R.price*(s.trial x).b)

def dueStep (R : Region d) (s : Step n) (w : Vec n) :=
  quote R s w + ceiling*R.price*(s.increase R)

theorem to_cell (a : s.Available R) (h : U ∈ s.ends) :
    ∃ b ∈ offers U s.C, c b ≤ (Column.mu:ℝ)*R.price := by
  obtain ⟨V,hv,he⟩ := a.contact h
  obtain ⟨b,hb,hc⟩ := find_label he
  exact ⟨b,mem_offers.mpr ⟨V,hv,hb⟩,hc⟩

theorem main_price (a : s.Available R) (hx : x ∈ subtourLP n) (hw : Tariff R w) (G : Edges n) :
    ∃ K : Kit n, MainKit R s G K ∧ Charge w c x K ≤ quote R s w := by
  have hn : 0 ≤ (s.trial x).b := a.trial_fields.2.symm ▸
    (show 0 ≤ s.b x from sum_nonneg fun i _ => hx.1 i)
  obtain ⟨p,hp,hc⟩ := find_label a.adj
  by_cases h : Even (crossings s.U G)
  · obtain ⟨r,hr,_⟩ := to_cell a s.on_left
    obtain ⟨b,hb,hb'⟩ := (offers s.U s.C).exists_min_image c ⟨r,hr⟩
    obtain ⟨i,hi,hh⟩ := (betweenEdges s.U s.V).exists_min_image w ⟨p,hp⟩
    obtain ⟨K,hk,hcost⟩ := even_main a hi hb h w
    refine ⟨K,hk,le_trans ?_ (le_max_left _ _)⟩
    rw [hcost,Bands.least_eq hi hh,Bands.least_eq hb hb']
  obtain ⟨t,ht,ht'⟩ := to_cell a s.on_right
  obtain ⟨K,hk,hcost⟩ := odd_main a hp ht (Nat.not_even_iff_odd.mp h) w
  refine ⟨K,hk,le_trans ?_ (le_max_right _ _)⟩
  rw [hcost,ceiling,add_mul]
  exact add_le_add ((hw.low _).trans (add_le_add ht' le_rfl)) (mul_le_mul_of_nonneg_right hc hn)

structure StepKit {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d) (s : Step n)
    (G : Edges n) (K : Kit n) : Prop where
  clean : Clean K
  odd : OddAfter G K
  location : ∀ i ∈ K.1, Internal s.live i
  witness : ∀ r ∈ K.2, r.shore = s.U
  connect : ∀ A, Passed A K → Whole A s.live → Agrees R A s.rest → Agrees R A s.live

theorem step_offer (a : s.Available R) (hx : x ∈ subtourLP n) (hw : Tariff R w) (G : Edges n) :
    ∃ K : Kit n, StepKit R s G K ∧ Charge w c x K ≤ dueStep R s w := by
  obtain ⟨v⟩ := attach a
  obtain ⟨K,hk,hcost⟩ := main_price a hx hw (G+v.kept)
  refine ⟨(v.kept,0)+K,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact clean_add.mpr ⟨clean_no_test (fun i hi => live_safe a (v.internal a hi)),hk.clean⟩
  · exact (no_test G v.kept).seq hk.odd (quiet_no_test _ _)
  · intro i hi
    exact (Multiset.mem_add.mp hi).elim (fun h => v.internal a h) (hk.location i)
  · intro r hr
    exact hk.witness r (by simpa using hr)
  · intro A hp ha hf
    obtain ⟨h1,h2⟩ := passed_add.mp hp
    exact v.connected a ha hf h1.1 (hk.connect A h2 ha hf)
  rw [map_add,charge_no_test,dueStep,add_comm]
  exact add_le_add hcost (v.bill a hw)

end Reservations.Bands.Region.Step
