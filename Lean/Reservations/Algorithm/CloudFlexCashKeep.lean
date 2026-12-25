import CloudFlexCashOffers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact charges and label copies for a sublist of search edges -/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Paths.Search Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

def baseFee (z : Tender) (a : Index) :=
  edgeEntry z.1.1.1.1.1 z.1.1.1.1.2.1 a.1 a.2
def premiumFee (z : Tender) (a : Index) :=
  z.1.1.1.2 * retained z.1.1.1.2 z.2 a
def retainedFee (z : Tender) (r : Row) :=
  if r.2.2 < cap then premiumFee z r.1.2 else 0
def keptFee (z : Tender) (r : Row) := baseFee z r.1.2 + retainedFee z r
def keep (z : Tender) (D : List Row) : Rows × ℚ :=
  (D.map (·.1.2),(D.map (keptFee z)).sum)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {E U : Labels q.final.card} {D : List Row} {r : Row} {e : Label q.final.card}
    {a : Index} {b : Label n}

def Partial (P : PriceRun S B) (E : Labels q.final.card) (D : List Row) : Prop :=
  E ⊆ P.tree ∧ ∃ (I : List (Label q.final.card)) (f : Label q.final.card → Row),
    I.Nodup ∧ I.toFinset = E ∧ D = I.map f ∧ ∀ e ∈ E, RowFor P e (f e)

theorem Partial.filter (hd : Partial P E D) (p : Row → Bool)
    (hk : ∀ e ∈ E, ∀ r, RowFor P e r → (p r = true ↔ e ∈ U)) :
    Partial P (E ∩ U) (D.filter p) := by
  obtain ⟨sub,I,f,nd,rfl,rfl,ok⟩ := hd
  refine ⟨inter_subset_left.trans sub,I.filter (p ∘ f),f,nd.filter _,?_,
    List.filter_map ..,fun e he => ok e (mem_inter.mp he).1⟩
  ext e
  rw [List.mem_toFinset,List.mem_filter,mem_inter,List.mem_toFinset]
  exact and_congr_right fun he =>
    hk e (List.mem_toFinset.mpr he) _ (ok _ (List.mem_toFinset.mpr he))

theorem Partial.sound (hd : Partial P E D) (hr : r ∈ D) : ∃ e ∈ E, RowFor P e r := by
  obtain ⟨_,I,f,nd,rfl,rfl,ok⟩ := hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  exact ⟨e,List.mem_toFinset.mpr he,ok _ (List.mem_toFinset.mpr he)⟩

theorem Partial.complete (hd : Partial P E D) (he : e ∈ E) : ∃ r ∈ D, RowFor P e r := by
  obtain ⟨_,I,f,nd,rfl,rfl,ok⟩ := hd
  exact ⟨_,List.mem_map_of_mem (List.mem_toFinset.mp he),ok _ he⟩

theorem named (hr : RowFor P e r) : Cable.Names (P.labels e) r.1.2 := by
  obtain ⟨i,j,ha,hb⟩ := hr.label
  exact ⟨i,j,hb,ha⟩

theorem baseFee_eq (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (ha : Cable.Names b a) : (baseFee z a : ℝ) = c b := by
  obtain ⟨i,j,rfl,rfl⟩ := ha
  rw [baseFee,sz,← h.status.metric]
  rfl

theorem premiumFee_eq (h : Info S z.1 z.2 σ) (ha : Cable.Names b a) :
    (premiumFee z a : ℝ) = R.price*S.tracking b := by
  obtain ⟨i,j,rfl,rfl⟩ := ha
  rw [premiumFee,Rat.cast_mul,h.status.level,h.tracking]

theorem retainedFee_eq (h : Info S z.1 z.2 σ) (_sz : z.1.1.1.1.1 = n)
    (ht : e ∈ P.tree) (hr : RowFor P e r) :
    (retainedFee z r : ℝ) = P.surchargeAt e := by
  have cheap : r.2.2 < cap ↔ e ∉ P.stopped := by
    rw [←Rat.cast_lt (K:=ℝ),cap_eq,hr.price,PriceRun.stopped,mem_filter,mem_sdiff,
        and_iff_right ht]
    by_cases hp : e ∈ B.prescribed
    · have pos : 0 < paperStop :=
        lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : (0:ℚ) < Column.rho)) paper_stop_le
      rw [Book.rate,ite_eq_left hp]
      simp [hp,pos]
    simp [hp]
  by_cases he : e ∉ P.stopped
  · rw [retainedFee,ite_eq_left (cheap.mpr he),premiumFee_eq h (named hr),P.surchargeAt_eq ht he]
  have hit := mem_filter.mp (not_not.mp he)
  rw [retainedFee,ite_eq_right (mt cheap.mp he),Rat.cast_zero,PriceRun.surchargeAt,
    ite_eq_right (not_or.mpr ⟨(mem_sdiff.mp hit.1).2,not_lt.mpr hit.2⟩)]

theorem keptFee_eq (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (ht : e ∈ P.tree) (hr : RowFor P e r) :
    (keptFee z r : ℝ) = c (P.labels e) + P.surchargeAt e := by
  rw [keptFee,Rat.cast_add,baseFee_eq h sz (named hr),retainedFee_eq h sz ht hr]

theorem keep_copies (hd : Partial P E D) :
    Copies (copies E P.labels) (D.map (·.1.2)) := by
  obtain ⟨sub,I,f,nd,rfl,rfl,ok⟩ := hd
  rw [copies,List.toFinset_val,List.dedup_eq_self.mpr nd]
  clear nd sub
  induction I with
  | nil => exact .nil
  | cons e I ih =>
    rw [List.toFinset_cons] at ok
    exact .add (named (ok e (mem_insert_self ..))) (ih (fun a ha => ok a (mem_insert_of_mem ha)))

theorem keep_total (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n) (hd : Partial P E D) :
    ((keep z D).2 : ℝ) = ∑ e ∈ E, (c (P.labels e) + P.surchargeAt e) := by
  obtain ⟨sub,I,f,nd,rfl,rfl,ok⟩ := hd
  simp only [keep,rat_sum,List.map_map,List.sum_toFinset _ nd]
  exact congrArg List.sum (List.map_congr_left fun e he =>
    keptFee_eq h sz (sub (List.mem_toFinset.mpr he)) (ok _ (List.mem_toFinset.mpr he)))

theorem keep_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n) (hd : Partial P E D) :
    Copies (copies E P.labels) (keep z D).1 ∧
    ((keep z D).2 : ℝ) = RecursiveTSP.Pricing.cost c (copies E P.labels) +
      RecursiveTSP.Pricing.cost (fun b => R.price*S.tracking b) (copies (E \ P.stopped) P.labels) := by
  refine ⟨keep_copies hd,?_⟩
  rw [keep_total h sz hd,sum_add_distrib,cost_copies,cost_copies]
  congr 1
  have eq : E \ P.stopped = E.filter (· ∉ P.stopped) := by ext; simp
  rw [eq,sum_filter]
  refine sum_congr rfl fun e he => ?_
  split
  next hn => exact P.surchargeAt_eq (hd.1 he) hn
  next hn =>
    obtain ⟨hey,hp⟩ := mem_filter.mp (not_not.mp hn)
    exact ite_eq_right (not_or.mpr ⟨(mem_sdiff.mp hey).2,not_lt.mpr hp⟩)

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.keep_spec

