import CloudBlockPlayed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! One principal instruction. Two menus are stored, one for each
possible parity after paying the side links. The backup is unchanged. -/
namespace Reservations.Paper.Basis.Pairs
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region Region.Step Region.Schedule Schedules Grid Paths.Global Route Residual Paths.Pairs
open Paper.Cable
set_option maxHeartbeats 3600000
set_option maxRecDepth 8700

abbrev Form := Flex.Index × Source
abbrev Ticket := Rows × Form × Form

def pick (a : Ticket) (es : Rows) : Form :=
  if Cable.odd a.2.1.2.2.1 es then a.2.2 else a.2.1

def issue (a : Ticket) (es : Rows) : Slip :=
  let f := pick a (es ++ a.1)
  (a.1 ++ [f.1], [f.2])

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {R : d.Region} {s : Region.Step n} {L : d.Schedules hx} {z : Ticket}

def bill (s : Region.Step n) (k b : Label n) (M : Labels n) : Kit n :=
  ({k},{⟨s.U,M,b⟩})

structure Shown (s : Region.Step n) (k b : Label n) (M : Labels n) (f : Form) : Prop where
  kept : Names k f.1
  backup : Names b f.2.1
  shore : Side s.U f.2.2.1
  menu : Marks M f.2.2.2

theorem Shown.codes {k b : Label n} {M : Labels n} {f : Form} (h : Shown s k b M f) :
    Codes (bill s k b M) ([f.1],[f.2]) :=
  ⟨.add h.kept .nil,.cons ⟨h.backup,h.shore,h.menu⟩ .nil⟩

structure Ready (L : d.Schedules hx) (R : d.Region) (s : Region.Step n) (z : Ticket) where
  sides : SideLinks R s
  output : Copies sides.kept z.1
  b : Label n
  p : Label n
  t : Label n
  left : b ∈ offers s.U s.C
  least : ∀ e ∈ offers s.U s.C, c b ≤ c e
  mate : p ∈ betweenEdges s.U s.V
  minimum : ∃ D : Edges n, D ≤ {p} ∧ c p + L.markBalance R D = L.adjustedMate R s
  right : t ∈ offers s.V s.C
  cheap : c t ≤ (Column.mu:ℝ)*R.price
  even : Shown s p b (offers s.U s.C) z.2.1
  odd : Shown s t b (offers s.U s.C ∪ betweenEdges s.U s.V) z.2.2

theorem check_p {p b : Label n} {G : Edges n} (a : s.Available R)
    (hx : p ∈ betweenEdges s.U s.V) (hb : b ∈ offers s.U s.C)
    (hp : Even (crossings s.U G)) :
    let K := bill s p b (offers s.U s.C); MainKit R s G K ∧
      Charge c c x K = c p + c b * ((s.trial x).x + (s.trial x).b) := by
  simp only [bill]
  constructor
  · refine main_kit a ⟨_,a.left,_,a.right,a.adj.ne,hx⟩
      (a.C_internal s.on_left hb) hb ?_ ?_
    · rw [crossed,hit_once (incident (disjoint_uv a) hx)]
      exact hp.add_odd odd_one
    intro A hw hf hk i hi hn U hu V hv
    have h := a.uniform hw hf s.on_left hi hn _ hv
    rcases mem_insert.mp hu with rfl|h'
    · exact h
    rw [mem_singleton.mp h']
    exact ((hw _ a.left).equal (hw _ a.right) hx hk).symm.trans h
  rw [charged_link,a.trial_fields.1,a.trial_fields.2,← a.mass_eq]
  rfl

theorem check_t {t b : Label n} {G : Edges n} (a : s.Available R)
    (hb : b ∈ offers s.U s.C) (ht : t ∈ offers s.V s.C)
    (hp : Odd (crossings s.U G)) :
    let K := bill s t b (offers s.U s.C ∪ betweenEdges s.U s.V); MainKit R s G K ∧ Charge c c x K = c t + c b * (s.trial x).b := by
  simp only [bill]
  constructor
  · refine main_kit a (a.C_internal s.on_right ht)
      (a.C_internal s.on_left hb) (mem_union_left _ hb) ?_ ?_
    · have hh := absent (disjoint_uv a) a.leftC (show t ∈ betweenEdges s.V (s.C.biUnion id) from ht)
      rw [crossed,quiet (G:={t}) (by simpa using hh),add_zero]
      exact hp
    intro A hw hf hk i hi hn U hu V hv
    have h := a.uniform hw hf s.on_right ht hk _ hv
    rcases mem_insert.mp hu with rfl|h'
    · rcases mem_union.mp hi with he|he
      · exact a.uniform hw hf s.on_left he hn _ hv
      exact ((hw _ a.left).equal (hw _ a.right) he hn).trans h
    rw [mem_singleton.mp h']
    exact h
  have eq : cutEdges s.U \ (offers s.U s.C ∪ betweenEdges s.U s.V) =
      s.forbidden \ betweenEdges s.U s.V := by
    ext e
    rw [mem_sdiff,mem_union,mem_sdiff,forbidden,mem_sdiff,offers]
    tauto
  rw [charged_link,a.trial_fields.2,eq]
  rfl


theorem principal (hc : IsMetric c) (a : s.Choice R) (u : Ready L R s z) (G : Edges n) (es : Rows) :
    ∃ (K : Kit n) (D : Edges n), MainKit R s G K ∧ (∃ e ∈ s.principalSet, K.1 = {e}) ∧ D ≤ K.1 ∧ D.card ≤ 1 ∧
      (∀ p ∈ D, p ∈ betweenEdges s.U s.V) ∧
      Charge c c x K + L.markBalance R D ≤ L.mainAllowance R s ∧
      (Copies G es → Codes K ([(pick z es).1],[(pick z es).2])) := by
  have hb := u.left
  have hm := u.least
  have hi : ∀ e ∈ offers s.U s.C, Internal R.children e :=
    fun _ he => (a.toAvailable.C_internal s.on_left he).weaken a.sub
  have h₀ := least_label hi ⟨u.b,hb⟩
  rw [Bands.least_eq hb hm] at h₀
  have hlo := h₀
  have h₁ := mul_le_mul_of_nonneg_left ((a.admissible hx).2.1.trans
    (a.admissible hx).2.2) (sub_nonneg.mpr h₀)
  rw [mul_sum] at h₁
  have h₂ : (∑ e ∈ offers s.U s.C, (c u.b-R.price)*x e) ≤ L.repairFunds s :=
    sum_le_sum fun e he => mul_le_mul_of_nonneg_right
      ((sub_le_sub (hm e he) le_rfl).trans (L.exact_above hc (hi e he))) (hx.1 e)
  have hcost : c u.b*((s.trial x).x+(s.trial x).b) ≤ R.price*((s.trial x).x+(s.trial x).b) +
      L.repairFunds s := by linarith only [h₁,h₂]
  clear h₁ h₂

  have h := a.toAvailable
  have hs : 0 < R.price := d.positive _
  have eq : L.mainAllowance R s = (Column.mu:ℝ)*R.price +
      R.price*((s.trial x).x+(s.trial x).b) + L.mateBudget s + L.repairFunds s -
      mateCredit R s - mateShare s x*((Column.B:ℝ)*R.price) := by
    rw [mainAllowance,pairPayment,picked,sum_union (picked_disjoint h),mateBudget,
      repairFunds,Incidence.Trial.z,Grid.mu_eq]
    ring
  by_cases he : Even (crossings s.U G)

  · obtain ⟨D,hD,hy⟩ := u.minimum
    obtain ⟨hk,hcharge⟩ := check_p h u.mate hb he
    refine ⟨_,D,hk,⟨u.p,mem_union_left _ u.mate,rfl⟩,hD,by simpa using Multiset.card_le_card hD,?_,?_,?_⟩
    · intro e he
      exact (Multiset.mem_singleton.mp (Multiset.mem_of_le hD he)).symm ▸ u.mate
    · rw [eq,hcharge]
      linarith only [hy,hcost,L.mate_budget hc h]
    intro hw
    rw [pick,if_neg (mt (hw.odd_iff u.even.shore).mp (Nat.not_odd_iff_even.mpr he))]
    exact u.even.codes
  obtain ⟨hk,hcharge⟩ := check_t h hb u.right (Nat.not_even_iff_odd.mp he)
  refine ⟨_,0,hk,⟨u.t,mem_union_right _ u.right,rfl⟩,by simp,by simp,by simp,?_,?_⟩
  · have ht' := u.cheap
    have h₁ : mateCredit R s ≤ L.mateBudget s := by
      have ha := sum_le_sum (s := betweenEdges s.U s.V) fun _ he => (L.mate_bounds hc h he).1
      have hm : (s.trial x).x = ∑ e ∈ betweenEdges s.U s.V, x e := h.trial_fields.1
      rw [← mul_sum,← hm,mul_comm] at ha
      exact ha
    have hn := (a.bounds hx).1
    have h₂ : mateShare s x*((Column.B:ℝ)*R.price) ≤ (s.trial x).x*R.price := rebate_le hs.le hn
    rw [eq,hcharge,show L.markBalance R 0 = 0 from by simp [markBalance,cost]]
    linarith only [ht',hcost,h₁,h₂,mul_le_mul_of_nonneg_right hlo hn]
  
  intro hw
  rw [pick,if_pos ((hw.odd_iff u.even.shore).mpr (Nat.not_even_iff_odd.mp he))]
  exact u.odd.codes

end
end Reservations.Paper.Basis.Pairs
#print axioms Reservations.Paper.Basis.Pairs.principal
