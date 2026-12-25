import Reservations.PaperPivotSource

/-!
# Earlier lower type-zero donor at the residual pivot

The singleton outside-loss estimate applies to any distinct mark,
including that of the partner witness. Here we take the residual
pivot last, restoring a factor one half.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k}

theorem pivot_outside (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hun : UnmarkedNeed w) (hsup : SingletonSupport w)
    {j : J} (q : D.SinglePair j) {m : ℕ} (ta : D.Top m (D.mark q.i))
    (hm : ∀ M : J, D.ht M ≠ m) {m₀ : J} (ne : m₀ ≠ q.i) :
    let F₀ : Draw J A := fun x s => miss (D.mark q.i) x *
      D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s
    D.Readable (m+1) F₀ ∧ 1/16 ≤ D.mean (fun x s => miss (D.mark m₀) x * F₀ x s) ∧
      (∀ x s, F₀ x s ≤ 1) := by
  let F₀ : Draw J A := fun x s => miss (D.mark q.i) x *
    D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s
  have h0 := zero_unmarked (Z := Z) ta hm
  obtain ⟨S,hs,hlt,hit⟩ := hsup _ m h0 ta hm
  obtain ⟨rf,fee,one,cap⟩ := lower_fee_facts reg hh Z w hun q ta hm h0 true
  have ma : D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) = 1/2 := by
    change D.mean (fun x (_ : J → Bool) => miss (D.mark q.i) x) = 1/2
    rw [D.mean_ignore,D.miss_mean,D.fair_mark hh reg.complete]
    norm_num
  rw [ma] at one
  have me : D.mean F₀ = 1/4 := by
    let H : Draw J A := fun x s => lowerHigh q true (observe ![D.value q.i q.b] x) (s ∘ ![q.i])
    have hH : D.mean H = 1/4 := by unfold H; linarith only [one]
    change 8 * D.mean F₀ * D.mean H = 1/2 at fee
    rw [hH] at fee
    linarith only [fee]
  have bd (x : Mask A) (s : J → Bool) : F₀ x s ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (cap x s) (miss_bounds _ _).1).trans (by
      rw [mul_one]; exact (miss_bounds _ _).2)
  refine ⟨rf, ?_, bd⟩
  let G : Draw J A := fun x s =>
    miss (D.mark q.i) x - miss (D.mark m₀) x * miss (D.mark q.i) x +
      ∑ r ∈ S, D.outsideCharge q.i m₀ r x s
  have cost : D.mean G ≤ 3/8 := outside_mass reg hh ne S hs hlt
  have point (x : Mask A) (s : J → Bool) :
      F₀ x s ≤ miss (D.mark m₀) x * F₀ x s + (1/2) * G x s := by
    by_cases hk : x (D.mark m₀) = 0
    · by_cases hi : x (D.mark q.i) = 0 <;> simp [G,outsideCharge,miss,ind,hk,hi]
    by_cases hi : x (D.mark q.i) = 0
    · have eg : G x s = 1 + ∑ r ∈ S, D.singleCharge r.1 r.2 x s := by
        simp [G,outsideCharge,miss,ind,hi,hk]
      have mg : miss (D.mark m₀) x = 0 := by simp [miss,ind,hk]
      rw [eg,mg]
      have nn : ∀ r ∈ S, 0 ≤ D.singleCharge r.1 r.2 x s :=
        fun r _ => (D.single_range r.1 r.2 x s).1
      by_cases hp : 0 < w.zeroNeed q.i x s
      · obtain ⟨r,hr,h₁,h₂,h₃⟩ := hit x s hi hp
        have hitr : D.singleCharge r.1 r.2 x s = 1 := by
          simp [singleCharge,miss,ind,h₁,h₂,h₃]
        have low := single_le_sum nn hr
        linarith only [low,hitr,bd x s]
      · have zero : w.zeroNeed q.i x s = 0 :=
          le_antisymm (le_of_not_gt hp) (w.zeroRange q.i x s).1
        have μ := D.stageMean_nonneg q.i q.b true false (fun x s => (w.zeroRange q.i x s).1)
        obtain ⟨no,hp'⟩ := code_zero_empty h0
        have mb := w.zeroBudget q.i no hp' q.b true
        have lim : (1/2 - D.stageMean q.i q.b true false (w.zeroNeed q.i)) /
            (1 - D.stageMean q.i q.b true false (w.zeroNeed q.i)) ≤ 1/2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have mf : F₀ x s ≤ 1/2 := by
          unfold F₀ extendFee
          rw [stage_one reg hh (Z q.i) q.b true]
          simpa [miss,ind,hi,zero] using lim
        linarith only [mf,sum_nonneg nn]
    · simp [G,F₀,outsideCharge,miss,ind,hi,hk]
  have bound := D.mean_mono point
  rw [D.mean_add,D.mean_mul] at bound
  change 1/16 ≤ D.mean (fun x s => miss (D.mark m₀) x * F₀ x s)
  linarith only [bound,me,cost]


theorem pivot_plain_C (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (rowTop : D.Top (D.ht p.i) (row q))
    (lo : D.Below (D.ht p.i) (D.mark q.i)) (no : ¬D.Represented (D.mark q.i))
    (hα : (w.numbers j).α ≤ 336) (b C : Bool) : cSide w q b C := by
  have pi := p.earlier
  rw [pk] at pi
  have h0 : number (Z q.i).code = 0 := no_code no
  generalize ht : D.height (D.mark q.i) = T
  have ta := D.height_top reg (hh.nz q.i)
  rw [ht] at ta
  have lt := D.lower_top ta lo
  by_cases hm : ∃ M, D.ht M = T
  · obtain ⟨M,rfl⟩ := hm
    let Y : Draw J A := fun x _ => ind (x (D.mark M) = 0 ∧ x (D.value M true) = 0)
    have read : D.Readable (D.ht q.i) Y :=
      ((readable_mark M).mono (lt.trans pi).le).comp₂
        ((readable_value M true).mono (lt.trans pi)) (fun a c => ind (a=0 ∧ c=0))
    have lower : OffersPartner w q p true Y := by
      intro x s e _ _
      have he : ((Profile.single q).item x s).key = 55 := e
      obtain ⟨on,_,n⟩ := symbol_five.mp ((key55_iff q x s).mp he).1
      unfold panelExcess Profile.event
      rw [ind_oneP e,one_mul]
      refine le_min (ind_le_one _) (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 ?_)
      by_cases y : x (D.mark M) = 0 ∧ x (D.value M true) = 0
      · have f : x (D.mark q.i + D.value M true) = 0 := by rw [map_add,on,y.2,zero_add]
        exact (ind_le_one _).trans (src_lower_one reg hh Z w hw hfr q true ta h0 on n f y.1)
      exact (ind_zeroP y).le.trans (w.src_range _ _ _ _ _).1
    have high := partner_base_C reg hh Z w q hpc top p pk hp Y read (fun _ _ => rfl) lower b C
    have amount : 1/32 ≤ PartnerAmount q p true Y :=
      partner_extra_zero reg hh pk (D.mark_below M) (D.value_below M true)
    unfold cSide Totals.takeC
    linarith only [high,amount,hα]
  push Not at hm
  let Y := D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2)
  have rN := ha.readable q.i T h0 ta hm
  have read : D.Readable (D.ht p.i) Y :=
    (readable_extendFee q.i q.b true (1/2) rN (Readable.const (n := T + 1) (1:ℝ))).mono lt
  have blind (x : Mask A) (s : J → Bool) : Y x (flip p.i s) = Y x s :=
    read.2 _ _ _ (fun k hk => by simp [flip,(D.ht_ne hk).symm])
  obtain ⟨rf,mass,cap⟩ := pivot_outside reg hh Z w ha.readable ha.support q ta hm (D.ht_ne pi).symm
  have lower : OffersPartner w q p true Y := by
    intro x s e _ _
    have he : ((Profile.single q).item x s).key = 55 := e
    obtain ⟨on,v,n⟩ := symbol_five.mp ((key55_iff q x s).mp he).1
    unfold panelExcess Profile.event
    rw [ind_oneP e,one_mul]
    have bd : miss (D.mark q.i) x * Y x s ≤ 1 := cap x s
    rw [show miss (D.mark q.i) x = 1 by simp [miss,ind,on],one_mul] at bd
    exact le_min bd (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1
      (src_ge_fee_zero reg hh Z w hw q.b true (q.earlier.trans q.below) h0 on (by simp [v]) n))
  have amount : 1/32 ≤ PartnerAmount q p true Y := by
    let W : Draw J A := fun x s => miss (D.mark p.i) x * (miss (D.mark q.i) x * Y x s)
    have half : D.mean (fun x s => miss (row q) x * W x s) = D.mean W / 2 := by
      have earlier (s : J → Bool) : D.Earlier (D.ht p.i) (fun x => W x s) := by
        intro n hn x
        dsimp only [W]
        rw [D.earlier_miss (D.mark_lower p.i) n hn x,D.earlier_miss lo n hn x,read.1 n hn x s]
      rw [D.mean_swap,D.mean_swap]
      have hs (s : J → Bool) := D.fair_draw rowTop (D.bound p.i) (earlier s)
      simp only [hs,←sum_div]
      ring
    change 1/16 ≤ D.mean W at mass
    simp only [PartnerAmount,↓reduceIte]
    simp_rw [mul_left_comm (miss (D.mark q.i) _) (miss (D.mark p.i) _)]
    change 1/32 ≤ D.mean (fun x s => miss (row q) x * W x s)
    linarith only [half,mass]
  have high := partner_base_C reg hh Z w q hpc top p pk hp Y (read.mono pi.le) blind lower b C
  unfold cSide Totals.takeC
  linarith only [high,amount,hα]

end Reservations.Selection.System.Transfer
