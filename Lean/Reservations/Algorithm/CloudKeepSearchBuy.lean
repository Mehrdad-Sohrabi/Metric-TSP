import CloudKeepSearch

/-! # Choosing actual minimizing labels before admitting any funded orientation -/
noncomputable section
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Paths.Search Paths.Polygon.Problem Bands Region.Schedule SimpleGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8800

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {A B : q.BlockTrees} {S : q.PriceSeed}
    {Y : Labels q.final.card} {e : Label q.final.card} {l : Label q.final.card → Label n}

def target (S : q.PriceSeed) (e : Label q.final.card) :=
  if e ∈ q.prescribedPool then S.book.premium else
    if S.book.rate q.largeBridges paperStop e < paperStop then S.book.raw e else c

def Bought (Y : Labels q.final.card) (S : q.PriceSeed) (l : Label q.final.card → Label n) :=
  ∀ e ∈ Y, l e ∈ labels q.U e ∧ ∀ b ∈ labels q.U e, target S e (l e) ≤ target S e b

theorem fixed_price (eq : B.fixed = Y ∩ q.heavyEdges) (he : e ∈ Y) :
    S.book.rate B.prescribed paperStop e = S.book.rate q.prescribedPool paperStop e := by
  simp only [Book.rate,BlockTrees.prescribed,eq,prescribedPool,mem_union,mem_inter,he,true_and]

theorem bought (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : Result Y A S.book) (eq : B.fixed = Y ∩ q.heavyEdges) (pick : Bought Y S l) :
    q.Purchases S.book B.prescribed Y paperStop l S.tracking := by
  have hsub := keeps h eq
  have hp : 0 < R.price := d.positive _
  have price (b : Label n) :
      c b + R.price*S.tracking b = R.price*(1+S.book.premium b) := by
    rw [← q.label_price S.chords S.tracking S.nonneg b,add_assoc];rfl
  have minP (e) (he : e ∈ B.prescribed) :
      ∀ b ∈ labels q.U e, S.book.premium (l e) ≤ S.book.premium b := by
    have hm := (pick e (hsub he)).2
    rwa [target,ite_eq_left (B.prescribed_supported he)] at hm
  have light (e) (he : e ∈ Y \ B.prescribed) :
      e ∉ q.prescribedPool ∧
        S.book.rate B.prescribed paperStop e = S.book.rate q.largeBridges paperStop e := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp he
    have nb : e ∉ q.largeBridges := fun u => hn (mem_union_right _ u)
    have ng : e ∉ q.heavyEdges := fun u => hn (mem_union_left _ (eq.symm ▸ mem_inter.mpr ⟨hy,u⟩))
    exact ⟨fun u => (mem_union.mp u).elim ng nb,by
      rw [Book.rate,Book.rate,ite_eq_right hn,ite_eq_right nb]⟩
  have stop (e) (he : e ∈ Y \ B.prescribed)
      (hs : paperStop ≤ S.book.rate B.prescribed paperStop e) : c (l e) < R.price*μ := by
    have hm := (pick e (mem_sdiff.mp he).1).2
    obtain ⟨b,hb,lt⟩ := q.label_upper (h.tree.sub (mem_sdiff.mp he).1)
    rw [(light e he).2] at hs
    rw [target,ite_eq_right (light e he).1,ite_eq_right hs.not_gt] at hm
    exact (hm b hb).trans_lt lt
  refine ⟨fun e he => (pick e he).1,minP,stop,?_,?_⟩
  · intro e he
    obtain ⟨b,hb,hmin,hc⟩ := S.book.prescribed hx (h.tree.sub (hsub he))
      (q.prescribed_bound hx hq _ (B.prescribed_supported he))
    have eqp := le_antisymm (minP e he b hb) (hmin _ (pick e (hsub he)).1)
    rw [trackedCost,ite_eq_left (Or.inl he),price,add_assoc 1 (S.book.available x e)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply add_le_add le_rfl
    unfold Book.correction
    rw [eqp]
    exact hc
  intro e he
  rcases lt_or_ge (S.book.rate B.prescribed paperStop e) paperStop with lt|hs
  · obtain ⟨b,hb,hb'⟩ := S.book.rate_attained B.prescribed paperStop (mem_sdiff.mp he).2 lt
    have hm := (pick e (mem_sdiff.mp he).1).2
    have llt := lt
    rw [(light e he).2] at llt
    rw [target,ite_eq_right (light e he).1,ite_eq_left llt] at hm
    have raw := hm b hb
    rw [← hb'] at raw
    rw [trackedCost,ite_eq_left (Or.inr lt),price,
      add_assoc 1 (S.book.rate B.prescribed paperStop e)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply add_le_add le_rfl
    have hcap := (S.book.range e (h.tree.sub (mem_sdiff.mp he).1) (l e)
      (pick e (mem_sdiff.mp he).1).1).2.1
    unfold Book.premium
    by_cases chord : e ∈ S.book.chord
    · rw [ite_eq_left (And.intro chord lt)]
      rw [Book.raw,ite_eq_left chord] at raw
      linarith only [raw,mul_le_mul_of_nonneg_left hcap eta_nn]
    rw [ite_eq_right (fun u => chord u.1),add_zero]
    rwa [Book.raw,ite_eq_right chord] at raw
  rw [trackedCost,ite_eq_right (not_or.mpr ⟨(mem_sdiff.mp he).2,hs.not_gt⟩),add_zero,
    ite_eq_right (fun ho => hs.not_gt ho.2),add_zero]
  refine (stop e he hs).le.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  rw [Region.Schedule.mu_eq]
  exact add_le_add le_rfl (paper_stop_le.trans hs)

theorem read_search (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.Priority)
    (h : Result Y A S.book) (pick : Bought Y S l) :
    ∃ B : q.BlockTrees, ∃ P : PriceRun S B, P.tree = Y ∧ P.labels = l ∧
      P.Bound ∧ (∀ J ∈ q.blocks.blocks, B.locked J = A.locked J) ∧
        B.fixed = Y ∩ q.heavyEdges := by
  obtain ⟨B,ord,lock,eq⟩ := first_scan h hx hq ha
  have hs := rho_nn.trans paper_stop_le
  obtain ⟨g⟩ := exists_prices q.F_sub hs
    (fun _ he => S.book.rate_range B.prescribed paperStop hs he)
  let P : PriceRun S B := ⟨Y,l,g,ord,second_scan h eq,keeps h eq,bought hx hq h eq pick⟩
  exact ⟨B,P,rfl,rfl,guarantee hx hq P,lock,eq⟩

end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.read_search
