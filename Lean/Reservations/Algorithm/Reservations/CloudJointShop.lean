import Reservations.CloudJointChooser
import Reservations.SpokeAdvanceClassPurchase

/-! # A deterministic purchase for the new secondary classes

Finite input tables give the two members, the list of classes, available
links, link costs and the score of each eligible orientation. The proof
needs only the order of scores and costs, so integer ranks suffice. -/
namespace Reservations.Assembly.Discount.Cutoff.Quotient.Listing
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 175000
set_option maxRecDepth 8400
variable {n : ℕ} {β γ : Type*} [LinearOrder β] [LinearOrder γ]

structure Table (n : ℕ) (β γ : Type*) where
  U : Piece n
  V : Piece n
  mate : Label n
  pieces : Finset (Piece n)
  available : Piece n → Piece n → Finset (Label n)
  cost : Label n → β
  score : Piece n → Piece n → γ

structure Receipt (n : ℕ) where
  U : Piece n
  V : Piece n
  C : Piece n
  link : Label n
  swap : Label n
  extras : Finset (Label n)

namespace Table
variable (B : Table n β γ)

def offers := ({B.U,B.V} : Finset (Piece n)) ×ˢ
  B.pieces.filter (fun K => (B.available B.U K).Nonempty ∧ (B.available B.V K).Nonempty)

def best := winner (fun q => B.score q.1 q.2) index index_injective B.offers (B.U,∅)

def extra (K : Piece n) :=
  cheapest B.cost (B.available B.U K ∪ B.available B.V K) B.mate

def receipt : Receipt n :=
  let pick := B.best
  let X := pick.1
  let K := pick.2
  let Y := if X = B.U then B.V else B.U
  ⟨X,Y,K,cheapest B.cost (B.available Y K) B.mate,
    cheapest B.cost (B.available X K) B.mate,(B.pieces.erase K).image B.extra⟩

omit [LinearOrder β] [LinearOrder γ] in
theorem offer_count : B.offers.card ≤ 2*B.pieces.card := by
  rw [offers,card_product]
  exact Nat.mul_le_mul card_le_two (card_filter_le _ _)

end Table

attribute [local irreducible] winner cheapest
variable {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  (W : Realized L T) (G : Grouping L i)

noncomputable def table (cost : Label n → β) (score : Piece n → Piece n → γ) :
    Table n β γ := ⟨L.U i,L.V i,W.plan.a i,G.pieces,ports L i,cost,score⟩

theorem checked (cost : Label n → β) (score : Piece n → Piece n → γ)
    (valid : ∀ e f, cost e ≤ cost f → c e ≤ c f)
    (ranking : ∀ U C V D, score U C ≤ score V D → value x U C ≤ value x V D) :
    let r := (table W G cost score).receipt
    ∃ D : Slot L i, D.U = r.U ∧ D.V = r.V ∧ D.C = r.C ∧ D.mate = W.plan.a i ∧
      D.link = r.link ∧ D.swap = r.swap ∧ Purchase W G D r.extras := by
  classical
  let B := table W G cost score
  obtain ⟨C,mem,sub⟩ := G.primary
  obtain ⟨both,oldle⟩ := principal_ok W sub
  have live : (L.U i,C) ∈ B.offers := mem_product.mpr ⟨mem_insert_self ..,mem_filter.mpr ⟨mem,both⟩⟩
  have result : B.best ∈ B.offers ∧ ∀ q ∈ B.offers, score q.1 q.2 ≤ score B.best.1 B.best.2 :=
    winning (fun q : Piece n × Piece n => score q.1 q.2) index index_injective ⟨_,live⟩ (L.U i,∅)
  let X := B.best.1
  let K := B.best.2
  let Y := if X = L.U i then L.V i else L.U i
  obtain ⟨hx',key⟩ := mem_product.mp result.1
  obtain ⟨key,ok⟩ := mem_filter.mp key
  have ends : L.Ends i X Y := by
    by_cases same : X = L.U i
    · exact .inl ⟨same,ite_eq_left same⟩
    exact .inr ⟨mem_singleton.mp ((mem_insert.mp hx').resolve_left same),ite_eq_right same⟩
  have havePort {U : Piece n} (hu : U ∈ (L.step i).ends) : (ports L i U K).Nonempty := by
    rcases mem_insert.mp hu with rfl|p
    · exact ok.1
    obtain rfl := mem_singleton.mp p
    exact ok.2
  let p := cheapest cost (ports L i X K) (W.plan.a i)
  let b := cheapest cost (ports L i Y K) (W.plan.a i)
  obtain ⟨hp,pc⟩ := cheapest_spec cost (havePort ends.mem.1) (W.plan.a i)
  obtain ⟨hb,bc⟩ := cheapest_spec cost (havePort ends.mem.2) (W.plan.a i)
  have old : W.plan.a i ∈ betweenEdges X Y := by
    rcases ends with ⟨left,right⟩|⟨left,right⟩
    · rw [left,right];exact (Slot.original W i).pair
    rw [left,right,Bands.Region.swap_between]
    exact (Slot.original W i).pair
  let D : Slot L i := ⟨X,Y,K,ends,G.inside K key,W.plan.a i,b,p,old,(mem_inter.mp hb).1,
    (mem_inter.mp hp).1,(W.prices i).1.2,(mem_filter.mp (mem_inter.mp hb).2).2⟩
  have best : Best W G D := by
    refine ⟨key,rfl,hp,hb,fun e h => valid _ _ (pc e h),fun e h => valid _ _ (bc e h),?_,?_⟩
    · intro R hR elig U hu
      exact ranking U R X K (result.2 (U,R) (mem_product.mpr ⟨hu,mem_filter.mpr ⟨hR,elig⟩⟩))
    exact oldle.trans (ranking (L.U i) C X K (result.2 _ live))
  have side (C) (hc : C ∈ sides G D) :
      B.extra C ∈ links L i C ∧ ∀ f ∈ links L i C, c (B.extra C) ≤ c f := by
    obtain ⟨hit,low⟩ := cheapest_spec cost (G.touches C (mem_of_mem_erase hc)) (W.plan.a i)
    exact ⟨hit,fun e he => valid _ _ (low e he)⟩
  have inj : Set.InjOn B.extra (sides G D) := by
    intro C hC E hE eq
    exact G.separate C (mem_of_mem_erase hC) E (mem_of_mem_erase hE) _ (side C hC).1
      (eq.symm ▸ (side E hE).1)
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,best,?_,?_,card_image_iff.mpr inj⟩
  · intro e he
    obtain ⟨C,hC,rfl⟩ := mem_image.mp he
    exact ⟨C,hC,(side C hC).1⟩
  exact fun C hC => ⟨B.extra C,mem_image_of_mem B.extra hC,side _ hC⟩

end Reservations.Assembly.Discount.Cutoff.Quotient.Listing
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.Listing.checked
