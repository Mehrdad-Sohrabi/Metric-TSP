import CloudJointMarket
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Interpreting the quotient shop's prices and masks -/
namespace Reservations.Paper.Cable.Market
open Assembly.Discount.Cutoff.Quotient.Listing
open Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic TSPGap
set_option maxHeartbeats 220000
set_option maxRecDepth 8100
attribute [local irreducible] winner best cheapest

variable {n : ℕ} {T : Table n ℚ ℚ} {U V K : Piece n} {B : Book}
    {r : Line} {p q : Offer} {l : List (Piece n)} {encode : Piece n → Line}

def LabelCost (cost : Label n → ℚ) (e : Label n) (r : Quote) :=
  r.1 = cost e ∧ Names e r.2

structure Bids (T : Table n ℚ ℚ) (U K : Piece n) (p : Offer) : Prop where
  mask : p.1 = bits U
  score : p.2.1 = T.score U K
  labels : Represents (LabelCost T.cost) (T.available U K) p.2.2

structure Two (T : Table n ℚ ℚ) (U V K : Piece n) (r : Line) : Prop where
  mask : r.1 = bits K
  first : Bids T U K r.2.1
  second : Bids T V K r.2.2

structure Catalog (T : Table n ℚ ℚ) (l : List (Piece n)) (encode : Piece n → Line)
    (B : Book) : Prop where
  exactList : (l : Multiset (Piece n)) = T.pieces.val
  listed : B = l.map encode
  line : ∀ K ∈ T.pieces, Two T T.U T.V K (encode K)

def Design (T : Table n ℚ ℚ) (q : Piece n × Piece n) (r : Line) : Prop :=
  Two T q.1 (if q.1 = T.U then T.V else T.U) q.2 r

theorem Represents.append {α β : Type} [DecidableEq α] {R : α → β → Prop}
    {S T : Finset α} {L M : List β} (p : Represents R S L) (q : Represents R T M) :
    Represents R (S ∪ T) (L ++ M) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · obtain ⟨a,ha,eq⟩ := p.valid r h
      exact ⟨a,mem_union_left _ ha,eq⟩
    obtain ⟨a,ha,eq⟩ := q.valid r h
    exact ⟨a,mem_union_right _ ha,eq⟩
  intro a ha
  rcases mem_union.mp ha with h|h
  · obtain ⟨r,hr,eq⟩ := p.complete a h
    exact ⟨r,List.mem_append.mpr (.inl hr),eq⟩
  obtain ⟨r,hr,eq⟩ := q.complete a h
  exact ⟨r,List.mem_append.mpr (.inr hr),eq⟩

theorem low_spec {S : Labels n} {Q : Quotes} {cost : Label n → ℚ}
    (quotes : Represents (LabelCost cost) S Q) (ne : S.Nonempty) (d : Label n) :
    Names (cheapest cost S d) (low Q) := by
  have cmp : ∀ x p y q, LabelCost cost x p → LabelCost cost y q →
      (cheaper (p,q) = true ↔ toLex (OrderDual.toDual (cost x),Scan.number x) <
        toLex (OrderDual.toDual (cost y),Scan.number y)) := by
    rintro x p y q ⟨hp,u,v,rfl,eq⟩ ⟨hq,s,t,rfl,eq'⟩
    simp only [cheaper,eq,eq',hp,hq,tie_eq,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,Prod.Lex.lt_iff,ofLex_toLex]
    rfl
  rw [cheapest,low]
  exact (best_spec quotes ne Scan.number_inj cmp d (0,0,0)).2

theorem Bids.active (b : Bids T U K p) :
    (!p.2.2.isEmpty) = true ↔ (T.available U K).Nonempty := by
  rw [Bool.not_eq_true',←Bool.not_eq_true,List.isEmpty_iff]
  constructor
  · intro ne
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨a,ha,_⟩ := b.labels.valid _ hr
    exact ⟨a,ha⟩
  rintro ⟨a,ha⟩ eq
  obtain ⟨r,hr,_⟩ := b.labels.complete _ ha
  simp [eq] at hr

theorem Two.eligible_iff (p : Two T U V K r) :
    eligible r = true ↔ (T.available U K).Nonempty ∧ (T.available V K).Nonempty := by
  rw [eligible,Bool.and_eq_true,p.first.active,p.second.active]

theorem Catalog.mem (h : Catalog T l encode B) (K : Piece n) : K ∈ l ↔ K ∈ T.pieces := by
  rw [←Multiset.mem_coe,h.exactList,mem_val]

theorem Catalog.offers (h : Catalog T l encode B) :
    Represents (Design T) T.offers (menu B) := by
  rw [menu,h.listed]
  have dir (K) (hK : K ∈ T.pieces) : Design T (T.U,K) (encode K) := by
    simpa [Design] using h.line K hK
  have rev (K) (hK : K ∈ T.pieces) :
      Design T (T.V,K) ((encode K).1,(encode K).2.2,(encode K).2.1) := by
    have same : (if T.V = T.U then T.V else T.U) = T.U := by split; assumption; rfl
    exact ⟨(h.line K hK).mask,(h.line K hK).second,by simpa only [same] using (h.line K hK).first⟩
  constructor
  · intro r hr
    obtain ⟨z,hz,eq⟩ := List.mem_flatMap.mp hr
    obtain ⟨hz,ok⟩ := List.mem_filter.mp hz
    obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hz
    have key := (h.mem _).mp hK
    have on : K ∈ T.pieces.filter (fun K => (T.available T.U K).Nonempty ∧
        (T.available T.V K).Nonempty) := mem_filter.mpr ⟨key,(h.line K key).eligible_iff.mp ok⟩
    rcases List.mem_cons.mp eq with rfl|eq
    · exact ⟨(T.U,K),mem_product.mpr ⟨mem_insert_self ..,on⟩,dir K key⟩
    cases List.mem_singleton.mp eq
    exact ⟨(T.V,K),mem_product.mpr ⟨mem_insert_of_mem (mem_singleton_self _),on⟩,rev K key⟩
  rintro ⟨X,K⟩ hx
  obtain ⟨one,two⟩ := mem_product.mp hx
  obtain ⟨key,both⟩ := mem_filter.mp two
  have hit : encode K ∈ (l.map encode).filter eligible := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨K,(h.mem _).mpr key,rfl⟩,(h.line K key).eligible_iff.mpr both⟩
  change X ∈ ({T.U,T.V} : Finset (Piece n)) at one
  rcases mem_insert.mp one with rfl|one
  · exact ⟨_,List.mem_flatMap.mpr ⟨_,hit,List.mem_cons_self ..⟩,dir K key⟩
  cases mem_singleton.mp one
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hit,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,
    rev K key⟩

theorem wins_spec (x : Piece n × Piece n) (p : Line) (y : Piece n × Piece n)
    (q : Line) (xp : Design T x p) (yq : Design T y q) :
    wins (p,q) = true ↔
      toLex (T.score x.1 x.2,index x) < toLex (T.score y.1 y.2,index y) := by
  unfold Design at xp yq
  simp only [wins,higher,xp.mask,yq.mask,xp.first.mask,yq.first.mask,
    xp.first.score,yq.first.score,index,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',←Bool.not_eq_true,decide_eq_true_eq,not_le,
    Prod.Lex.lt_iff,ofLex_toLex]

theorem Catalog.pick_spec (h : Catalog T l encode B) (live : T.offers.Nonempty) :
    Design T T.best (pick B) := by
  rw [Table.best,pick]
  exact best_spec h.offers live index_injective (value:=fun q : Piece n × Piece n => T.score q.1 q.2)
    (better:=wins) (wins_spec (T:=T)) (T.U,∅) ([],([],0,[]),([],0,[]))

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.Catalog.pick_spec
