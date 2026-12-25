import Reservations.PathBlocked

/-! # A local bound with one paid bypass per cyclic block -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

def oddAt (G : Edges n) := q.ordinary.filter fun U => Odd (crossings U G)

def due (G : Edges n) (J : Finset (Piece n)) : ℕ := (J ∩ q.oddAt G).card - 1

def award (H : Labels q.final.card) (J : Finset (Piece n)) :=
  if J ∈ q.cyclic then q.opportunities H J else 0

theorem oddAt_sub (G) : q.oddAt G ⊆ q.ordinary := filter_subset _ _

theorem blocked_count (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (G H) :
    (q.blocked H J G).card ≤ q.due G J + 1 := by
  have h : q.blocked H J G ⊆ J ∩ q.oddAt G := by
    intro U hu
    obtain ⟨hj,ho⟩ := mem_inter.mp (q.blocked_sub hx hq hj G H hu)
    exact mem_inter.mpr ⟨hj,mem_filter.mpr ⟨ho,Nat.not_even_iff_odd.mp (mem_filter.mp hu).2.1⟩⟩
  unfold due
  exact (card_le_card h).trans (by omega)

theorem credit_split {s t r P E u v : ℝ} {k b : ℕ} (hs : 0 ≤ s)
    (hk : k ≤ b + 1) (hc : P ≤ E + k*Incidence.paperPolicy.f) (hE : 0 ≤ E)
    (hu : 3*u + s*E ≤ 3*t) (hv : 0 < k → v + 0.462*s ≤ t)
    (hr : r ≤ u) (hr' : 0 < k → r ≤ v) :
    r + rate*s*P ≤ t + toll*s*b := by
  have f := mul_le_mul_of_nonneg_left hc (mul_nonneg rate_pos.le hs)
  have h := mul_le_mul_of_nonneg_right rate_toll (mul_nonneg hs (Nat.cast_nonneg (α := ℝ) k))
  have h0 := mul_nonneg hs hE
  by_cases hpos : 0 < k
  · have le : (k:ℝ) ≤ (b:ℝ)+1 := by exact_mod_cast hk
    have h1 := mul_le_mul_of_nonneg_left le (mul_nonneg toll_pos.le hs)
    have h2 := hv hpos
    have h3 := hr' hpos
    unfold rate toll at *
    linarith only [f,h,h1,hs,h2,hu,hr,h3,h0]
  have h' : k = 0 := by omega
  subst k
  rw [Nat.cast_zero,zero_mul,add_zero] at hc
  have f' := mul_le_mul_of_nonneg_left hc (mul_nonneg rate_pos.le hs)
  have he := mul_nonneg (mul_nonneg toll_pos.le hs) (Nat.cast_nonneg (α := ℝ) b)
  unfold rate at *
  linarith only [f',h0,hu,hr,he]

theorem two_offers (hx : x ∈ subtourLP n) (hq : q.Full)
    (tree : q.OnTree H J l) (hw : Tariff R w) (G : Edges n) :
    ∃ z : Kit n, q.BlockKit J G z ∧ Charge w c x z + rate*R.price*q.award H J ≤
      (∑ e ∈ H, w (l e)) + toll*R.price*q.due G J := by
  have hs : 0 ≤ R.price := (d.positive R.level).le
  rw [award]
  split
  next hj =>
    obtain ⟨a,ha,ca⟩ := q.enough_even hx hj tree hw G
    have other : ∃ b : Kit n, q.BlockKit J G b ∧
        (0 < (q.blocked H J G).card →
          Charge w c x b + 0.462*R.price ≤ ∑ e ∈ H, w (l e)) := by
      by_cases hpos : 0 < (q.blocked H J G).card
      · obtain ⟨U,hu⟩ := card_pos.mp hpos
        obtain ⟨_,hp,hU⟩ := mem_filter.mp hu
        obtain ⟨b,hb,cb⟩ := q.blocked_option hx hj tree hw hU (Nat.not_even_iff_odd.mp hp)
        exact ⟨b,hb,fun _ => cb⟩
      exact ⟨a,ha,fun h => absurd h hpos⟩
    obtain ⟨b,hb,cb⟩ := other
    have h := fun {r} => credit_split (r := r) hs (q.blocked_count hx hq hj G H)
      (q.block_credit hx hq hj G H) (q.eligible_nn H J G) ca cb
    rcases le_total (Charge w c x a) (Charge w c x b) with le|le
    · exact ⟨a,ha,h le_rfl (fun _ => le)⟩
    exact ⟨b,hb,h le (fun _ => le_rfl)⟩
  refine ⟨_,tree.plain G,?_⟩
  rw [charge_no_test,cost_copies,mul_zero,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg toll_pos.le hs) (Nat.cast_nonneg _))

end Reservations.Bands.Region.Schedule
