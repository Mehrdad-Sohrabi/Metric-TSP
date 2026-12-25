import CloudBlockRetail
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! From the finite list of alternatives to the exact bid inequality.
The proof uses the two comparison families even when the maximizing
tree and the maximizing pendant yield different prices. -/
noncomputable section
namespace Reservations.Paper.Basis.Retail
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Route SimpleGraph Paths.Graphic Paths.Search Paper.Cable
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {u : Quote} {s t : List Quote} {z : ℝ}

def Pays (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (J : Finset (Piece n)) (z : ℝ) (rows : List Quote) : Prop :=
  ∃ w ∈ rows, R.price*P.bestOffer A G J + z ≤ budget P J - (w.2:ℝ)

structure Window (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (J : Finset (Piece n)) (z : ℝ) (u : Quote) (s t : List Quote) : Prop where
  base : Standard P A G J u
  trees : Extra P A G J s
  forks : Extra P A G J t
  cash : 0 < P.cash A G J → Pays P A G J (P.cash A G J) s
  pendant : P.forkBid A G J z → Pays P A G J z t

theorem Window.win (h : Window P A G J z u s t) :
    let v := buy (u :: (s ++ t))
    ∃ D : P.Alternative A G J, Codes D.kit v.1 ∧ R.price*P.improved A G J ≤ D.earned ∧
      R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends +
        P.extraBid A G J z ≤ D.earned := by
  let b := u :: (s ++ t)
  let v := buy b
  have hb : b ≠ [] := List.cons_ne_nil _ _
  obtain ⟨mem,low⟩ := purchase hb
  obtain ⟨D,hd,first,second,quiet⟩ := h.base.exists_choice
  have other := h.trees.add h.forks
  have exists_best : ∃ E : P.Alternative A G J, Filed E v ∧ E.ends = D.ends := by
    rcases List.mem_cons.mp mem with eq|hm
    · exact ⟨D,show Filed D (buy b) from eq.symm ▸ hd,rfl⟩
    obtain ⟨E,he,none⟩ := other.valid _ hm
    exact ⟨E,he,none.trans (quiet (other.quiet _ hm)).symm⟩
  obtain ⟨E,he,same⟩ := exists_best
  have dom := he.dominates hd (low u List.mem_cons_self)
  refine ⟨E,he.codes,first.trans dom,?_⟩
  have by_row (k : ℝ) {w : Quote} (hw : w ∈ s ++ t)
      (pay : R.price*P.bestOffer A G J + k ≤ budget P J - (w.2:ℝ)) :
      R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*E.ends + k ≤ E.earned := by
    rw [same,quiet (other.quiet w hw),mul_zero,add_zero,he.earned]
    exact pay.trans (sub_le_sub_left (by exact_mod_cast low w (List.mem_cons_of_mem _ hw)) _)
  have tree : R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*E.ends +
      P.cash A G J ≤ E.earned := by
    rcases lt_or_ge 0 (P.cash A G J) with pos|hzero
    · obtain ⟨w,hw,hp⟩ := h.cash pos
      exact by_row _ (List.mem_append_left _ hw) hp
    rw [same]
    exact (add_le_of_nonpos_right hzero).trans (second.trans dom)
  rw [PriceRun.extraBid]
  split
  next ok =>
    rcases ok with paid|fork
    · rwa [max_eq_left paid]
    obtain ⟨w,hw,hp⟩ := h.pendant fork
    rw [add_max]
    exact max_le tree (by_row _ (List.mem_append_right _ hw) hp)
  exact tree

end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.Window.win
