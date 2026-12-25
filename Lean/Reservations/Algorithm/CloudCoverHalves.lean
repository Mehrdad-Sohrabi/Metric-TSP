import Reservations.Parity
import TSPGap.OJoin

/-! Reduce an arbitrary signed join instance to a simple graph by
subdividing each distinct occurrence once. Each new vertex names
exactly one occurrence, even for parallel edges. -/
noncomputable section
namespace Reservations.Paper.SignedJoin
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

structure Layout {V E : Type} (G : MGraph V E) (n k : ℕ) where
  box : V ≃ Fin n
  pos : E ≃ Fin k
  src : E → V
  dst : E → V
  ends : ∀ e, G.ends e = s(src e,dst e)

namespace Layout
variable {V E : Type} {G : MGraph V E} {n k : ℕ} (A : Layout G n k)

def node (v : V) : Fin (n+k) := Fin.castAdd k (A.box v)
def mid (e : E) : Fin (n+k) := Fin.natAdd n (A.pos e)
def tip (e : E) (b : Bool) := if b then A.dst e else A.src e
def arm (b : Bool) (e : E) := s(A.node (A.tip e b), A.mid e)

theorem node_inj : Function.Injective A.node :=
  fun _ _ h => A.box.injective (Fin.ext (congrArg (@Fin.val (n+k)) h))

theorem mid_inj : Function.Injective A.mid :=
  fun _ _ h => A.pos.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

theorem separate (v : V) (e : E) : A.node v ≠ A.mid e := by
  intro eq
  have hh : (A.box v).val = n + (A.pos e).val := congrArg Fin.val eq
  have := (A.box v).isLt
  omega

theorem split (e : E) : A.src e ≠ A.dst e := by
  intro h
  exact G.loopless e (by rw [A.ends,h];simp)

theorem unique {e f : E} {b d : Bool} (h : A.arm b e = A.arm d f) : e = f ∧ b = d := by
  rcases Sym2.eq_iff.mp h with ⟨l,r⟩|⟨l,_⟩
  · have eq := A.mid_inj r
    subst f
    have ht := A.node_inj l
    cases b <;> cases d <;> simp [tip, A.split e,(A.split e).symm] at ht ⊢
  exact (A.separate _ _ l).elim

theorem arm_inj (b : Bool) : Function.Injective (A.arm b) :=
  fun _ _ h => (A.unique h).1

theorem arm_proper (b : Bool) (e : E) : ¬(A.arm b e).IsDiag :=
  mt Sym2.mk_isDiag_iff.mp (A.separate _ _)

theorem disjoint (S T : Finset E) :
    Disjoint (S.image (A.arm false)) (T.image (A.arm true)) := by
  rw [Finset.disjoint_left]
  intro z h₁ h₂
  obtain ⟨e,_,rfl⟩ := mem_image.mp h₁
  obtain ⟨f,_,h⟩ := mem_image.mp h₂
  exact (by decide : true ≠ false) (A.unique h).2

def halves (S T : Finset E) :=
  S.image (A.arm false) ∪ T.image (A.arm true)

def lift (S : Finset E) := A.halves S S

theorem loopless (S T : Finset E) : ∀ h ∈ A.halves S T, ¬h.IsDiag := by
  intro h hh
  rcases mem_union.mp hh with hl|hr
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hl
    exact A.arm_proper _ _
  obtain ⟨e,_,rfl⟩ := mem_image.mp hr
  exact A.arm_proper _ _

theorem mem_halves_left (S T : Finset E) (e : E) : A.arm false e ∈ A.halves S T ↔ e ∈ S := by
  constructor
  · intro h
    rcases mem_union.mp h with hl|hr
    · obtain ⟨f,hf,eq⟩ := mem_image.mp hl
      exact (A.arm_inj false eq) ▸ hf
    obtain ⟨f,_,eq⟩ := mem_image.mp hr
    exact ((by decide : true ≠ false) (A.unique eq).2).elim
  exact fun h => mem_union.mpr (.inl (mem_image_of_mem _ h))

theorem sum_halves {X : Type} [AddCommMonoid X]
    (S T : Finset E) (f : Sym2 (Fin (n+k)) → X) :
    (∑ h ∈ A.halves S T, f h) =
      (∑ e ∈ S, f (A.arm false e)) + ∑ e ∈ T, f (A.arm true e) := by
  rw [halves,sum_union (A.disjoint S T),sum_image (A.arm_inj _).injOn,
    sum_image (A.arm_inj _).injOn]

end Layout
end Reservations.Paper.SignedJoin
#print axioms Reservations.Paper.SignedJoin.Layout.sum_halves
