import RecursiveTSP.Ordinary
import RecursiveTSP.Blocks
import RecursiveTSP.Decomposition

/-! The actual ordinary vertices and terminal counts in the residual graph. -/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) {U V : Shore n} {J K : Finset (Shore n)}

def Y := q.good \ q.exposed
def ordinary := q.Y.filter (fun U => q.loss U ≤ 0.013)
def short (J : Finset (Shore n)) : Prop :=
  3 ≤ J.card ∧ (J \ q.ordinary).card = 2 ∧
    ∀ A ∈ J \ q.ordinary, ∀ B ∈ J \ q.ordinary, B ∉ usable R.graph J A

variable (D : Decomposition R.graph q.survive)

def tr : ℕ := ∑ J ∈ D.blocks, ((J \ q.ordinary).card - 2)
def h : ℕ := (D.blocks.filter q.short).card

theorem ordinary_data (ho : U ∈ q.ordinary) :
    U ∈ q.Y ∧ cutSum x U - 2 ≤ 0.2 ∧ q.loss U ≤ 0.013 :=
  ⟨(mem_filter.mp ho).1,(q.unexposed_safe (mem_filter.mp ho).1).2.2.1,(mem_filter.mp ho).2⟩

theorem ordinary_neighbors (hJ : J ∈ D.blocks) (hu : U ∈ J) (ho : U ∈ q.ordinary) :
    q.neighbors U ⊆ J := by
  have hg := q.mem_good (mem_sdiff.mp (q.ordinary_data ho).1).1
  intro V hv
  exact D.absorb J hJ U hu hg.2.2.1 V (q.neighbors_mem hv).1 (q.neighbors_mem hv).2

theorem ordinary_unique (hJ : J ∈ D.blocks) (hK : K ∈ D.blocks)
    (hu : U ∈ J) (hv : U ∈ K) (ho : U ∈ q.ordinary) : J = K := by
  obtain ⟨_,⟨V,hV⟩,_⟩ := q.mem_good (mem_sdiff.mp (q.ordinary_data ho).1).1
  have hv' := mem_inter.mpr ⟨q.ordinary_neighbors D hJ hu ho hV,q.ordinary_neighbors D hK hv ho hV⟩
  by_contra hne
  exact (q.neighbors_mem hV).2.ne (card_le_one.mp (D.meet J hJ K hK hne)
    U (mem_inter.mpr ⟨hu,hv⟩) V hv')

end RecursiveTSP.Price.Grid.Region.Schedule
