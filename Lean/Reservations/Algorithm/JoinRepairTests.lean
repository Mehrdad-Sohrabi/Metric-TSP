import JoinRepair

/-!
# Building surcharges directly from odd shores and allowed labels

A test has three fields. They are the replacement pair, the list of
vertices on the shore, and the list of allowed undirected labels.
The program builds all forbidden sets itself.
-/

namespace Reservations.Price
open MetricTSP Finset Turing Turing.MultiTapeTM
open RecursiveTSP.Pricing hiding Edges

abbrev Source := Prim.Pair × List ℕ × Edges
abbrev Job := MatrixInput × Edges × List Source

def denied (t : Source) (e : Prim.Pair) : Bool :=
  (t.2.1.contains e.1 != t.2.1.contains e.2) && !(uses t.2.2 e)

def assemble (n : ℕ) (t : Source) : Test :=
  (t.1,(Prim.pairs n).filter (denied t))

def run (p : Job) : List ℕ :=
  solve (p.1,p.2.1,p.2.2.map (assemble (Prim.cities (normalize p.1))))

abbrev sourceEnc := encPair pairEnc (encPair natEncoding edgesEncoding)
abbrev jobEnc := encPair matrixEncoding (encPair edgesEncoding (encList sourceEnc))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encList encPair

theorem denied_poly :
    ComputableInPolyTime (fun p : Source × Prim.Pair => denied p.1 p.2)
      (encPair sourceEnc pairEnc) encBool := by
  have hu := (fst sourceEnc pairEnc).snd'.fst'
  have hs := (fst sourceEnc pairEnc).snd'.snd'
  have he := snd sourceEnc pairEnc
  have ha := contains hu he.fst'
  have hb := contains hu he.snd'
  exact bool_and' (ha.bne hb) (bool_not.comp (uses_poly.comp (hs.prod he)))

theorem assemble_poly :
    ComputableInPolyTime (fun p : ℕ × Source => assemble p.1 p.2)
      (encPair encUnary sourceEnc) testEnc := by
  have hn := fst encUnary sourceEnc
  have ht := snd encUnary sourceEnc
  exact ht.fst'.prod (filterWith denied_poly ht (Prim.pairs_poly.comp hn))

attribute [local irreducible] assemble solve

theorem run_poly : ComputableInPolyTime run jobEnc natEncoding := by
  have hp := fst matrixEncoding (encPair edgesEncoding (encList sourceEnc))
  have hs := snd matrixEncoding (encPair edgesEncoding (encList sourceEnc))
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp)
  have ht := mapWith assemble_poly hn hs.snd'
  exact (solve_poly.comp (hp.prod (hs.fst'.prod ht))).of_enc_eq fun p => by
    simp only [Function.comp_apply,run]

end

variable {n m : ℕ}

structure TestsAt (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  shore : Fin m → List ℕ
  allowed : Fin m → Edges

def TestsAt.source (a : TestsAt n m) (i : Fin m) : Source :=
  (((a.left i).val,(a.right i).val),a.shore i,a.allowed i)

def TestsAt.raw (a : TestsAt n m) := List.ofFn a.source

def TestsAt.rules (a : TestsAt n m) : Rules n m :=
  ⟨a.left,a.right,fun i => (assemble n (a.source i)).2⟩

def TestsAt.U (a : TestsAt n m) (i : Fin m) := Join.terminals n (a.shore i)

def TestsAt.S (a : TestsAt n m) (i : Fin m) : Prim.Links n :=
  univ.filter (fun e => Sym2.map Fin.val e ∈ (a.allowed i).map Join.label)

lemma TestsAt.assemble_raw (a : TestsAt n m) : a.raw.map (assemble n) = a.rules.raw := by
  rw [TestsAt.raw,List.map_ofFn]
  rfl

lemma TestsAt.run_input (a : TestsAt n m) (d : Prices n) (es : Edges) :
    run (input d,es,a.raw) = solve (input d,es,a.rules.raw) := by
  dsimp only [run]
  rw [normalize_input,Prim.cities_correct,a.assemble_raw]

lemma uses_false_iff (bad : Edges) (e : Prim.Pair) :
    uses bad e = false ↔ Join.label e ∉ bad.map Join.label :=
  Bool.eq_false_iff.trans (uses_iff bad e).not

lemma denied_symm (t : Source) (i j : ℕ) :
    denied t (i,j) = true ↔ denied t (j,i) = true := by
  simp only [denied,Bool.and_eq_true,Bool.not_eq_true',uses_false_iff,
    Join.label,bne_iff_ne]
  rw [Sym2.eq_swap,ne_comm]

lemma TestsAt.mem_bad (a : TestsAt n m) (i : Fin m) (u v : Fin n) :
    s(u,v) ∈ a.rules.B i ↔ denied (a.source i) (u.val,v.val) = true := by
  rw [Rules.B,mem_filter,and_iff_right (mem_univ _),List.mem_map]
  change (∃ p ∈ (Prim.pairs n).filter (denied (a.source i)),
    Join.label p = s(u.val,v.val)) ↔ _
  constructor
  · rintro ⟨⟨b,c⟩,hp,he⟩
    have hd := (List.mem_filter.mp hp).2
    change s(b,c) = s(u.val,v.val) at he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂] at hd
      exact hd
    · rw [h₁,h₂] at hd
      exact (denied_symm ..).mp hd
  · intro h
    refine ⟨(u.val,v.val), List.mem_filter.mpr ⟨?_,h⟩,rfl⟩
    exact List.mem_flatMap.mpr ⟨u.val,List.mem_range.mpr u.isLt,List.mem_map.mpr
      ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩⟩

lemma TestsAt.bad_exact (a : TestsAt n m) (i : Fin m) :
    a.rules.B i = TSPGap.cutEdges (a.U i) \ a.S i := by
  rw [Near.cuts_agree]
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [a.mem_bad,mem_sdiff,mem_cut,mem_completeEdges_mk]
    simp only [TestsAt.source,denied,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
      uses_false_iff,Join.label,TestsAt.U,Join.terminals,TestsAt.S,
      mem_filter,mem_univ,true_and,Sym2.map_mk]
    by_cases h : u = v
    · subst v
      simp
    by_cases hu : u.val ∈ a.shore i <;> by_cases hv : v.val ∈ a.shore i <;> simp [h,hu,hv]

end Reservations.Price
