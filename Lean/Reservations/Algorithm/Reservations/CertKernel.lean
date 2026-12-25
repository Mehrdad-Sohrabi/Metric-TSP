/-!
# The kernel checker for the dense test (Draft lines 1371–1423), frozen definitions

Nat-only re-implementation of the draft's certificate (`ext_panels.py` / `panels.cpp`), designed so
that every chunk of the computation is a closed statement `lawOK E n iu = true` proved by
`decide +kernel` against these definitions. Nothing here is a proof; the soundness lemmas
(`CopoSquare`, `MultiAffine` and later files) are about exactly these functions.

Units: `U = 100` (parameters `d, w, s` in hundredths), `S = 10⁸` (matrix entries, prices and
probabilities in units of `10⁻⁸`).

* `M`: the 36 upper-triangular entries `(i ≤ j)` of a symmetric 8×8 matrix in the draft's order
  `ix(i,j) = i(15−i)/2 + j`; `SM`: a signed matrix as a pair `P − N`; `EM`: law-averaged entry
  matrices of the 8 outcomes of trials 1–3 (`e d y v`, `d = 1` meaning trial 1 failed);
  `T5`, `TB`: one charge table (count `j = 0..4` of the remaining trials, tail for `N ≥ 5`) at
  the tabulated mean floor `low`; `P5`: probability bounds `hⱼ ≥ S·P(Y = j) ≥ lⱼ`.
* `copo`: successive square completion (8 unrolled pivots `piv0..piv7`, `updE`), rounding every
  Schur update down (`CopoSquare.copos_step`).
* `rnd1`, `rnd`: `⌊(pos − neg)/div⌋ − e₂` as a signed entry; `ctrls` (structure `Ctrl`): the 45
  Bernstein controls of degrees `(2,4,2)` in `(d, t, a)` of one `(d, w)` box from the 2⁸
  binary-argument vertex sums (`MultiAffine`), organised as small convolutions; `trial`: `copo`
  on each control.
* `meanK`, `emK`: the law means `⌈(S·tail + Σⱼ (eⱼ − tail)·(hⱼ | lⱼ))/S⌉` (probability endpoint by the
  sign of the difference), shifted by `k`; `pick`: the table at the largest `low ≤` mean floor.
* `Hf`: the price `⌈(hN − hB·(p − 300)₊)/hD⌉` (exact `up` of `(1−r)(1 − (β + 0.16(p−3)₊)b) + W`).
* `blk`: box splitting to depth 16 (longer side, minimal box `1×1`); `pieces`: the `w`-pieces;
  `bpts`: breakpoints `0, 1−v, 1, 2−v, end`; `kloop`: all `k` with `1 + k + s ≤ pmax`.
* `probsB`, `probsP`, `probs`: the draft's binomial (`n ≥ 1`) and Poisson (`n = 0`, alternating
  Taylor sums of degrees 24 and 23) enclosures, computed in the kernel.
* `lawOK E n iu`: every chamber of the law node `(n, s = iu/100)` at endpoint data `E` passes.
  All fuel is fail-safe (`false` when exhausted).
* `Spec`, `specs`: the 21 nonmixed endpoints `(b, T, W, cap, β)` (rationals as `num/den`) with the
  flat/ramp split: `ramp = true` (the two ramp endpoints `b = .20, .34`, `T = b/2`) are certified
  with `d₂` weakened to `1/2` (`Compose.CertAt`); all others (`ramp = false`, including the three
  `T = 0` endpoints) with the exact `d₂ = (1 − r²)/2` (`Compose.CertAtExact`, `HtestFlat`).
  The tables of `Endpoint` data are generated with that flag.
-/

namespace Reservations.Exterior.CertKernel

set_option maxRecDepth 100000

structure M where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 : Nat)
def lin1 (c0 : Nat) (x0 : M) : M := ⟨(Nat.mul c0 x0.a0), (Nat.mul c0 x0.a1), (Nat.mul c0 x0.a2), (Nat.mul c0 x0.a3), (Nat.mul c0 x0.a4), (Nat.mul c0 x0.a5), (Nat.mul c0 x0.a6), (Nat.mul c0 x0.a7), (Nat.mul c0 x0.a8), (Nat.mul c0 x0.a9), (Nat.mul c0 x0.a10), (Nat.mul c0 x0.a11), (Nat.mul c0 x0.a12), (Nat.mul c0 x0.a13), (Nat.mul c0 x0.a14), (Nat.mul c0 x0.a15), (Nat.mul c0 x0.a16), (Nat.mul c0 x0.a17), (Nat.mul c0 x0.a18), (Nat.mul c0 x0.a19), (Nat.mul c0 x0.a20), (Nat.mul c0 x0.a21), (Nat.mul c0 x0.a22), (Nat.mul c0 x0.a23), (Nat.mul c0 x0.a24), (Nat.mul c0 x0.a25), (Nat.mul c0 x0.a26), (Nat.mul c0 x0.a27), (Nat.mul c0 x0.a28), (Nat.mul c0 x0.a29), (Nat.mul c0 x0.a30), (Nat.mul c0 x0.a31), (Nat.mul c0 x0.a32), (Nat.mul c0 x0.a33), (Nat.mul c0 x0.a34), (Nat.mul c0 x0.a35)⟩
def lin2 (c0 : Nat) (x0 : M) (c1 : Nat) (x1 : M) : M := ⟨(Nat.add (Nat.mul c0 x0.a0) (Nat.mul c1 x1.a0)), (Nat.add (Nat.mul c0 x0.a1) (Nat.mul c1 x1.a1)), (Nat.add (Nat.mul c0 x0.a2) (Nat.mul c1 x1.a2)), (Nat.add (Nat.mul c0 x0.a3) (Nat.mul c1 x1.a3)), (Nat.add (Nat.mul c0 x0.a4) (Nat.mul c1 x1.a4)), (Nat.add (Nat.mul c0 x0.a5) (Nat.mul c1 x1.a5)), (Nat.add (Nat.mul c0 x0.a6) (Nat.mul c1 x1.a6)), (Nat.add (Nat.mul c0 x0.a7) (Nat.mul c1 x1.a7)), (Nat.add (Nat.mul c0 x0.a8) (Nat.mul c1 x1.a8)), (Nat.add (Nat.mul c0 x0.a9) (Nat.mul c1 x1.a9)), (Nat.add (Nat.mul c0 x0.a10) (Nat.mul c1 x1.a10)), (Nat.add (Nat.mul c0 x0.a11) (Nat.mul c1 x1.a11)), (Nat.add (Nat.mul c0 x0.a12) (Nat.mul c1 x1.a12)), (Nat.add (Nat.mul c0 x0.a13) (Nat.mul c1 x1.a13)), (Nat.add (Nat.mul c0 x0.a14) (Nat.mul c1 x1.a14)), (Nat.add (Nat.mul c0 x0.a15) (Nat.mul c1 x1.a15)), (Nat.add (Nat.mul c0 x0.a16) (Nat.mul c1 x1.a16)), (Nat.add (Nat.mul c0 x0.a17) (Nat.mul c1 x1.a17)), (Nat.add (Nat.mul c0 x0.a18) (Nat.mul c1 x1.a18)), (Nat.add (Nat.mul c0 x0.a19) (Nat.mul c1 x1.a19)), (Nat.add (Nat.mul c0 x0.a20) (Nat.mul c1 x1.a20)), (Nat.add (Nat.mul c0 x0.a21) (Nat.mul c1 x1.a21)), (Nat.add (Nat.mul c0 x0.a22) (Nat.mul c1 x1.a22)), (Nat.add (Nat.mul c0 x0.a23) (Nat.mul c1 x1.a23)), (Nat.add (Nat.mul c0 x0.a24) (Nat.mul c1 x1.a24)), (Nat.add (Nat.mul c0 x0.a25) (Nat.mul c1 x1.a25)), (Nat.add (Nat.mul c0 x0.a26) (Nat.mul c1 x1.a26)), (Nat.add (Nat.mul c0 x0.a27) (Nat.mul c1 x1.a27)), (Nat.add (Nat.mul c0 x0.a28) (Nat.mul c1 x1.a28)), (Nat.add (Nat.mul c0 x0.a29) (Nat.mul c1 x1.a29)), (Nat.add (Nat.mul c0 x0.a30) (Nat.mul c1 x1.a30)), (Nat.add (Nat.mul c0 x0.a31) (Nat.mul c1 x1.a31)), (Nat.add (Nat.mul c0 x0.a32) (Nat.mul c1 x1.a32)), (Nat.add (Nat.mul c0 x0.a33) (Nat.mul c1 x1.a33)), (Nat.add (Nat.mul c0 x0.a34) (Nat.mul c1 x1.a34)), (Nat.add (Nat.mul c0 x0.a35) (Nat.mul c1 x1.a35))⟩
def lin3 (c0 : Nat) (x0 : M) (c1 : Nat) (x1 : M) (c2 : Nat) (x2 : M) : M := ⟨(Nat.add (Nat.add (Nat.mul c0 x0.a0) (Nat.mul c1 x1.a0)) (Nat.mul c2 x2.a0)), (Nat.add (Nat.add (Nat.mul c0 x0.a1) (Nat.mul c1 x1.a1)) (Nat.mul c2 x2.a1)), (Nat.add (Nat.add (Nat.mul c0 x0.a2) (Nat.mul c1 x1.a2)) (Nat.mul c2 x2.a2)), (Nat.add (Nat.add (Nat.mul c0 x0.a3) (Nat.mul c1 x1.a3)) (Nat.mul c2 x2.a3)), (Nat.add (Nat.add (Nat.mul c0 x0.a4) (Nat.mul c1 x1.a4)) (Nat.mul c2 x2.a4)), (Nat.add (Nat.add (Nat.mul c0 x0.a5) (Nat.mul c1 x1.a5)) (Nat.mul c2 x2.a5)), (Nat.add (Nat.add (Nat.mul c0 x0.a6) (Nat.mul c1 x1.a6)) (Nat.mul c2 x2.a6)), (Nat.add (Nat.add (Nat.mul c0 x0.a7) (Nat.mul c1 x1.a7)) (Nat.mul c2 x2.a7)), (Nat.add (Nat.add (Nat.mul c0 x0.a8) (Nat.mul c1 x1.a8)) (Nat.mul c2 x2.a8)), (Nat.add (Nat.add (Nat.mul c0 x0.a9) (Nat.mul c1 x1.a9)) (Nat.mul c2 x2.a9)), (Nat.add (Nat.add (Nat.mul c0 x0.a10) (Nat.mul c1 x1.a10)) (Nat.mul c2 x2.a10)), (Nat.add (Nat.add (Nat.mul c0 x0.a11) (Nat.mul c1 x1.a11)) (Nat.mul c2 x2.a11)), (Nat.add (Nat.add (Nat.mul c0 x0.a12) (Nat.mul c1 x1.a12)) (Nat.mul c2 x2.a12)), (Nat.add (Nat.add (Nat.mul c0 x0.a13) (Nat.mul c1 x1.a13)) (Nat.mul c2 x2.a13)), (Nat.add (Nat.add (Nat.mul c0 x0.a14) (Nat.mul c1 x1.a14)) (Nat.mul c2 x2.a14)), (Nat.add (Nat.add (Nat.mul c0 x0.a15) (Nat.mul c1 x1.a15)) (Nat.mul c2 x2.a15)), (Nat.add (Nat.add (Nat.mul c0 x0.a16) (Nat.mul c1 x1.a16)) (Nat.mul c2 x2.a16)), (Nat.add (Nat.add (Nat.mul c0 x0.a17) (Nat.mul c1 x1.a17)) (Nat.mul c2 x2.a17)), (Nat.add (Nat.add (Nat.mul c0 x0.a18) (Nat.mul c1 x1.a18)) (Nat.mul c2 x2.a18)), (Nat.add (Nat.add (Nat.mul c0 x0.a19) (Nat.mul c1 x1.a19)) (Nat.mul c2 x2.a19)), (Nat.add (Nat.add (Nat.mul c0 x0.a20) (Nat.mul c1 x1.a20)) (Nat.mul c2 x2.a20)), (Nat.add (Nat.add (Nat.mul c0 x0.a21) (Nat.mul c1 x1.a21)) (Nat.mul c2 x2.a21)), (Nat.add (Nat.add (Nat.mul c0 x0.a22) (Nat.mul c1 x1.a22)) (Nat.mul c2 x2.a22)), (Nat.add (Nat.add (Nat.mul c0 x0.a23) (Nat.mul c1 x1.a23)) (Nat.mul c2 x2.a23)), (Nat.add (Nat.add (Nat.mul c0 x0.a24) (Nat.mul c1 x1.a24)) (Nat.mul c2 x2.a24)), (Nat.add (Nat.add (Nat.mul c0 x0.a25) (Nat.mul c1 x1.a25)) (Nat.mul c2 x2.a25)), (Nat.add (Nat.add (Nat.mul c0 x0.a26) (Nat.mul c1 x1.a26)) (Nat.mul c2 x2.a26)), (Nat.add (Nat.add (Nat.mul c0 x0.a27) (Nat.mul c1 x1.a27)) (Nat.mul c2 x2.a27)), (Nat.add (Nat.add (Nat.mul c0 x0.a28) (Nat.mul c1 x1.a28)) (Nat.mul c2 x2.a28)), (Nat.add (Nat.add (Nat.mul c0 x0.a29) (Nat.mul c1 x1.a29)) (Nat.mul c2 x2.a29)), (Nat.add (Nat.add (Nat.mul c0 x0.a30) (Nat.mul c1 x1.a30)) (Nat.mul c2 x2.a30)), (Nat.add (Nat.add (Nat.mul c0 x0.a31) (Nat.mul c1 x1.a31)) (Nat.mul c2 x2.a31)), (Nat.add (Nat.add (Nat.mul c0 x0.a32) (Nat.mul c1 x1.a32)) (Nat.mul c2 x2.a32)), (Nat.add (Nat.add (Nat.mul c0 x0.a33) (Nat.mul c1 x1.a33)) (Nat.mul c2 x2.a33)), (Nat.add (Nat.add (Nat.mul c0 x0.a34) (Nat.mul c1 x1.a34)) (Nat.mul c2 x2.a34)), (Nat.add (Nat.add (Nat.mul c0 x0.a35) (Nat.mul c1 x1.a35)) (Nat.mul c2 x2.a35))⟩
def lin4 (c0 : Nat) (x0 : M) (c1 : Nat) (x1 : M) (c2 : Nat) (x2 : M) (c3 : Nat) (x3 : M) : M := ⟨(Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a0) (Nat.mul c1 x1.a0)) (Nat.mul c2 x2.a0)) (Nat.mul c3 x3.a0)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a1) (Nat.mul c1 x1.a1)) (Nat.mul c2 x2.a1)) (Nat.mul c3 x3.a1)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a2) (Nat.mul c1 x1.a2)) (Nat.mul c2 x2.a2)) (Nat.mul c3 x3.a2)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a3) (Nat.mul c1 x1.a3)) (Nat.mul c2 x2.a3)) (Nat.mul c3 x3.a3)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a4) (Nat.mul c1 x1.a4)) (Nat.mul c2 x2.a4)) (Nat.mul c3 x3.a4)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a5) (Nat.mul c1 x1.a5)) (Nat.mul c2 x2.a5)) (Nat.mul c3 x3.a5)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a6) (Nat.mul c1 x1.a6)) (Nat.mul c2 x2.a6)) (Nat.mul c3 x3.a6)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a7) (Nat.mul c1 x1.a7)) (Nat.mul c2 x2.a7)) (Nat.mul c3 x3.a7)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a8) (Nat.mul c1 x1.a8)) (Nat.mul c2 x2.a8)) (Nat.mul c3 x3.a8)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a9) (Nat.mul c1 x1.a9)) (Nat.mul c2 x2.a9)) (Nat.mul c3 x3.a9)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a10) (Nat.mul c1 x1.a10)) (Nat.mul c2 x2.a10)) (Nat.mul c3 x3.a10)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a11) (Nat.mul c1 x1.a11)) (Nat.mul c2 x2.a11)) (Nat.mul c3 x3.a11)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a12) (Nat.mul c1 x1.a12)) (Nat.mul c2 x2.a12)) (Nat.mul c3 x3.a12)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a13) (Nat.mul c1 x1.a13)) (Nat.mul c2 x2.a13)) (Nat.mul c3 x3.a13)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a14) (Nat.mul c1 x1.a14)) (Nat.mul c2 x2.a14)) (Nat.mul c3 x3.a14)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a15) (Nat.mul c1 x1.a15)) (Nat.mul c2 x2.a15)) (Nat.mul c3 x3.a15)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a16) (Nat.mul c1 x1.a16)) (Nat.mul c2 x2.a16)) (Nat.mul c3 x3.a16)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a17) (Nat.mul c1 x1.a17)) (Nat.mul c2 x2.a17)) (Nat.mul c3 x3.a17)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a18) (Nat.mul c1 x1.a18)) (Nat.mul c2 x2.a18)) (Nat.mul c3 x3.a18)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a19) (Nat.mul c1 x1.a19)) (Nat.mul c2 x2.a19)) (Nat.mul c3 x3.a19)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a20) (Nat.mul c1 x1.a20)) (Nat.mul c2 x2.a20)) (Nat.mul c3 x3.a20)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a21) (Nat.mul c1 x1.a21)) (Nat.mul c2 x2.a21)) (Nat.mul c3 x3.a21)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a22) (Nat.mul c1 x1.a22)) (Nat.mul c2 x2.a22)) (Nat.mul c3 x3.a22)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a23) (Nat.mul c1 x1.a23)) (Nat.mul c2 x2.a23)) (Nat.mul c3 x3.a23)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a24) (Nat.mul c1 x1.a24)) (Nat.mul c2 x2.a24)) (Nat.mul c3 x3.a24)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a25) (Nat.mul c1 x1.a25)) (Nat.mul c2 x2.a25)) (Nat.mul c3 x3.a25)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a26) (Nat.mul c1 x1.a26)) (Nat.mul c2 x2.a26)) (Nat.mul c3 x3.a26)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a27) (Nat.mul c1 x1.a27)) (Nat.mul c2 x2.a27)) (Nat.mul c3 x3.a27)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a28) (Nat.mul c1 x1.a28)) (Nat.mul c2 x2.a28)) (Nat.mul c3 x3.a28)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a29) (Nat.mul c1 x1.a29)) (Nat.mul c2 x2.a29)) (Nat.mul c3 x3.a29)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a30) (Nat.mul c1 x1.a30)) (Nat.mul c2 x2.a30)) (Nat.mul c3 x3.a30)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a31) (Nat.mul c1 x1.a31)) (Nat.mul c2 x2.a31)) (Nat.mul c3 x3.a31)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a32) (Nat.mul c1 x1.a32)) (Nat.mul c2 x2.a32)) (Nat.mul c3 x3.a32)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a33) (Nat.mul c1 x1.a33)) (Nat.mul c2 x2.a33)) (Nat.mul c3 x3.a33)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a34) (Nat.mul c1 x1.a34)) (Nat.mul c2 x2.a34)) (Nat.mul c3 x3.a34)), (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a35) (Nat.mul c1 x1.a35)) (Nat.mul c2 x2.a35)) (Nat.mul c3 x3.a35))⟩
def lin5 (c0 : Nat) (x0 : M) (c1 : Nat) (x1 : M) (c2 : Nat) (x2 : M) (c3 : Nat) (x3 : M) (c4 : Nat) (x4 : M) : M := ⟨(Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a0) (Nat.mul c1 x1.a0)) (Nat.mul c2 x2.a0)) (Nat.mul c3 x3.a0)) (Nat.mul c4 x4.a0)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a1) (Nat.mul c1 x1.a1)) (Nat.mul c2 x2.a1)) (Nat.mul c3 x3.a1)) (Nat.mul c4 x4.a1)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a2) (Nat.mul c1 x1.a2)) (Nat.mul c2 x2.a2)) (Nat.mul c3 x3.a2)) (Nat.mul c4 x4.a2)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a3) (Nat.mul c1 x1.a3)) (Nat.mul c2 x2.a3)) (Nat.mul c3 x3.a3)) (Nat.mul c4 x4.a3)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a4) (Nat.mul c1 x1.a4)) (Nat.mul c2 x2.a4)) (Nat.mul c3 x3.a4)) (Nat.mul c4 x4.a4)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a5) (Nat.mul c1 x1.a5)) (Nat.mul c2 x2.a5)) (Nat.mul c3 x3.a5)) (Nat.mul c4 x4.a5)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a6) (Nat.mul c1 x1.a6)) (Nat.mul c2 x2.a6)) (Nat.mul c3 x3.a6)) (Nat.mul c4 x4.a6)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a7) (Nat.mul c1 x1.a7)) (Nat.mul c2 x2.a7)) (Nat.mul c3 x3.a7)) (Nat.mul c4 x4.a7)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a8) (Nat.mul c1 x1.a8)) (Nat.mul c2 x2.a8)) (Nat.mul c3 x3.a8)) (Nat.mul c4 x4.a8)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a9) (Nat.mul c1 x1.a9)) (Nat.mul c2 x2.a9)) (Nat.mul c3 x3.a9)) (Nat.mul c4 x4.a9)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a10) (Nat.mul c1 x1.a10)) (Nat.mul c2 x2.a10)) (Nat.mul c3 x3.a10)) (Nat.mul c4 x4.a10)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a11) (Nat.mul c1 x1.a11)) (Nat.mul c2 x2.a11)) (Nat.mul c3 x3.a11)) (Nat.mul c4 x4.a11)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a12) (Nat.mul c1 x1.a12)) (Nat.mul c2 x2.a12)) (Nat.mul c3 x3.a12)) (Nat.mul c4 x4.a12)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a13) (Nat.mul c1 x1.a13)) (Nat.mul c2 x2.a13)) (Nat.mul c3 x3.a13)) (Nat.mul c4 x4.a13)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a14) (Nat.mul c1 x1.a14)) (Nat.mul c2 x2.a14)) (Nat.mul c3 x3.a14)) (Nat.mul c4 x4.a14)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a15) (Nat.mul c1 x1.a15)) (Nat.mul c2 x2.a15)) (Nat.mul c3 x3.a15)) (Nat.mul c4 x4.a15)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a16) (Nat.mul c1 x1.a16)) (Nat.mul c2 x2.a16)) (Nat.mul c3 x3.a16)) (Nat.mul c4 x4.a16)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a17) (Nat.mul c1 x1.a17)) (Nat.mul c2 x2.a17)) (Nat.mul c3 x3.a17)) (Nat.mul c4 x4.a17)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a18) (Nat.mul c1 x1.a18)) (Nat.mul c2 x2.a18)) (Nat.mul c3 x3.a18)) (Nat.mul c4 x4.a18)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a19) (Nat.mul c1 x1.a19)) (Nat.mul c2 x2.a19)) (Nat.mul c3 x3.a19)) (Nat.mul c4 x4.a19)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a20) (Nat.mul c1 x1.a20)) (Nat.mul c2 x2.a20)) (Nat.mul c3 x3.a20)) (Nat.mul c4 x4.a20)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a21) (Nat.mul c1 x1.a21)) (Nat.mul c2 x2.a21)) (Nat.mul c3 x3.a21)) (Nat.mul c4 x4.a21)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a22) (Nat.mul c1 x1.a22)) (Nat.mul c2 x2.a22)) (Nat.mul c3 x3.a22)) (Nat.mul c4 x4.a22)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a23) (Nat.mul c1 x1.a23)) (Nat.mul c2 x2.a23)) (Nat.mul c3 x3.a23)) (Nat.mul c4 x4.a23)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a24) (Nat.mul c1 x1.a24)) (Nat.mul c2 x2.a24)) (Nat.mul c3 x3.a24)) (Nat.mul c4 x4.a24)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a25) (Nat.mul c1 x1.a25)) (Nat.mul c2 x2.a25)) (Nat.mul c3 x3.a25)) (Nat.mul c4 x4.a25)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a26) (Nat.mul c1 x1.a26)) (Nat.mul c2 x2.a26)) (Nat.mul c3 x3.a26)) (Nat.mul c4 x4.a26)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a27) (Nat.mul c1 x1.a27)) (Nat.mul c2 x2.a27)) (Nat.mul c3 x3.a27)) (Nat.mul c4 x4.a27)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a28) (Nat.mul c1 x1.a28)) (Nat.mul c2 x2.a28)) (Nat.mul c3 x3.a28)) (Nat.mul c4 x4.a28)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a29) (Nat.mul c1 x1.a29)) (Nat.mul c2 x2.a29)) (Nat.mul c3 x3.a29)) (Nat.mul c4 x4.a29)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a30) (Nat.mul c1 x1.a30)) (Nat.mul c2 x2.a30)) (Nat.mul c3 x3.a30)) (Nat.mul c4 x4.a30)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a31) (Nat.mul c1 x1.a31)) (Nat.mul c2 x2.a31)) (Nat.mul c3 x3.a31)) (Nat.mul c4 x4.a31)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a32) (Nat.mul c1 x1.a32)) (Nat.mul c2 x2.a32)) (Nat.mul c3 x3.a32)) (Nat.mul c4 x4.a32)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a33) (Nat.mul c1 x1.a33)) (Nat.mul c2 x2.a33)) (Nat.mul c3 x3.a33)) (Nat.mul c4 x4.a33)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a34) (Nat.mul c1 x1.a34)) (Nat.mul c2 x2.a34)) (Nat.mul c3 x3.a34)) (Nat.mul c4 x4.a34)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a35) (Nat.mul c1 x1.a35)) (Nat.mul c2 x2.a35)) (Nat.mul c3 x3.a35)) (Nat.mul c4 x4.a35))⟩
def lin6 (c0 : Nat) (x0 : M) (c1 : Nat) (x1 : M) (c2 : Nat) (x2 : M) (c3 : Nat) (x3 : M) (c4 : Nat) (x4 : M) (c5 : Nat) (x5 : M) : M := ⟨(Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a0) (Nat.mul c1 x1.a0)) (Nat.mul c2 x2.a0)) (Nat.mul c3 x3.a0)) (Nat.mul c4 x4.a0)) (Nat.mul c5 x5.a0)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a1) (Nat.mul c1 x1.a1)) (Nat.mul c2 x2.a1)) (Nat.mul c3 x3.a1)) (Nat.mul c4 x4.a1)) (Nat.mul c5 x5.a1)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a2) (Nat.mul c1 x1.a2)) (Nat.mul c2 x2.a2)) (Nat.mul c3 x3.a2)) (Nat.mul c4 x4.a2)) (Nat.mul c5 x5.a2)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a3) (Nat.mul c1 x1.a3)) (Nat.mul c2 x2.a3)) (Nat.mul c3 x3.a3)) (Nat.mul c4 x4.a3)) (Nat.mul c5 x5.a3)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a4) (Nat.mul c1 x1.a4)) (Nat.mul c2 x2.a4)) (Nat.mul c3 x3.a4)) (Nat.mul c4 x4.a4)) (Nat.mul c5 x5.a4)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a5) (Nat.mul c1 x1.a5)) (Nat.mul c2 x2.a5)) (Nat.mul c3 x3.a5)) (Nat.mul c4 x4.a5)) (Nat.mul c5 x5.a5)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a6) (Nat.mul c1 x1.a6)) (Nat.mul c2 x2.a6)) (Nat.mul c3 x3.a6)) (Nat.mul c4 x4.a6)) (Nat.mul c5 x5.a6)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a7) (Nat.mul c1 x1.a7)) (Nat.mul c2 x2.a7)) (Nat.mul c3 x3.a7)) (Nat.mul c4 x4.a7)) (Nat.mul c5 x5.a7)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a8) (Nat.mul c1 x1.a8)) (Nat.mul c2 x2.a8)) (Nat.mul c3 x3.a8)) (Nat.mul c4 x4.a8)) (Nat.mul c5 x5.a8)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a9) (Nat.mul c1 x1.a9)) (Nat.mul c2 x2.a9)) (Nat.mul c3 x3.a9)) (Nat.mul c4 x4.a9)) (Nat.mul c5 x5.a9)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a10) (Nat.mul c1 x1.a10)) (Nat.mul c2 x2.a10)) (Nat.mul c3 x3.a10)) (Nat.mul c4 x4.a10)) (Nat.mul c5 x5.a10)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a11) (Nat.mul c1 x1.a11)) (Nat.mul c2 x2.a11)) (Nat.mul c3 x3.a11)) (Nat.mul c4 x4.a11)) (Nat.mul c5 x5.a11)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a12) (Nat.mul c1 x1.a12)) (Nat.mul c2 x2.a12)) (Nat.mul c3 x3.a12)) (Nat.mul c4 x4.a12)) (Nat.mul c5 x5.a12)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a13) (Nat.mul c1 x1.a13)) (Nat.mul c2 x2.a13)) (Nat.mul c3 x3.a13)) (Nat.mul c4 x4.a13)) (Nat.mul c5 x5.a13)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a14) (Nat.mul c1 x1.a14)) (Nat.mul c2 x2.a14)) (Nat.mul c3 x3.a14)) (Nat.mul c4 x4.a14)) (Nat.mul c5 x5.a14)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a15) (Nat.mul c1 x1.a15)) (Nat.mul c2 x2.a15)) (Nat.mul c3 x3.a15)) (Nat.mul c4 x4.a15)) (Nat.mul c5 x5.a15)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a16) (Nat.mul c1 x1.a16)) (Nat.mul c2 x2.a16)) (Nat.mul c3 x3.a16)) (Nat.mul c4 x4.a16)) (Nat.mul c5 x5.a16)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a17) (Nat.mul c1 x1.a17)) (Nat.mul c2 x2.a17)) (Nat.mul c3 x3.a17)) (Nat.mul c4 x4.a17)) (Nat.mul c5 x5.a17)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a18) (Nat.mul c1 x1.a18)) (Nat.mul c2 x2.a18)) (Nat.mul c3 x3.a18)) (Nat.mul c4 x4.a18)) (Nat.mul c5 x5.a18)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a19) (Nat.mul c1 x1.a19)) (Nat.mul c2 x2.a19)) (Nat.mul c3 x3.a19)) (Nat.mul c4 x4.a19)) (Nat.mul c5 x5.a19)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a20) (Nat.mul c1 x1.a20)) (Nat.mul c2 x2.a20)) (Nat.mul c3 x3.a20)) (Nat.mul c4 x4.a20)) (Nat.mul c5 x5.a20)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a21) (Nat.mul c1 x1.a21)) (Nat.mul c2 x2.a21)) (Nat.mul c3 x3.a21)) (Nat.mul c4 x4.a21)) (Nat.mul c5 x5.a21)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a22) (Nat.mul c1 x1.a22)) (Nat.mul c2 x2.a22)) (Nat.mul c3 x3.a22)) (Nat.mul c4 x4.a22)) (Nat.mul c5 x5.a22)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a23) (Nat.mul c1 x1.a23)) (Nat.mul c2 x2.a23)) (Nat.mul c3 x3.a23)) (Nat.mul c4 x4.a23)) (Nat.mul c5 x5.a23)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a24) (Nat.mul c1 x1.a24)) (Nat.mul c2 x2.a24)) (Nat.mul c3 x3.a24)) (Nat.mul c4 x4.a24)) (Nat.mul c5 x5.a24)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a25) (Nat.mul c1 x1.a25)) (Nat.mul c2 x2.a25)) (Nat.mul c3 x3.a25)) (Nat.mul c4 x4.a25)) (Nat.mul c5 x5.a25)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a26) (Nat.mul c1 x1.a26)) (Nat.mul c2 x2.a26)) (Nat.mul c3 x3.a26)) (Nat.mul c4 x4.a26)) (Nat.mul c5 x5.a26)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a27) (Nat.mul c1 x1.a27)) (Nat.mul c2 x2.a27)) (Nat.mul c3 x3.a27)) (Nat.mul c4 x4.a27)) (Nat.mul c5 x5.a27)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a28) (Nat.mul c1 x1.a28)) (Nat.mul c2 x2.a28)) (Nat.mul c3 x3.a28)) (Nat.mul c4 x4.a28)) (Nat.mul c5 x5.a28)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a29) (Nat.mul c1 x1.a29)) (Nat.mul c2 x2.a29)) (Nat.mul c3 x3.a29)) (Nat.mul c4 x4.a29)) (Nat.mul c5 x5.a29)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a30) (Nat.mul c1 x1.a30)) (Nat.mul c2 x2.a30)) (Nat.mul c3 x3.a30)) (Nat.mul c4 x4.a30)) (Nat.mul c5 x5.a30)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a31) (Nat.mul c1 x1.a31)) (Nat.mul c2 x2.a31)) (Nat.mul c3 x3.a31)) (Nat.mul c4 x4.a31)) (Nat.mul c5 x5.a31)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a32) (Nat.mul c1 x1.a32)) (Nat.mul c2 x2.a32)) (Nat.mul c3 x3.a32)) (Nat.mul c4 x4.a32)) (Nat.mul c5 x5.a32)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a33) (Nat.mul c1 x1.a33)) (Nat.mul c2 x2.a33)) (Nat.mul c3 x3.a33)) (Nat.mul c4 x4.a33)) (Nat.mul c5 x5.a33)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a34) (Nat.mul c1 x1.a34)) (Nat.mul c2 x2.a34)) (Nat.mul c3 x3.a34)) (Nat.mul c4 x4.a34)) (Nat.mul c5 x5.a34)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul c0 x0.a35) (Nat.mul c1 x1.a35)) (Nat.mul c2 x2.a35)) (Nat.mul c3 x3.a35)) (Nat.mul c4 x4.a35)) (Nat.mul c5 x5.a35))⟩
def add2 (x0 : M) (x1 : M) : M := ⟨(Nat.add x0.a0 x1.a0), (Nat.add x0.a1 x1.a1), (Nat.add x0.a2 x1.a2), (Nat.add x0.a3 x1.a3), (Nat.add x0.a4 x1.a4), (Nat.add x0.a5 x1.a5), (Nat.add x0.a6 x1.a6), (Nat.add x0.a7 x1.a7), (Nat.add x0.a8 x1.a8), (Nat.add x0.a9 x1.a9), (Nat.add x0.a10 x1.a10), (Nat.add x0.a11 x1.a11), (Nat.add x0.a12 x1.a12), (Nat.add x0.a13 x1.a13), (Nat.add x0.a14 x1.a14), (Nat.add x0.a15 x1.a15), (Nat.add x0.a16 x1.a16), (Nat.add x0.a17 x1.a17), (Nat.add x0.a18 x1.a18), (Nat.add x0.a19 x1.a19), (Nat.add x0.a20 x1.a20), (Nat.add x0.a21 x1.a21), (Nat.add x0.a22 x1.a22), (Nat.add x0.a23 x1.a23), (Nat.add x0.a24 x1.a24), (Nat.add x0.a25 x1.a25), (Nat.add x0.a26 x1.a26), (Nat.add x0.a27 x1.a27), (Nat.add x0.a28 x1.a28), (Nat.add x0.a29 x1.a29), (Nat.add x0.a30 x1.a30), (Nat.add x0.a31 x1.a31), (Nat.add x0.a32 x1.a32), (Nat.add x0.a33 x1.a33), (Nat.add x0.a34 x1.a34), (Nat.add x0.a35 x1.a35)⟩
def add3 (x0 : M) (x1 : M) (x2 : M) : M := ⟨(Nat.add (Nat.add x0.a0 x1.a0) x2.a0), (Nat.add (Nat.add x0.a1 x1.a1) x2.a1), (Nat.add (Nat.add x0.a2 x1.a2) x2.a2), (Nat.add (Nat.add x0.a3 x1.a3) x2.a3), (Nat.add (Nat.add x0.a4 x1.a4) x2.a4), (Nat.add (Nat.add x0.a5 x1.a5) x2.a5), (Nat.add (Nat.add x0.a6 x1.a6) x2.a6), (Nat.add (Nat.add x0.a7 x1.a7) x2.a7), (Nat.add (Nat.add x0.a8 x1.a8) x2.a8), (Nat.add (Nat.add x0.a9 x1.a9) x2.a9), (Nat.add (Nat.add x0.a10 x1.a10) x2.a10), (Nat.add (Nat.add x0.a11 x1.a11) x2.a11), (Nat.add (Nat.add x0.a12 x1.a12) x2.a12), (Nat.add (Nat.add x0.a13 x1.a13) x2.a13), (Nat.add (Nat.add x0.a14 x1.a14) x2.a14), (Nat.add (Nat.add x0.a15 x1.a15) x2.a15), (Nat.add (Nat.add x0.a16 x1.a16) x2.a16), (Nat.add (Nat.add x0.a17 x1.a17) x2.a17), (Nat.add (Nat.add x0.a18 x1.a18) x2.a18), (Nat.add (Nat.add x0.a19 x1.a19) x2.a19), (Nat.add (Nat.add x0.a20 x1.a20) x2.a20), (Nat.add (Nat.add x0.a21 x1.a21) x2.a21), (Nat.add (Nat.add x0.a22 x1.a22) x2.a22), (Nat.add (Nat.add x0.a23 x1.a23) x2.a23), (Nat.add (Nat.add x0.a24 x1.a24) x2.a24), (Nat.add (Nat.add x0.a25 x1.a25) x2.a25), (Nat.add (Nat.add x0.a26 x1.a26) x2.a26), (Nat.add (Nat.add x0.a27 x1.a27) x2.a27), (Nat.add (Nat.add x0.a28 x1.a28) x2.a28), (Nat.add (Nat.add x0.a29 x1.a29) x2.a29), (Nat.add (Nat.add x0.a30 x1.a30) x2.a30), (Nat.add (Nat.add x0.a31 x1.a31) x2.a31), (Nat.add (Nat.add x0.a32 x1.a32) x2.a32), (Nat.add (Nat.add x0.a33 x1.a33) x2.a33), (Nat.add (Nat.add x0.a34 x1.a34) x2.a34), (Nat.add (Nat.add x0.a35 x1.a35) x2.a35)⟩
def add4 (x0 : M) (x1 : M) (x2 : M) (x3 : M) : M := ⟨(Nat.add (Nat.add (Nat.add x0.a0 x1.a0) x2.a0) x3.a0), (Nat.add (Nat.add (Nat.add x0.a1 x1.a1) x2.a1) x3.a1), (Nat.add (Nat.add (Nat.add x0.a2 x1.a2) x2.a2) x3.a2), (Nat.add (Nat.add (Nat.add x0.a3 x1.a3) x2.a3) x3.a3), (Nat.add (Nat.add (Nat.add x0.a4 x1.a4) x2.a4) x3.a4), (Nat.add (Nat.add (Nat.add x0.a5 x1.a5) x2.a5) x3.a5), (Nat.add (Nat.add (Nat.add x0.a6 x1.a6) x2.a6) x3.a6), (Nat.add (Nat.add (Nat.add x0.a7 x1.a7) x2.a7) x3.a7), (Nat.add (Nat.add (Nat.add x0.a8 x1.a8) x2.a8) x3.a8), (Nat.add (Nat.add (Nat.add x0.a9 x1.a9) x2.a9) x3.a9), (Nat.add (Nat.add (Nat.add x0.a10 x1.a10) x2.a10) x3.a10), (Nat.add (Nat.add (Nat.add x0.a11 x1.a11) x2.a11) x3.a11), (Nat.add (Nat.add (Nat.add x0.a12 x1.a12) x2.a12) x3.a12), (Nat.add (Nat.add (Nat.add x0.a13 x1.a13) x2.a13) x3.a13), (Nat.add (Nat.add (Nat.add x0.a14 x1.a14) x2.a14) x3.a14), (Nat.add (Nat.add (Nat.add x0.a15 x1.a15) x2.a15) x3.a15), (Nat.add (Nat.add (Nat.add x0.a16 x1.a16) x2.a16) x3.a16), (Nat.add (Nat.add (Nat.add x0.a17 x1.a17) x2.a17) x3.a17), (Nat.add (Nat.add (Nat.add x0.a18 x1.a18) x2.a18) x3.a18), (Nat.add (Nat.add (Nat.add x0.a19 x1.a19) x2.a19) x3.a19), (Nat.add (Nat.add (Nat.add x0.a20 x1.a20) x2.a20) x3.a20), (Nat.add (Nat.add (Nat.add x0.a21 x1.a21) x2.a21) x3.a21), (Nat.add (Nat.add (Nat.add x0.a22 x1.a22) x2.a22) x3.a22), (Nat.add (Nat.add (Nat.add x0.a23 x1.a23) x2.a23) x3.a23), (Nat.add (Nat.add (Nat.add x0.a24 x1.a24) x2.a24) x3.a24), (Nat.add (Nat.add (Nat.add x0.a25 x1.a25) x2.a25) x3.a25), (Nat.add (Nat.add (Nat.add x0.a26 x1.a26) x2.a26) x3.a26), (Nat.add (Nat.add (Nat.add x0.a27 x1.a27) x2.a27) x3.a27), (Nat.add (Nat.add (Nat.add x0.a28 x1.a28) x2.a28) x3.a28), (Nat.add (Nat.add (Nat.add x0.a29 x1.a29) x2.a29) x3.a29), (Nat.add (Nat.add (Nat.add x0.a30 x1.a30) x2.a30) x3.a30), (Nat.add (Nat.add (Nat.add x0.a31 x1.a31) x2.a31) x3.a31), (Nat.add (Nat.add (Nat.add x0.a32 x1.a32) x2.a32) x3.a32), (Nat.add (Nat.add (Nat.add x0.a33 x1.a33) x2.a33) x3.a33), (Nat.add (Nat.add (Nat.add x0.a34 x1.a34) x2.a34) x3.a34), (Nat.add (Nat.add (Nat.add x0.a35 x1.a35) x2.a35) x3.a35)⟩
structure EM where
  (e000 e001 e010 e011 e100 e101 e110 e111 : M)
structure SM where
  (P N : M)
/-- One rounded control entry `⌊(pos − neg)/dv⌋ − e₂` as a pair `(P, N)` (value `P − N`). -/
def rnd1 (pos neg dv e2 : Nat) : Nat × Nat := match Nat.ble neg pos with
  | true => (Nat.div (Nat.sub pos neg) dv, e2)
  | false => (0, Nat.add (Nat.div (Nat.add (Nat.sub neg pos) (Nat.sub dv 1)) dv) e2)

/-- The rounded control: entry `f` is `rnd1 pos (negS + negZ_f) dv e2`. -/
def rnd (pos negS : Nat) (negZ : M) (dv e2 : Nat) : SM :=
  let ra0 := rnd1 pos (Nat.add negS negZ.a0) dv e2
  let ra1 := rnd1 pos (Nat.add negS negZ.a1) dv e2
  let ra2 := rnd1 pos (Nat.add negS negZ.a2) dv e2
  let ra3 := rnd1 pos (Nat.add negS negZ.a3) dv e2
  let ra4 := rnd1 pos (Nat.add negS negZ.a4) dv e2
  let ra5 := rnd1 pos (Nat.add negS negZ.a5) dv e2
  let ra6 := rnd1 pos (Nat.add negS negZ.a6) dv e2
  let ra7 := rnd1 pos (Nat.add negS negZ.a7) dv e2
  let ra8 := rnd1 pos (Nat.add negS negZ.a8) dv e2
  let ra9 := rnd1 pos (Nat.add negS negZ.a9) dv e2
  let ra10 := rnd1 pos (Nat.add negS negZ.a10) dv e2
  let ra11 := rnd1 pos (Nat.add negS negZ.a11) dv e2
  let ra12 := rnd1 pos (Nat.add negS negZ.a12) dv e2
  let ra13 := rnd1 pos (Nat.add negS negZ.a13) dv e2
  let ra14 := rnd1 pos (Nat.add negS negZ.a14) dv e2
  let ra15 := rnd1 pos (Nat.add negS negZ.a15) dv e2
  let ra16 := rnd1 pos (Nat.add negS negZ.a16) dv e2
  let ra17 := rnd1 pos (Nat.add negS negZ.a17) dv e2
  let ra18 := rnd1 pos (Nat.add negS negZ.a18) dv e2
  let ra19 := rnd1 pos (Nat.add negS negZ.a19) dv e2
  let ra20 := rnd1 pos (Nat.add negS negZ.a20) dv e2
  let ra21 := rnd1 pos (Nat.add negS negZ.a21) dv e2
  let ra22 := rnd1 pos (Nat.add negS negZ.a22) dv e2
  let ra23 := rnd1 pos (Nat.add negS negZ.a23) dv e2
  let ra24 := rnd1 pos (Nat.add negS negZ.a24) dv e2
  let ra25 := rnd1 pos (Nat.add negS negZ.a25) dv e2
  let ra26 := rnd1 pos (Nat.add negS negZ.a26) dv e2
  let ra27 := rnd1 pos (Nat.add negS negZ.a27) dv e2
  let ra28 := rnd1 pos (Nat.add negS negZ.a28) dv e2
  let ra29 := rnd1 pos (Nat.add negS negZ.a29) dv e2
  let ra30 := rnd1 pos (Nat.add negS negZ.a30) dv e2
  let ra31 := rnd1 pos (Nat.add negS negZ.a31) dv e2
  let ra32 := rnd1 pos (Nat.add negS negZ.a32) dv e2
  let ra33 := rnd1 pos (Nat.add negS negZ.a33) dv e2
  let ra34 := rnd1 pos (Nat.add negS negZ.a34) dv e2
  let ra35 := rnd1 pos (Nat.add negS negZ.a35) dv e2
  ⟨⟨ra0.1, ra1.1, ra2.1, ra3.1, ra4.1, ra5.1, ra6.1, ra7.1, ra8.1, ra9.1, ra10.1, ra11.1, ra12.1, ra13.1, ra14.1, ra15.1, ra16.1, ra17.1, ra18.1, ra19.1, ra20.1, ra21.1, ra22.1, ra23.1, ra24.1, ra25.1, ra26.1, ra27.1, ra28.1, ra29.1, ra30.1, ra31.1, ra32.1, ra33.1, ra34.1, ra35.1⟩, ⟨ra0.2, ra1.2, ra2.2, ra3.2, ra4.2, ra5.2, ra6.2, ra7.2, ra8.2, ra9.2, ra10.2, ra11.2, ra12.2, ra13.2, ra14.2, ra15.2, ra16.2, ra17.2, ra18.2, ra19.2, ra20.2, ra21.2, ra22.2, ra23.2, ra24.2, ra25.2, ra26.2, ra27.2, ra28.2, ra29.2, ra30.2, ra31.2, ra32.2, ra33.2, ra34.2, ra35.2⟩⟩

/-- One Schur update of the negative part: add `⌈mⱼ mₖ / pv⌉` when both pivot-row entries are
negative (`fⱼ, fₖ`), with magnitudes `mⱼ, mₖ`. -/
def updE (N : Nat) (fj fk : Bool) (mj mk pv : Nat) : Nat :=
  cond (fj && fk) (Nat.add N (Nat.div (Nat.add (Nat.mul mj mk) (Nat.sub pv 1)) pv)) N

/-- Pivot 0: fails on a negative pivot, or a zero pivot with a negative entry in its row. -/
def piv0 (x : SM) : Option SM :=
  match Nat.blt x.P.a0 x.N.a0 with
  | true => none
  | false =>
    let pv := Nat.sub x.P.a0 x.N.a0
    let n1 := Nat.blt x.P.a1 x.N.a1
    let m1 := Nat.sub x.N.a1 x.P.a1
    let n2 := Nat.blt x.P.a2 x.N.a2
    let m2 := Nat.sub x.N.a2 x.P.a2
    let n3 := Nat.blt x.P.a3 x.N.a3
    let m3 := Nat.sub x.N.a3 x.P.a3
    let n4 := Nat.blt x.P.a4 x.N.a4
    let m4 := Nat.sub x.N.a4 x.P.a4
    let n5 := Nat.blt x.P.a5 x.N.a5
    let m5 := Nat.sub x.N.a5 x.P.a5
    let n6 := Nat.blt x.P.a6 x.N.a6
    let m6 := Nat.sub x.N.a6 x.P.a6
    let n7 := Nat.blt x.P.a7 x.N.a7
    let m7 := Nat.sub x.N.a7 x.P.a7
    match Nat.beq pv 0 && (n1 || n2 || n3 || n4 || n5 || n6 || n7) with
    | true => none
    | false =>
      some ⟨x.P, ⟨x.N.a0, x.N.a1, x.N.a2, x.N.a3, x.N.a4, x.N.a5, x.N.a6, x.N.a7, (updE x.N.a8 n1 n1 m1 m1 pv), (updE x.N.a9 n1 n2 m1 m2 pv), (updE x.N.a10 n1 n3 m1 m3 pv), (updE x.N.a11 n1 n4 m1 m4 pv), (updE x.N.a12 n1 n5 m1 m5 pv), (updE x.N.a13 n1 n6 m1 m6 pv), (updE x.N.a14 n1 n7 m1 m7 pv), (updE x.N.a15 n2 n2 m2 m2 pv), (updE x.N.a16 n2 n3 m2 m3 pv), (updE x.N.a17 n2 n4 m2 m4 pv), (updE x.N.a18 n2 n5 m2 m5 pv), (updE x.N.a19 n2 n6 m2 m6 pv), (updE x.N.a20 n2 n7 m2 m7 pv), (updE x.N.a21 n3 n3 m3 m3 pv), (updE x.N.a22 n3 n4 m3 m4 pv), (updE x.N.a23 n3 n5 m3 m5 pv), (updE x.N.a24 n3 n6 m3 m6 pv), (updE x.N.a25 n3 n7 m3 m7 pv), (updE x.N.a26 n4 n4 m4 m4 pv), (updE x.N.a27 n4 n5 m4 m5 pv), (updE x.N.a28 n4 n6 m4 m6 pv), (updE x.N.a29 n4 n7 m4 m7 pv), (updE x.N.a30 n5 n5 m5 m5 pv), (updE x.N.a31 n5 n6 m5 m6 pv), (updE x.N.a32 n5 n7 m5 m7 pv), (updE x.N.a33 n6 n6 m6 m6 pv), (updE x.N.a34 n6 n7 m6 m7 pv), (updE x.N.a35 n7 n7 m7 m7 pv)⟩⟩

/-- Pivot 1: fails on a negative pivot, or a zero pivot with a negative entry in its row. -/
def piv1 (x : SM) : Option SM :=
  match Nat.blt x.P.a8 x.N.a8 with
  | true => none
  | false =>
    let pv := Nat.sub x.P.a8 x.N.a8
    let n2 := Nat.blt x.P.a9 x.N.a9
    let m2 := Nat.sub x.N.a9 x.P.a9
    let n3 := Nat.blt x.P.a10 x.N.a10
    let m3 := Nat.sub x.N.a10 x.P.a10
    let n4 := Nat.blt x.P.a11 x.N.a11
    let m4 := Nat.sub x.N.a11 x.P.a11
    let n5 := Nat.blt x.P.a12 x.N.a12
    let m5 := Nat.sub x.N.a12 x.P.a12
    let n6 := Nat.blt x.P.a13 x.N.a13
    let m6 := Nat.sub x.N.a13 x.P.a13
    let n7 := Nat.blt x.P.a14 x.N.a14
    let m7 := Nat.sub x.N.a14 x.P.a14
    match Nat.beq pv 0 && (n2 || n3 || n4 || n5 || n6 || n7) with
    | true => none
    | false =>
      some ⟨x.P, ⟨x.N.a0, x.N.a1, x.N.a2, x.N.a3, x.N.a4, x.N.a5, x.N.a6, x.N.a7, x.N.a8, x.N.a9, x.N.a10, x.N.a11, x.N.a12, x.N.a13, x.N.a14, (updE x.N.a15 n2 n2 m2 m2 pv), (updE x.N.a16 n2 n3 m2 m3 pv), (updE x.N.a17 n2 n4 m2 m4 pv), (updE x.N.a18 n2 n5 m2 m5 pv), (updE x.N.a19 n2 n6 m2 m6 pv), (updE x.N.a20 n2 n7 m2 m7 pv), (updE x.N.a21 n3 n3 m3 m3 pv), (updE x.N.a22 n3 n4 m3 m4 pv), (updE x.N.a23 n3 n5 m3 m5 pv), (updE x.N.a24 n3 n6 m3 m6 pv), (updE x.N.a25 n3 n7 m3 m7 pv), (updE x.N.a26 n4 n4 m4 m4 pv), (updE x.N.a27 n4 n5 m4 m5 pv), (updE x.N.a28 n4 n6 m4 m6 pv), (updE x.N.a29 n4 n7 m4 m7 pv), (updE x.N.a30 n5 n5 m5 m5 pv), (updE x.N.a31 n5 n6 m5 m6 pv), (updE x.N.a32 n5 n7 m5 m7 pv), (updE x.N.a33 n6 n6 m6 m6 pv), (updE x.N.a34 n6 n7 m6 m7 pv), (updE x.N.a35 n7 n7 m7 m7 pv)⟩⟩

/-- Pivot 2: fails on a negative pivot, or a zero pivot with a negative entry in its row. -/
def piv2 (x : SM) : Option SM :=
  match Nat.blt x.P.a15 x.N.a15 with
  | true => none
  | false =>
    let pv := Nat.sub x.P.a15 x.N.a15
    let n3 := Nat.blt x.P.a16 x.N.a16
    let m3 := Nat.sub x.N.a16 x.P.a16
    let n4 := Nat.blt x.P.a17 x.N.a17
    let m4 := Nat.sub x.N.a17 x.P.a17
    let n5 := Nat.blt x.P.a18 x.N.a18
    let m5 := Nat.sub x.N.a18 x.P.a18
    let n6 := Nat.blt x.P.a19 x.N.a19
    let m6 := Nat.sub x.N.a19 x.P.a19
    let n7 := Nat.blt x.P.a20 x.N.a20
    let m7 := Nat.sub x.N.a20 x.P.a20
    match Nat.beq pv 0 && (n3 || n4 || n5 || n6 || n7) with
    | true => none
    | false =>
      some ⟨x.P, ⟨x.N.a0, x.N.a1, x.N.a2, x.N.a3, x.N.a4, x.N.a5, x.N.a6, x.N.a7, x.N.a8, x.N.a9, x.N.a10, x.N.a11, x.N.a12, x.N.a13, x.N.a14, x.N.a15, x.N.a16, x.N.a17, x.N.a18, x.N.a19, x.N.a20, (updE x.N.a21 n3 n3 m3 m3 pv), (updE x.N.a22 n3 n4 m3 m4 pv), (updE x.N.a23 n3 n5 m3 m5 pv), (updE x.N.a24 n3 n6 m3 m6 pv), (updE x.N.a25 n3 n7 m3 m7 pv), (updE x.N.a26 n4 n4 m4 m4 pv), (updE x.N.a27 n4 n5 m4 m5 pv), (updE x.N.a28 n4 n6 m4 m6 pv), (updE x.N.a29 n4 n7 m4 m7 pv), (updE x.N.a30 n5 n5 m5 m5 pv), (updE x.N.a31 n5 n6 m5 m6 pv), (updE x.N.a32 n5 n7 m5 m7 pv), (updE x.N.a33 n6 n6 m6 m6 pv), (updE x.N.a34 n6 n7 m6 m7 pv), (updE x.N.a35 n7 n7 m7 m7 pv)⟩⟩

/-- Pivot 3: fails on a negative pivot, or a zero pivot with a negative entry in its row. -/
def piv3 (x : SM) : Option SM :=
  match Nat.blt x.P.a21 x.N.a21 with
  | true => none
  | false =>
    let pv := Nat.sub x.P.a21 x.N.a21
    let n4 := Nat.blt x.P.a22 x.N.a22
    let m4 := Nat.sub x.N.a22 x.P.a22
    let n5 := Nat.blt x.P.a23 x.N.a23
    let m5 := Nat.sub x.N.a23 x.P.a23
    let n6 := Nat.blt x.P.a24 x.N.a24
    let m6 := Nat.sub x.N.a24 x.P.a24
    let n7 := Nat.blt x.P.a25 x.N.a25
    let m7 := Nat.sub x.N.a25 x.P.a25
    match Nat.beq pv 0 && (n4 || n5 || n6 || n7) with
    | true => none
    | false =>
      some ⟨x.P, ⟨x.N.a0, x.N.a1, x.N.a2, x.N.a3, x.N.a4, x.N.a5, x.N.a6, x.N.a7, x.N.a8, x.N.a9, x.N.a10, x.N.a11, x.N.a12, x.N.a13, x.N.a14, x.N.a15, x.N.a16, x.N.a17, x.N.a18, x.N.a19, x.N.a20, x.N.a21, x.N.a22, x.N.a23, x.N.a24, x.N.a25, (updE x.N.a26 n4 n4 m4 m4 pv), (updE x.N.a27 n4 n5 m4 m5 pv), (updE x.N.a28 n4 n6 m4 m6 pv), (updE x.N.a29 n4 n7 m4 m7 pv), (updE x.N.a30 n5 n5 m5 m5 pv), (updE x.N.a31 n5 n6 m5 m6 pv), (updE x.N.a32 n5 n7 m5 m7 pv), (updE x.N.a33 n6 n6 m6 m6 pv), (updE x.N.a34 n6 n7 m6 m7 pv), (updE x.N.a35 n7 n7 m7 m7 pv)⟩⟩

/-- Pivot 4: fails on a negative pivot, or a zero pivot with a negative entry in its row. -/
def piv4 (x : SM) : Option SM :=
  match Nat.blt x.P.a26 x.N.a26 with
  | true => none
  | false =>
    let pv := Nat.sub x.P.a26 x.N.a26
    let n5 := Nat.blt x.P.a27 x.N.a27
    let m5 := Nat.sub x.N.a27 x.P.a27
    let n6 := Nat.blt x.P.a28 x.N.a28
    let m6 := Nat.sub x.N.a28 x.P.a28
    let n7 := Nat.blt x.P.a29 x.N.a29
    let m7 := Nat.sub x.N.a29 x.P.a29
    match Nat.beq pv 0 && (n5 || n6 || n7) with
    | true => none
    | false =>
      some ⟨x.P, ⟨x.N.a0, x.N.a1, x.N.a2, x.N.a3, x.N.a4, x.N.a5, x.N.a6, x.N.a7, x.N.a8, x.N.a9, x.N.a10, x.N.a11, x.N.a12, x.N.a13, x.N.a14, x.N.a15, x.N.a16, x.N.a17, x.N.a18, x.N.a19, x.N.a20, x.N.a21, x.N.a22, x.N.a23, x.N.a24, x.N.a25, x.N.a26, x.N.a27, x.N.a28, x.N.a29, (updE x.N.a30 n5 n5 m5 m5 pv), (updE x.N.a31 n5 n6 m5 m6 pv), (updE x.N.a32 n5 n7 m5 m7 pv), (updE x.N.a33 n6 n6 m6 m6 pv), (updE x.N.a34 n6 n7 m6 m7 pv), (updE x.N.a35 n7 n7 m7 m7 pv)⟩⟩

/-- Pivot 5: fails on a negative pivot, or a zero pivot with a negative entry in its row. -/
def piv5 (x : SM) : Option SM :=
  match Nat.blt x.P.a30 x.N.a30 with
  | true => none
  | false =>
    let pv := Nat.sub x.P.a30 x.N.a30
    let n6 := Nat.blt x.P.a31 x.N.a31
    let m6 := Nat.sub x.N.a31 x.P.a31
    let n7 := Nat.blt x.P.a32 x.N.a32
    let m7 := Nat.sub x.N.a32 x.P.a32
    match Nat.beq pv 0 && (n6 || n7) with
    | true => none
    | false =>
      some ⟨x.P, ⟨x.N.a0, x.N.a1, x.N.a2, x.N.a3, x.N.a4, x.N.a5, x.N.a6, x.N.a7, x.N.a8, x.N.a9, x.N.a10, x.N.a11, x.N.a12, x.N.a13, x.N.a14, x.N.a15, x.N.a16, x.N.a17, x.N.a18, x.N.a19, x.N.a20, x.N.a21, x.N.a22, x.N.a23, x.N.a24, x.N.a25, x.N.a26, x.N.a27, x.N.a28, x.N.a29, x.N.a30, x.N.a31, x.N.a32, (updE x.N.a33 n6 n6 m6 m6 pv), (updE x.N.a34 n6 n7 m6 m7 pv), (updE x.N.a35 n7 n7 m7 m7 pv)⟩⟩

/-- Pivot 6: fails on a negative pivot, or a zero pivot with a negative entry in its row. -/
def piv6 (x : SM) : Option SM :=
  match Nat.blt x.P.a33 x.N.a33 with
  | true => none
  | false =>
    let pv := Nat.sub x.P.a33 x.N.a33
    let n7 := Nat.blt x.P.a34 x.N.a34
    let m7 := Nat.sub x.N.a34 x.P.a34
    match Nat.beq pv 0 && (n7) with
    | true => none
    | false =>
      some ⟨x.P, ⟨x.N.a0, x.N.a1, x.N.a2, x.N.a3, x.N.a4, x.N.a5, x.N.a6, x.N.a7, x.N.a8, x.N.a9, x.N.a10, x.N.a11, x.N.a12, x.N.a13, x.N.a14, x.N.a15, x.N.a16, x.N.a17, x.N.a18, x.N.a19, x.N.a20, x.N.a21, x.N.a22, x.N.a23, x.N.a24, x.N.a25, x.N.a26, x.N.a27, x.N.a28, x.N.a29, x.N.a30, x.N.a31, x.N.a32, x.N.a33, x.N.a34, (updE x.N.a35 n7 n7 m7 m7 pv)⟩⟩

/-- Pivot 7: fails on a negative pivot, or a zero pivot with a negative entry in its row. -/
def piv7 (x : SM) : Option SM :=
  match Nat.blt x.P.a35 x.N.a35 with
  | true => none
  | false =>
    let pv := Nat.sub x.P.a35 x.N.a35
    match Nat.beq pv 0 && (false) with
    | true => none
    | false =>
      some ⟨x.P, ⟨x.N.a0, x.N.a1, x.N.a2, x.N.a3, x.N.a4, x.N.a5, x.N.a6, x.N.a7, x.N.a8, x.N.a9, x.N.a10, x.N.a11, x.N.a12, x.N.a13, x.N.a14, x.N.a15, x.N.a16, x.N.a17, x.N.a18, x.N.a19, x.N.a20, x.N.a21, x.N.a22, x.N.a23, x.N.a24, x.N.a25, x.N.a26, x.N.a27, x.N.a28, x.N.a29, x.N.a30, x.N.a31, x.N.a32, x.N.a33, x.N.a34, x.N.a35⟩⟩

def k8 (_ : SM) : Bool := true
def k7 (x : SM) : Bool := match piv7 x with
  | none => false
  | some y => k8 y
def k6 (x : SM) : Bool := match piv6 x with
  | none => false
  | some y => k7 y
def k5 (x : SM) : Bool := match piv5 x with
  | none => false
  | some y => k6 y
def k4 (x : SM) : Bool := match piv4 x with
  | none => false
  | some y => k5 y
def k3 (x : SM) : Bool := match piv3 x with
  | none => false
  | some y => k4 y
def k2 (x : SM) : Bool := match piv2 x with
  | none => false
  | some y => k3 y
def k1 (x : SM) : Bool := match piv1 x with
  | none => false
  | some y => k2 y
def k0 (x : SM) : Bool := match piv0 x with
  | none => false
  | some y => k1 y
/-- Successive square completion (`CopoSquare`): all eight pivots succeed. -/
def copo (x : SM) : Bool := k0 x

/-- The 45 Bernstein controls `c{i}{t}{a}` (degrees `i ≤ 2` in `d`, `t ≤ 4` in `t`, `a ≤ 2` in `a`). -/
structure Ctrl where
  (c000 c001 c002 c010 c011 c012 c020 c021 c022 c030 c031 c032 c040 c041 c042 c100 c101 c102 c110 c111 c112 c120 c121 c122 c130 c131 c132 c140 c141 c142 c200 c201 c202 c210 c211 c212 c220 c221 c222 c230 c231 c232 c240 c241 c242 : SM)

/-- The 45 rounded controls of the box `w ∈ [lo, hi]`, `d ∈ [dl, dh]` (hundredths) at `v = V`. -/
def ctrls (V A lo hi dl dh : Nat) (low : Bool) (H0 H1 e1 e2 pmin : Nat) (e : EM) : Ctrl :=
  let m0 := Nat.add 100 (Nat.add V lo)
  let m1 := Nat.add 100 (Nat.add V hi)
  let p0 := Nat.max pmin m0
  let p1 := Nat.max pmin m1
  let mn0 := Nat.min lo (Nat.sub 200 lo)
  let mn1 := Nat.min hi (Nat.sub 200 hi)
  let q00 := lo
  let q01 := hi
  let q10 := Nat.add lo mn0
  let q11 := Nat.add hi mn1
  let r00 := lo
  let r01 := hi
  let r10 := Nat.sub lo mn0
  let r11 := Nat.sub hi mn1
  let t0 := cond low (Nat.add H0 e1) H0
  let t1 := cond low (Nat.add H1 e1) H1
  let e2' := cond low 0 e2
  let Y0000 := q00
  let Z0000 := r00
  let ca0000 := Nat.mul (Nat.sub 200 Y0000) (Nat.sub 200 Z0000)
  let cb0000 := Nat.mul (Nat.sub 200 Y0000) Z0000
  let cc0000 := Nat.mul Y0000 (Nat.sub 200 Z0000)
  let cf0000 := Nat.mul Y0000 Z0000
  let P00000 := lin4 ca0000 e.e000 cb0000 e.e001 cc0000 e.e010 cf0000 e.e011
  let P10000 := lin4 ca0000 e.e100 cb0000 e.e101 cc0000 e.e110 cf0000 e.e111
  let vl00000 := lin2 (Nat.sub 100 dl) P00000 dl P10000
  let pp00000 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0000 A))
  let vl10000 := lin2 (Nat.sub 100 dh) P00000 dh P10000
  let pp10000 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0000 A))
  let Y0001 := q00
  let Z0001 := r10
  let ca0001 := Nat.mul (Nat.sub 200 Y0001) (Nat.sub 200 Z0001)
  let cb0001 := Nat.mul (Nat.sub 200 Y0001) Z0001
  let cc0001 := Nat.mul Y0001 (Nat.sub 200 Z0001)
  let cf0001 := Nat.mul Y0001 Z0001
  let P00001 := lin4 ca0001 e.e000 cb0001 e.e001 cc0001 e.e010 cf0001 e.e011
  let P10001 := lin4 ca0001 e.e100 cb0001 e.e101 cc0001 e.e110 cf0001 e.e111
  let vl00001 := lin2 (Nat.sub 100 dl) P00001 dl P10001
  let pp00001 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0001 A))
  let vl10001 := lin2 (Nat.sub 100 dh) P00001 dh P10001
  let pp10001 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0001 A))
  let Y0010 := q10
  let Z0010 := r00
  let ca0010 := Nat.mul (Nat.sub 200 Y0010) (Nat.sub 200 Z0010)
  let cb0010 := Nat.mul (Nat.sub 200 Y0010) Z0010
  let cc0010 := Nat.mul Y0010 (Nat.sub 200 Z0010)
  let cf0010 := Nat.mul Y0010 Z0010
  let P00010 := lin4 ca0010 e.e000 cb0010 e.e001 cc0010 e.e010 cf0010 e.e011
  let P10010 := lin4 ca0010 e.e100 cb0010 e.e101 cc0010 e.e110 cf0010 e.e111
  let vl00010 := lin2 (Nat.sub 100 dl) P00010 dl P10010
  let pp00010 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0010 A))
  let vl10010 := lin2 (Nat.sub 100 dh) P00010 dh P10010
  let pp10010 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0010 A))
  let Y0011 := q10
  let Z0011 := r10
  let ca0011 := Nat.mul (Nat.sub 200 Y0011) (Nat.sub 200 Z0011)
  let cb0011 := Nat.mul (Nat.sub 200 Y0011) Z0011
  let cc0011 := Nat.mul Y0011 (Nat.sub 200 Z0011)
  let cf0011 := Nat.mul Y0011 Z0011
  let P00011 := lin4 ca0011 e.e000 cb0011 e.e001 cc0011 e.e010 cf0011 e.e011
  let P10011 := lin4 ca0011 e.e100 cb0011 e.e101 cc0011 e.e110 cf0011 e.e111
  let vl00011 := lin2 (Nat.sub 100 dl) P00011 dl P10011
  let pp00011 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0011 A))
  let vl10011 := lin2 (Nat.sub 100 dh) P00011 dh P10011
  let pp10011 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0011 A))
  let Y0100 := q00
  let Z0100 := r01
  let ca0100 := Nat.mul (Nat.sub 200 Y0100) (Nat.sub 200 Z0100)
  let cb0100 := Nat.mul (Nat.sub 200 Y0100) Z0100
  let cc0100 := Nat.mul Y0100 (Nat.sub 200 Z0100)
  let cf0100 := Nat.mul Y0100 Z0100
  let P00100 := lin4 ca0100 e.e000 cb0100 e.e001 cc0100 e.e010 cf0100 e.e011
  let P10100 := lin4 ca0100 e.e100 cb0100 e.e101 cc0100 e.e110 cf0100 e.e111
  let vl00100 := lin2 (Nat.sub 100 dl) P00100 dl P10100
  let pp00100 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0100 A))
  let vl10100 := lin2 (Nat.sub 100 dh) P00100 dh P10100
  let pp10100 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0100 A))
  let Y0101 := q00
  let Z0101 := r11
  let ca0101 := Nat.mul (Nat.sub 200 Y0101) (Nat.sub 200 Z0101)
  let cb0101 := Nat.mul (Nat.sub 200 Y0101) Z0101
  let cc0101 := Nat.mul Y0101 (Nat.sub 200 Z0101)
  let cf0101 := Nat.mul Y0101 Z0101
  let P00101 := lin4 ca0101 e.e000 cb0101 e.e001 cc0101 e.e010 cf0101 e.e011
  let P10101 := lin4 ca0101 e.e100 cb0101 e.e101 cc0101 e.e110 cf0101 e.e111
  let vl00101 := lin2 (Nat.sub 100 dl) P00101 dl P10101
  let pp00101 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0101 A))
  let vl10101 := lin2 (Nat.sub 100 dh) P00101 dh P10101
  let pp10101 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0101 A))
  let Y0110 := q10
  let Z0110 := r01
  let ca0110 := Nat.mul (Nat.sub 200 Y0110) (Nat.sub 200 Z0110)
  let cb0110 := Nat.mul (Nat.sub 200 Y0110) Z0110
  let cc0110 := Nat.mul Y0110 (Nat.sub 200 Z0110)
  let cf0110 := Nat.mul Y0110 Z0110
  let P00110 := lin4 ca0110 e.e000 cb0110 e.e001 cc0110 e.e010 cf0110 e.e011
  let P10110 := lin4 ca0110 e.e100 cb0110 e.e101 cc0110 e.e110 cf0110 e.e111
  let vl00110 := lin2 (Nat.sub 100 dl) P00110 dl P10110
  let pp00110 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0110 A))
  let vl10110 := lin2 (Nat.sub 100 dh) P00110 dh P10110
  let pp10110 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0110 A))
  let Y0111 := q10
  let Z0111 := r11
  let ca0111 := Nat.mul (Nat.sub 200 Y0111) (Nat.sub 200 Z0111)
  let cb0111 := Nat.mul (Nat.sub 200 Y0111) Z0111
  let cc0111 := Nat.mul Y0111 (Nat.sub 200 Z0111)
  let cf0111 := Nat.mul Y0111 Z0111
  let P00111 := lin4 ca0111 e.e000 cb0111 e.e001 cc0111 e.e010 cf0111 e.e011
  let P10111 := lin4 ca0111 e.e100 cb0111 e.e101 cc0111 e.e110 cf0111 e.e111
  let vl00111 := lin2 (Nat.sub 100 dl) P00111 dl P10111
  let pp00111 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0111 A))
  let vl10111 := lin2 (Nat.sub 100 dh) P00111 dh P10111
  let pp10111 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0111 A))
  let Y1000 := q01
  let Z1000 := r00
  let ca1000 := Nat.mul (Nat.sub 200 Y1000) (Nat.sub 200 Z1000)
  let cb1000 := Nat.mul (Nat.sub 200 Y1000) Z1000
  let cc1000 := Nat.mul Y1000 (Nat.sub 200 Z1000)
  let cf1000 := Nat.mul Y1000 Z1000
  let P01000 := lin4 ca1000 e.e000 cb1000 e.e001 cc1000 e.e010 cf1000 e.e011
  let P11000 := lin4 ca1000 e.e100 cb1000 e.e101 cc1000 e.e110 cf1000 e.e111
  let vl01000 := lin2 (Nat.sub 100 dl) P01000 dl P11000
  let pp01000 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1000 A))
  let vl11000 := lin2 (Nat.sub 100 dh) P01000 dh P11000
  let pp11000 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1000 A))
  let Y1001 := q01
  let Z1001 := r10
  let ca1001 := Nat.mul (Nat.sub 200 Y1001) (Nat.sub 200 Z1001)
  let cb1001 := Nat.mul (Nat.sub 200 Y1001) Z1001
  let cc1001 := Nat.mul Y1001 (Nat.sub 200 Z1001)
  let cf1001 := Nat.mul Y1001 Z1001
  let P01001 := lin4 ca1001 e.e000 cb1001 e.e001 cc1001 e.e010 cf1001 e.e011
  let P11001 := lin4 ca1001 e.e100 cb1001 e.e101 cc1001 e.e110 cf1001 e.e111
  let vl01001 := lin2 (Nat.sub 100 dl) P01001 dl P11001
  let pp01001 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1001 A))
  let vl11001 := lin2 (Nat.sub 100 dh) P01001 dh P11001
  let pp11001 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1001 A))
  let Y1010 := q11
  let Z1010 := r00
  let ca1010 := Nat.mul (Nat.sub 200 Y1010) (Nat.sub 200 Z1010)
  let cb1010 := Nat.mul (Nat.sub 200 Y1010) Z1010
  let cc1010 := Nat.mul Y1010 (Nat.sub 200 Z1010)
  let cf1010 := Nat.mul Y1010 Z1010
  let P01010 := lin4 ca1010 e.e000 cb1010 e.e001 cc1010 e.e010 cf1010 e.e011
  let P11010 := lin4 ca1010 e.e100 cb1010 e.e101 cc1010 e.e110 cf1010 e.e111
  let vl01010 := lin2 (Nat.sub 100 dl) P01010 dl P11010
  let pp01010 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1010 A))
  let vl11010 := lin2 (Nat.sub 100 dh) P01010 dh P11010
  let pp11010 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1010 A))
  let Y1011 := q11
  let Z1011 := r10
  let ca1011 := Nat.mul (Nat.sub 200 Y1011) (Nat.sub 200 Z1011)
  let cb1011 := Nat.mul (Nat.sub 200 Y1011) Z1011
  let cc1011 := Nat.mul Y1011 (Nat.sub 200 Z1011)
  let cf1011 := Nat.mul Y1011 Z1011
  let P01011 := lin4 ca1011 e.e000 cb1011 e.e001 cc1011 e.e010 cf1011 e.e011
  let P11011 := lin4 ca1011 e.e100 cb1011 e.e101 cc1011 e.e110 cf1011 e.e111
  let vl01011 := lin2 (Nat.sub 100 dl) P01011 dl P11011
  let pp01011 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1011 A))
  let vl11011 := lin2 (Nat.sub 100 dh) P01011 dh P11011
  let pp11011 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1011 A))
  let Y1100 := q01
  let Z1100 := r01
  let ca1100 := Nat.mul (Nat.sub 200 Y1100) (Nat.sub 200 Z1100)
  let cb1100 := Nat.mul (Nat.sub 200 Y1100) Z1100
  let cc1100 := Nat.mul Y1100 (Nat.sub 200 Z1100)
  let cf1100 := Nat.mul Y1100 Z1100
  let P01100 := lin4 ca1100 e.e000 cb1100 e.e001 cc1100 e.e010 cf1100 e.e011
  let P11100 := lin4 ca1100 e.e100 cb1100 e.e101 cc1100 e.e110 cf1100 e.e111
  let vl01100 := lin2 (Nat.sub 100 dl) P01100 dl P11100
  let pp01100 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1100 A))
  let vl11100 := lin2 (Nat.sub 100 dh) P01100 dh P11100
  let pp11100 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1100 A))
  let Y1101 := q01
  let Z1101 := r11
  let ca1101 := Nat.mul (Nat.sub 200 Y1101) (Nat.sub 200 Z1101)
  let cb1101 := Nat.mul (Nat.sub 200 Y1101) Z1101
  let cc1101 := Nat.mul Y1101 (Nat.sub 200 Z1101)
  let cf1101 := Nat.mul Y1101 Z1101
  let P01101 := lin4 ca1101 e.e000 cb1101 e.e001 cc1101 e.e010 cf1101 e.e011
  let P11101 := lin4 ca1101 e.e100 cb1101 e.e101 cc1101 e.e110 cf1101 e.e111
  let vl01101 := lin2 (Nat.sub 100 dl) P01101 dl P11101
  let pp01101 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1101 A))
  let vl11101 := lin2 (Nat.sub 100 dh) P01101 dh P11101
  let pp11101 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1101 A))
  let Y1110 := q11
  let Z1110 := r01
  let ca1110 := Nat.mul (Nat.sub 200 Y1110) (Nat.sub 200 Z1110)
  let cb1110 := Nat.mul (Nat.sub 200 Y1110) Z1110
  let cc1110 := Nat.mul Y1110 (Nat.sub 200 Z1110)
  let cf1110 := Nat.mul Y1110 Z1110
  let P01110 := lin4 ca1110 e.e000 cb1110 e.e001 cc1110 e.e010 cf1110 e.e011
  let P11110 := lin4 ca1110 e.e100 cb1110 e.e101 cc1110 e.e110 cf1110 e.e111
  let vl01110 := lin2 (Nat.sub 100 dl) P01110 dl P11110
  let pp01110 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1110 A))
  let vl11110 := lin2 (Nat.sub 100 dh) P01110 dh P11110
  let pp11110 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1110 A))
  let Y1111 := q11
  let Z1111 := r11
  let ca1111 := Nat.mul (Nat.sub 200 Y1111) (Nat.sub 200 Z1111)
  let cb1111 := Nat.mul (Nat.sub 200 Y1111) Z1111
  let cc1111 := Nat.mul Y1111 (Nat.sub 200 Z1111)
  let cf1111 := Nat.mul Y1111 Z1111
  let P01111 := lin4 ca1111 e.e000 cb1111 e.e001 cc1111 e.e010 cf1111 e.e011
  let P11111 := lin4 ca1111 e.e100 cb1111 e.e101 cc1111 e.e110 cf1111 e.e111
  let vl01111 := lin2 (Nat.sub 100 dl) P01111 dl P11111
  let pp01111 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1111 A))
  let vl11111 := lin2 (Nat.sub 100 dh) P01111 dh P11111
  let pp11111 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1111 A))
  let VG000 := vl00000
  let PPG000 := pp00000
  let VG001 := add2 vl00001 vl00010
  let PPG001 := (Nat.add pp00001 pp00010)
  let VG002 := vl00011
  let PPG002 := pp00011
  let VG010 := add2 vl00100 vl01000
  let PPG010 := (Nat.add pp00100 pp01000)
  let VG011 := add4 vl00101 vl00110 vl01001 vl01010
  let PPG011 := (Nat.add (Nat.add (Nat.add pp00101 pp00110) pp01001) pp01010)
  let VG012 := add2 vl00111 vl01011
  let PPG012 := (Nat.add pp00111 pp01011)
  let VG020 := vl01100
  let PPG020 := pp01100
  let VG021 := add2 vl01101 vl01110
  let PPG021 := (Nat.add pp01101 pp01110)
  let VG022 := vl01111
  let PPG022 := pp01111
  let VG100 := vl10000
  let PPG100 := pp10000
  let VG101 := add2 vl10001 vl10010
  let PPG101 := (Nat.add pp10001 pp10010)
  let VG102 := vl10011
  let PPG102 := pp10011
  let VG110 := add2 vl10100 vl11000
  let PPG110 := (Nat.add pp10100 pp11000)
  let VG111 := add4 vl10101 vl10110 vl11001 vl11010
  let PPG111 := (Nat.add (Nat.add (Nat.add pp10101 pp10110) pp11001) pp11010)
  let VG112 := add2 vl10111 vl11011
  let PPG112 := (Nat.add pp10111 pp11011)
  let VG120 := vl11100
  let PPG120 := pp11100
  let VG121 := add2 vl11101 vl11110
  let PPG121 := (Nat.add pp11101 pp11110)
  let VG122 := vl11111
  let PPG122 := pp11111
  let PM00 := (Nat.mul p0 (Nat.sub m0 dl))
  let MT00 := (Nat.mul (Nat.sub m0 dl) t0)
  let PM01 := (Nat.add (Nat.mul p0 (Nat.sub m1 dl)) (Nat.mul p1 (Nat.sub m0 dl)))
  let MT01 := (Nat.add (Nat.mul (Nat.sub m1 dl) t0) (Nat.mul (Nat.sub m0 dl) t1))
  let PM02 := (Nat.mul p1 (Nat.sub m1 dl))
  let MT02 := (Nat.mul (Nat.sub m1 dl) t1)
  let PM10 := (Nat.mul p0 (Nat.sub m0 dh))
  let MT10 := (Nat.mul (Nat.sub m0 dh) t0)
  let PM11 := (Nat.add (Nat.mul p0 (Nat.sub m1 dh)) (Nat.mul p1 (Nat.sub m0 dh)))
  let MT11 := (Nat.add (Nat.mul (Nat.sub m1 dh) t0) (Nat.mul (Nat.sub m0 dh) t1))
  let PM12 := (Nat.mul p1 (Nat.sub m1 dh))
  let MT12 := (Nat.mul (Nat.sub m1 dh) t1)
  let PL0 := p0
  let PL1 := (Nat.add p0 p1)
  let PL2 := p1
  let NZ000 := lin1 PM00 VG000
  let C000 := rnd (Nat.mul 100 (Nat.mul PL0 PPG000)) (Nat.mul 400000000 (Nat.mul MT00 1)) NZ000 40000000000 e2'
  let NZ001 := lin1 PM00 VG001
  let C001 := rnd (Nat.mul 100 (Nat.mul PL0 PPG001)) (Nat.mul 400000000 (Nat.mul MT00 2)) NZ001 80000000000 e2'
  let NZ002 := lin1 PM00 VG002
  let C002 := rnd (Nat.mul 100 (Nat.mul PL0 PPG002)) (Nat.mul 400000000 (Nat.mul MT00 1)) NZ002 40000000000 e2'
  let NZ010 := lin2 PM00 VG010 PM01 VG000
  let C010 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG010) (Nat.mul PL1 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 1))) NZ010 160000000000 e2'
  let NZ011 := lin2 PM00 VG011 PM01 VG001
  let C011 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG011) (Nat.mul PL1 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 4) (Nat.mul MT01 2))) NZ011 320000000000 e2'
  let NZ012 := lin2 PM00 VG012 PM01 VG002
  let C012 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG012) (Nat.mul PL1 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 1))) NZ012 160000000000 e2'
  let NZ020 := lin3 PM00 VG020 PM01 VG010 PM02 VG000
  let C020 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG020) (Nat.mul PL1 PPG010)) (Nat.mul PL2 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT00 1) (Nat.mul MT01 2)) (Nat.mul MT02 1))) NZ020 240000000000 e2'
  let NZ021 := lin3 PM00 VG021 PM01 VG011 PM02 VG001
  let C021 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG021) (Nat.mul PL1 PPG011)) (Nat.mul PL2 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 4)) (Nat.mul MT02 2))) NZ021 480000000000 e2'
  let NZ022 := lin3 PM00 VG022 PM01 VG012 PM02 VG002
  let C022 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG022) (Nat.mul PL1 PPG012)) (Nat.mul PL2 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT00 1) (Nat.mul MT01 2)) (Nat.mul MT02 1))) NZ022 240000000000 e2'
  let NZ030 := lin2 PM01 VG020 PM02 VG010
  let C030 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG020) (Nat.mul PL2 PPG010))) (Nat.mul 400000000 (Nat.add (Nat.mul MT01 1) (Nat.mul MT02 2))) NZ030 160000000000 e2'
  let NZ031 := lin2 PM01 VG021 PM02 VG011
  let C031 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG021) (Nat.mul PL2 PPG011))) (Nat.mul 400000000 (Nat.add (Nat.mul MT01 2) (Nat.mul MT02 4))) NZ031 320000000000 e2'
  let NZ032 := lin2 PM01 VG022 PM02 VG012
  let C032 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG022) (Nat.mul PL2 PPG012))) (Nat.mul 400000000 (Nat.add (Nat.mul MT01 1) (Nat.mul MT02 2))) NZ032 160000000000 e2'
  let NZ040 := lin1 PM02 VG020
  let C040 := rnd (Nat.mul 100 (Nat.mul PL2 PPG020)) (Nat.mul 400000000 (Nat.mul MT02 1)) NZ040 40000000000 e2'
  let NZ041 := lin1 PM02 VG021
  let C041 := rnd (Nat.mul 100 (Nat.mul PL2 PPG021)) (Nat.mul 400000000 (Nat.mul MT02 2)) NZ041 80000000000 e2'
  let NZ042 := lin1 PM02 VG022
  let C042 := rnd (Nat.mul 100 (Nat.mul PL2 PPG022)) (Nat.mul 400000000 (Nat.mul MT02 1)) NZ042 40000000000 e2'
  let NZ100 := lin2 PM00 VG100 PM10 VG000
  let C100 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG100) (Nat.mul PL0 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 1) (Nat.mul MT10 1))) NZ100 80000000000 e2'
  let NZ101 := lin2 PM00 VG101 PM10 VG001
  let C101 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG101) (Nat.mul PL0 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 2) (Nat.mul MT10 2))) NZ101 160000000000 e2'
  let NZ102 := lin2 PM00 VG102 PM10 VG002
  let C102 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG102) (Nat.mul PL0 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 1) (Nat.mul MT10 1))) NZ102 80000000000 e2'
  let NZ110 := lin4 PM00 VG110 PM01 VG100 PM10 VG010 PM11 VG000
  let C110 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG110) (Nat.mul PL1 PPG100)) (Nat.mul PL0 PPG010)) (Nat.mul PL1 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 1)) (Nat.mul MT10 2)) (Nat.mul MT11 1))) NZ110 320000000000 e2'
  let NZ111 := lin4 PM00 VG111 PM01 VG101 PM10 VG011 PM11 VG001
  let C111 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG111) (Nat.mul PL1 PPG101)) (Nat.mul PL0 PPG011)) (Nat.mul PL1 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT00 4) (Nat.mul MT01 2)) (Nat.mul MT10 4)) (Nat.mul MT11 2))) NZ111 640000000000 e2'
  let NZ112 := lin4 PM00 VG112 PM01 VG102 PM10 VG012 PM11 VG002
  let C112 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG112) (Nat.mul PL1 PPG102)) (Nat.mul PL0 PPG012)) (Nat.mul PL1 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 1)) (Nat.mul MT10 2)) (Nat.mul MT11 1))) NZ112 320000000000 e2'
  let NZ120 := lin6 PM00 VG120 PM01 VG110 PM02 VG100 PM10 VG020 PM11 VG010 PM12 VG000
  let C120 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG120) (Nat.mul PL1 PPG110)) (Nat.mul PL2 PPG100)) (Nat.mul PL0 PPG020)) (Nat.mul PL1 PPG010)) (Nat.mul PL2 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul MT00 1) (Nat.mul MT01 2)) (Nat.mul MT02 1)) (Nat.mul MT10 1)) (Nat.mul MT11 2)) (Nat.mul MT12 1))) NZ120 480000000000 e2'
  let NZ121 := lin6 PM00 VG121 PM01 VG111 PM02 VG101 PM10 VG021 PM11 VG011 PM12 VG001
  let C121 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG121) (Nat.mul PL1 PPG111)) (Nat.mul PL2 PPG101)) (Nat.mul PL0 PPG021)) (Nat.mul PL1 PPG011)) (Nat.mul PL2 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 4)) (Nat.mul MT02 2)) (Nat.mul MT10 2)) (Nat.mul MT11 4)) (Nat.mul MT12 2))) NZ121 960000000000 e2'
  let NZ122 := lin6 PM00 VG122 PM01 VG112 PM02 VG102 PM10 VG022 PM11 VG012 PM12 VG002
  let C122 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG122) (Nat.mul PL1 PPG112)) (Nat.mul PL2 PPG102)) (Nat.mul PL0 PPG022)) (Nat.mul PL1 PPG012)) (Nat.mul PL2 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul MT00 1) (Nat.mul MT01 2)) (Nat.mul MT02 1)) (Nat.mul MT10 1)) (Nat.mul MT11 2)) (Nat.mul MT12 1))) NZ122 480000000000 e2'
  let NZ130 := lin4 PM01 VG120 PM02 VG110 PM11 VG020 PM12 VG010
  let C130 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL1 PPG120) (Nat.mul PL2 PPG110)) (Nat.mul PL1 PPG020)) (Nat.mul PL2 PPG010))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT01 1) (Nat.mul MT02 2)) (Nat.mul MT11 1)) (Nat.mul MT12 2))) NZ130 320000000000 e2'
  let NZ131 := lin4 PM01 VG121 PM02 VG111 PM11 VG021 PM12 VG011
  let C131 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL1 PPG121) (Nat.mul PL2 PPG111)) (Nat.mul PL1 PPG021)) (Nat.mul PL2 PPG011))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT01 2) (Nat.mul MT02 4)) (Nat.mul MT11 2)) (Nat.mul MT12 4))) NZ131 640000000000 e2'
  let NZ132 := lin4 PM01 VG122 PM02 VG112 PM11 VG022 PM12 VG012
  let C132 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL1 PPG122) (Nat.mul PL2 PPG112)) (Nat.mul PL1 PPG022)) (Nat.mul PL2 PPG012))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT01 1) (Nat.mul MT02 2)) (Nat.mul MT11 1)) (Nat.mul MT12 2))) NZ132 320000000000 e2'
  let NZ140 := lin2 PM02 VG120 PM12 VG020
  let C140 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL2 PPG120) (Nat.mul PL2 PPG020))) (Nat.mul 400000000 (Nat.add (Nat.mul MT02 1) (Nat.mul MT12 1))) NZ140 80000000000 e2'
  let NZ141 := lin2 PM02 VG121 PM12 VG021
  let C141 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL2 PPG121) (Nat.mul PL2 PPG021))) (Nat.mul 400000000 (Nat.add (Nat.mul MT02 2) (Nat.mul MT12 2))) NZ141 160000000000 e2'
  let NZ142 := lin2 PM02 VG122 PM12 VG022
  let C142 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL2 PPG122) (Nat.mul PL2 PPG022))) (Nat.mul 400000000 (Nat.add (Nat.mul MT02 1) (Nat.mul MT12 1))) NZ142 80000000000 e2'
  let NZ200 := lin1 PM10 VG100
  let C200 := rnd (Nat.mul 100 (Nat.mul PL0 PPG100)) (Nat.mul 400000000 (Nat.mul MT10 1)) NZ200 40000000000 e2'
  let NZ201 := lin1 PM10 VG101
  let C201 := rnd (Nat.mul 100 (Nat.mul PL0 PPG101)) (Nat.mul 400000000 (Nat.mul MT10 2)) NZ201 80000000000 e2'
  let NZ202 := lin1 PM10 VG102
  let C202 := rnd (Nat.mul 100 (Nat.mul PL0 PPG102)) (Nat.mul 400000000 (Nat.mul MT10 1)) NZ202 40000000000 e2'
  let NZ210 := lin2 PM10 VG110 PM11 VG100
  let C210 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG110) (Nat.mul PL1 PPG100))) (Nat.mul 400000000 (Nat.add (Nat.mul MT10 2) (Nat.mul MT11 1))) NZ210 160000000000 e2'
  let NZ211 := lin2 PM10 VG111 PM11 VG101
  let C211 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG111) (Nat.mul PL1 PPG101))) (Nat.mul 400000000 (Nat.add (Nat.mul MT10 4) (Nat.mul MT11 2))) NZ211 320000000000 e2'
  let NZ212 := lin2 PM10 VG112 PM11 VG102
  let C212 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG112) (Nat.mul PL1 PPG102))) (Nat.mul 400000000 (Nat.add (Nat.mul MT10 2) (Nat.mul MT11 1))) NZ212 160000000000 e2'
  let NZ220 := lin3 PM10 VG120 PM11 VG110 PM12 VG100
  let C220 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG120) (Nat.mul PL1 PPG110)) (Nat.mul PL2 PPG100))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT10 1) (Nat.mul MT11 2)) (Nat.mul MT12 1))) NZ220 240000000000 e2'
  let NZ221 := lin3 PM10 VG121 PM11 VG111 PM12 VG101
  let C221 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG121) (Nat.mul PL1 PPG111)) (Nat.mul PL2 PPG101))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT10 2) (Nat.mul MT11 4)) (Nat.mul MT12 2))) NZ221 480000000000 e2'
  let NZ222 := lin3 PM10 VG122 PM11 VG112 PM12 VG102
  let C222 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG122) (Nat.mul PL1 PPG112)) (Nat.mul PL2 PPG102))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT10 1) (Nat.mul MT11 2)) (Nat.mul MT12 1))) NZ222 240000000000 e2'
  let NZ230 := lin2 PM11 VG120 PM12 VG110
  let C230 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG120) (Nat.mul PL2 PPG110))) (Nat.mul 400000000 (Nat.add (Nat.mul MT11 1) (Nat.mul MT12 2))) NZ230 160000000000 e2'
  let NZ231 := lin2 PM11 VG121 PM12 VG111
  let C231 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG121) (Nat.mul PL2 PPG111))) (Nat.mul 400000000 (Nat.add (Nat.mul MT11 2) (Nat.mul MT12 4))) NZ231 320000000000 e2'
  let NZ232 := lin2 PM11 VG122 PM12 VG112
  let C232 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG122) (Nat.mul PL2 PPG112))) (Nat.mul 400000000 (Nat.add (Nat.mul MT11 1) (Nat.mul MT12 2))) NZ232 160000000000 e2'
  let NZ240 := lin1 PM12 VG120
  let C240 := rnd (Nat.mul 100 (Nat.mul PL2 PPG120)) (Nat.mul 400000000 (Nat.mul MT12 1)) NZ240 40000000000 e2'
  let NZ241 := lin1 PM12 VG121
  let C241 := rnd (Nat.mul 100 (Nat.mul PL2 PPG121)) (Nat.mul 400000000 (Nat.mul MT12 2)) NZ241 80000000000 e2'
  let NZ242 := lin1 PM12 VG122
  let C242 := rnd (Nat.mul 100 (Nat.mul PL2 PPG122)) (Nat.mul 400000000 (Nat.mul MT12 1)) NZ242 40000000000 e2'
  ⟨C000, C001, C002, C010, C011, C012, C020, C021, C022, C030, C031, C032, C040, C041, C042, C100, C101, C102, C110, C111, C112, C120, C121, C122, C130, C131, C132, C140, C141, C142, C200, C201, C202, C210, C211, C212, C220, C221, C222, C230, C231, C232, C240, C241, C242⟩

/-- One box passes: all 45 controls pass the square-completion test. -/
def trial (V A lo hi dl dh : Nat) (low : Bool) (H0 H1 e1 e2 pmin : Nat) (e : EM) : Bool :=
  let c := ctrls V A lo hi dl dh low H0 H1 e1 e2 pmin e
  copo c.c000 && copo c.c001 && copo c.c002 && copo c.c010 && copo c.c011 && copo c.c012 && copo c.c020 && copo c.c021 && copo c.c022 && copo c.c030 && copo c.c031 && copo c.c032 && copo c.c040 && copo c.c041 && copo c.c042 && copo c.c100 && copo c.c101 && copo c.c102 && copo c.c110 && copo c.c111 && copo c.c112 && copo c.c120 && copo c.c121 && copo c.c122 && copo c.c130 && copo c.c131 && copo c.c132 && copo c.c140 && copo c.c141 && copo c.c142 && copo c.c200 && copo c.c201 && copo c.c202 && copo c.c210 && copo c.c211 && copo c.c212 && copo c.c220 && copo c.c221 && copo c.c222 && copo c.c230 && copo c.c231 && copo c.c232 && copo c.c240 && copo c.c241 && copo c.c242


/-- `⌈(P − N)/S⌉`, and `0` if `P < N` (never reached for valid tables and bounds). -/
def mclamp (P N : Nat) : Nat := match Nat.ble N P with
  | true => Nat.div (Nat.add (Nat.sub P N) 99999999) 100000000
  | false => 0

structure T5 where
  (j0 j1 j2 j3 j4 : M)

structure TB where
  (low tail : Nat)
  (t000 t001 t010 t011 t100 t101 t110 t111 : T5)

structure P5 where
  (h0 h1 h2 h3 h4 l0 l1 l2 l3 l4 : Nat)

/-- Endpoint data used by the chunk computations: the 29 charge tables (`tab0` at `low = 0`, then
ascending `low`), the price parameters, the interpolation margins `e₁` (added to the price when
`v + min w < lowT`) and `e₂` (subtracted from every control entry otherwise), and the `p`-range. -/
structure Endpoint where
  (tab0 : TB) (tabs : List TB) (hN hB hD e1 e2 lowT pmin pmax : Nat)

/-- The price at `p` (hundredths): `⌈(hN − hB·(p − 300)₊)/hD⌉`. -/
def Hf (E : Endpoint) (p : Nat) : Nat :=
  Nat.div (Nat.add (Nat.sub E.hN (Nat.mul E.hB (Nat.sub p 300))) (Nat.sub E.hD 1)) E.hD

/-- Law means at shift `k = 0`. -/
def meanK0 (tail : Nat) (x : T5) (p : P5) : M := ⟨(mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a0 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a0 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a0 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a0 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a0 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a0) p.l0)) (Nat.mul (Nat.sub tail x.j1.a0) p.l1)) (Nat.mul (Nat.sub tail x.j2.a0) p.l2)) (Nat.mul (Nat.sub tail x.j3.a0) p.l3)) (Nat.mul (Nat.sub tail x.j4.a0) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a1 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a1 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a1 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a1 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a1 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a1) p.l0)) (Nat.mul (Nat.sub tail x.j1.a1) p.l1)) (Nat.mul (Nat.sub tail x.j2.a1) p.l2)) (Nat.mul (Nat.sub tail x.j3.a1) p.l3)) (Nat.mul (Nat.sub tail x.j4.a1) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a2 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a2 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a2 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a2 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a2 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a2) p.l0)) (Nat.mul (Nat.sub tail x.j1.a2) p.l1)) (Nat.mul (Nat.sub tail x.j2.a2) p.l2)) (Nat.mul (Nat.sub tail x.j3.a2) p.l3)) (Nat.mul (Nat.sub tail x.j4.a2) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a3 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a3 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a3 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a3 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a3 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a3) p.l0)) (Nat.mul (Nat.sub tail x.j1.a3) p.l1)) (Nat.mul (Nat.sub tail x.j2.a3) p.l2)) (Nat.mul (Nat.sub tail x.j3.a3) p.l3)) (Nat.mul (Nat.sub tail x.j4.a3) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a4 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a4 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a4 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a4 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a4 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a4) p.l0)) (Nat.mul (Nat.sub tail x.j1.a4) p.l1)) (Nat.mul (Nat.sub tail x.j2.a4) p.l2)) (Nat.mul (Nat.sub tail x.j3.a4) p.l3)) (Nat.mul (Nat.sub tail x.j4.a4) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a5 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a5 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a5 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a5 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a5 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a5) p.l0)) (Nat.mul (Nat.sub tail x.j1.a5) p.l1)) (Nat.mul (Nat.sub tail x.j2.a5) p.l2)) (Nat.mul (Nat.sub tail x.j3.a5) p.l3)) (Nat.mul (Nat.sub tail x.j4.a5) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a6 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a6 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a6 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a6 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a6 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a6) p.l0)) (Nat.mul (Nat.sub tail x.j1.a6) p.l1)) (Nat.mul (Nat.sub tail x.j2.a6) p.l2)) (Nat.mul (Nat.sub tail x.j3.a6) p.l3)) (Nat.mul (Nat.sub tail x.j4.a6) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a7 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a7 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a7 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a7 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a7 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a7) p.l0)) (Nat.mul (Nat.sub tail x.j1.a7) p.l1)) (Nat.mul (Nat.sub tail x.j2.a7) p.l2)) (Nat.mul (Nat.sub tail x.j3.a7) p.l3)) (Nat.mul (Nat.sub tail x.j4.a7) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a8 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a8 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a8 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a8 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a8 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a8) p.l0)) (Nat.mul (Nat.sub tail x.j1.a8) p.l1)) (Nat.mul (Nat.sub tail x.j2.a8) p.l2)) (Nat.mul (Nat.sub tail x.j3.a8) p.l3)) (Nat.mul (Nat.sub tail x.j4.a8) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a9 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a9 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a9 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a9 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a9 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a9) p.l0)) (Nat.mul (Nat.sub tail x.j1.a9) p.l1)) (Nat.mul (Nat.sub tail x.j2.a9) p.l2)) (Nat.mul (Nat.sub tail x.j3.a9) p.l3)) (Nat.mul (Nat.sub tail x.j4.a9) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a10 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a10 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a10 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a10 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a10 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a10) p.l0)) (Nat.mul (Nat.sub tail x.j1.a10) p.l1)) (Nat.mul (Nat.sub tail x.j2.a10) p.l2)) (Nat.mul (Nat.sub tail x.j3.a10) p.l3)) (Nat.mul (Nat.sub tail x.j4.a10) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a11 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a11 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a11 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a11 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a11 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a11) p.l0)) (Nat.mul (Nat.sub tail x.j1.a11) p.l1)) (Nat.mul (Nat.sub tail x.j2.a11) p.l2)) (Nat.mul (Nat.sub tail x.j3.a11) p.l3)) (Nat.mul (Nat.sub tail x.j4.a11) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a12 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a12 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a12 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a12 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a12 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a12) p.l0)) (Nat.mul (Nat.sub tail x.j1.a12) p.l1)) (Nat.mul (Nat.sub tail x.j2.a12) p.l2)) (Nat.mul (Nat.sub tail x.j3.a12) p.l3)) (Nat.mul (Nat.sub tail x.j4.a12) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a13 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a13 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a13 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a13 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a13 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a13) p.l0)) (Nat.mul (Nat.sub tail x.j1.a13) p.l1)) (Nat.mul (Nat.sub tail x.j2.a13) p.l2)) (Nat.mul (Nat.sub tail x.j3.a13) p.l3)) (Nat.mul (Nat.sub tail x.j4.a13) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a14 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a14 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a14 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a14 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a14 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a14) p.l0)) (Nat.mul (Nat.sub tail x.j1.a14) p.l1)) (Nat.mul (Nat.sub tail x.j2.a14) p.l2)) (Nat.mul (Nat.sub tail x.j3.a14) p.l3)) (Nat.mul (Nat.sub tail x.j4.a14) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a15 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a15 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a15 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a15 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a15 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a15) p.l0)) (Nat.mul (Nat.sub tail x.j1.a15) p.l1)) (Nat.mul (Nat.sub tail x.j2.a15) p.l2)) (Nat.mul (Nat.sub tail x.j3.a15) p.l3)) (Nat.mul (Nat.sub tail x.j4.a15) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a16 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a16 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a16 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a16 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a16 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a16) p.l0)) (Nat.mul (Nat.sub tail x.j1.a16) p.l1)) (Nat.mul (Nat.sub tail x.j2.a16) p.l2)) (Nat.mul (Nat.sub tail x.j3.a16) p.l3)) (Nat.mul (Nat.sub tail x.j4.a16) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a17 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a17 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a17 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a17 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a17 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a17) p.l0)) (Nat.mul (Nat.sub tail x.j1.a17) p.l1)) (Nat.mul (Nat.sub tail x.j2.a17) p.l2)) (Nat.mul (Nat.sub tail x.j3.a17) p.l3)) (Nat.mul (Nat.sub tail x.j4.a17) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a18 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a18 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a18 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a18 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a18 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a18) p.l0)) (Nat.mul (Nat.sub tail x.j1.a18) p.l1)) (Nat.mul (Nat.sub tail x.j2.a18) p.l2)) (Nat.mul (Nat.sub tail x.j3.a18) p.l3)) (Nat.mul (Nat.sub tail x.j4.a18) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a19 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a19 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a19 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a19 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a19 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a19) p.l0)) (Nat.mul (Nat.sub tail x.j1.a19) p.l1)) (Nat.mul (Nat.sub tail x.j2.a19) p.l2)) (Nat.mul (Nat.sub tail x.j3.a19) p.l3)) (Nat.mul (Nat.sub tail x.j4.a19) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a20 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a20 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a20 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a20 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a20 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a20) p.l0)) (Nat.mul (Nat.sub tail x.j1.a20) p.l1)) (Nat.mul (Nat.sub tail x.j2.a20) p.l2)) (Nat.mul (Nat.sub tail x.j3.a20) p.l3)) (Nat.mul (Nat.sub tail x.j4.a20) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a21 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a21 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a21 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a21 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a21 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a21) p.l0)) (Nat.mul (Nat.sub tail x.j1.a21) p.l1)) (Nat.mul (Nat.sub tail x.j2.a21) p.l2)) (Nat.mul (Nat.sub tail x.j3.a21) p.l3)) (Nat.mul (Nat.sub tail x.j4.a21) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a22 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a22 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a22 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a22 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a22 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a22) p.l0)) (Nat.mul (Nat.sub tail x.j1.a22) p.l1)) (Nat.mul (Nat.sub tail x.j2.a22) p.l2)) (Nat.mul (Nat.sub tail x.j3.a22) p.l3)) (Nat.mul (Nat.sub tail x.j4.a22) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a23 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a23 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a23 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a23 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a23 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a23) p.l0)) (Nat.mul (Nat.sub tail x.j1.a23) p.l1)) (Nat.mul (Nat.sub tail x.j2.a23) p.l2)) (Nat.mul (Nat.sub tail x.j3.a23) p.l3)) (Nat.mul (Nat.sub tail x.j4.a23) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a24 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a24 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a24 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a24 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a24 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a24) p.l0)) (Nat.mul (Nat.sub tail x.j1.a24) p.l1)) (Nat.mul (Nat.sub tail x.j2.a24) p.l2)) (Nat.mul (Nat.sub tail x.j3.a24) p.l3)) (Nat.mul (Nat.sub tail x.j4.a24) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a25 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a25 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a25 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a25 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a25 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a25) p.l0)) (Nat.mul (Nat.sub tail x.j1.a25) p.l1)) (Nat.mul (Nat.sub tail x.j2.a25) p.l2)) (Nat.mul (Nat.sub tail x.j3.a25) p.l3)) (Nat.mul (Nat.sub tail x.j4.a25) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a26 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a26 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a26 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a26 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a26 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a26) p.l0)) (Nat.mul (Nat.sub tail x.j1.a26) p.l1)) (Nat.mul (Nat.sub tail x.j2.a26) p.l2)) (Nat.mul (Nat.sub tail x.j3.a26) p.l3)) (Nat.mul (Nat.sub tail x.j4.a26) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a27 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a27 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a27 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a27 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a27 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a27) p.l0)) (Nat.mul (Nat.sub tail x.j1.a27) p.l1)) (Nat.mul (Nat.sub tail x.j2.a27) p.l2)) (Nat.mul (Nat.sub tail x.j3.a27) p.l3)) (Nat.mul (Nat.sub tail x.j4.a27) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a28 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a28 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a28 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a28 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a28 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a28) p.l0)) (Nat.mul (Nat.sub tail x.j1.a28) p.l1)) (Nat.mul (Nat.sub tail x.j2.a28) p.l2)) (Nat.mul (Nat.sub tail x.j3.a28) p.l3)) (Nat.mul (Nat.sub tail x.j4.a28) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a29 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a29 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a29 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a29 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a29 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a29) p.l0)) (Nat.mul (Nat.sub tail x.j1.a29) p.l1)) (Nat.mul (Nat.sub tail x.j2.a29) p.l2)) (Nat.mul (Nat.sub tail x.j3.a29) p.l3)) (Nat.mul (Nat.sub tail x.j4.a29) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a30 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a30 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a30 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a30 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a30 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a30) p.l0)) (Nat.mul (Nat.sub tail x.j1.a30) p.l1)) (Nat.mul (Nat.sub tail x.j2.a30) p.l2)) (Nat.mul (Nat.sub tail x.j3.a30) p.l3)) (Nat.mul (Nat.sub tail x.j4.a30) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a31 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a31 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a31 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a31 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a31 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a31) p.l0)) (Nat.mul (Nat.sub tail x.j1.a31) p.l1)) (Nat.mul (Nat.sub tail x.j2.a31) p.l2)) (Nat.mul (Nat.sub tail x.j3.a31) p.l3)) (Nat.mul (Nat.sub tail x.j4.a31) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a32 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a32 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a32 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a32 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a32 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a32) p.l0)) (Nat.mul (Nat.sub tail x.j1.a32) p.l1)) (Nat.mul (Nat.sub tail x.j2.a32) p.l2)) (Nat.mul (Nat.sub tail x.j3.a32) p.l3)) (Nat.mul (Nat.sub tail x.j4.a32) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a33 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a33 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a33 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a33 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a33 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a33) p.l0)) (Nat.mul (Nat.sub tail x.j1.a33) p.l1)) (Nat.mul (Nat.sub tail x.j2.a33) p.l2)) (Nat.mul (Nat.sub tail x.j3.a33) p.l3)) (Nat.mul (Nat.sub tail x.j4.a33) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a34 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a34 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a34 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a34 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a34 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a34) p.l0)) (Nat.mul (Nat.sub tail x.j1.a34) p.l1)) (Nat.mul (Nat.sub tail x.j2.a34) p.l2)) (Nat.mul (Nat.sub tail x.j3.a34) p.l3)) (Nat.mul (Nat.sub tail x.j4.a34) p.l4))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j0.a35 tail) p.h0)) (Nat.mul (Nat.sub x.j1.a35 tail) p.h1)) (Nat.mul (Nat.sub x.j2.a35 tail) p.h2)) (Nat.mul (Nat.sub x.j3.a35 tail) p.h3)) (Nat.mul (Nat.sub x.j4.a35 tail) p.h4)) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j0.a35) p.l0)) (Nat.mul (Nat.sub tail x.j1.a35) p.l1)) (Nat.mul (Nat.sub tail x.j2.a35) p.l2)) (Nat.mul (Nat.sub tail x.j3.a35) p.l3)) (Nat.mul (Nat.sub tail x.j4.a35) p.l4)))⟩

/-- Law means at shift `k = 1`. -/
def meanK1 (tail : Nat) (x : T5) (p : P5) : M := ⟨(mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a0 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a0 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a0 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a0 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a0) p.l0)) (Nat.mul (Nat.sub tail x.j2.a0) p.l1)) (Nat.mul (Nat.sub tail x.j3.a0) p.l2)) (Nat.mul (Nat.sub tail x.j4.a0) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a1 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a1 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a1 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a1 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a1) p.l0)) (Nat.mul (Nat.sub tail x.j2.a1) p.l1)) (Nat.mul (Nat.sub tail x.j3.a1) p.l2)) (Nat.mul (Nat.sub tail x.j4.a1) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a2 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a2 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a2 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a2 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a2) p.l0)) (Nat.mul (Nat.sub tail x.j2.a2) p.l1)) (Nat.mul (Nat.sub tail x.j3.a2) p.l2)) (Nat.mul (Nat.sub tail x.j4.a2) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a3 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a3 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a3 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a3 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a3) p.l0)) (Nat.mul (Nat.sub tail x.j2.a3) p.l1)) (Nat.mul (Nat.sub tail x.j3.a3) p.l2)) (Nat.mul (Nat.sub tail x.j4.a3) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a4 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a4 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a4 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a4 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a4) p.l0)) (Nat.mul (Nat.sub tail x.j2.a4) p.l1)) (Nat.mul (Nat.sub tail x.j3.a4) p.l2)) (Nat.mul (Nat.sub tail x.j4.a4) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a5 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a5 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a5 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a5 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a5) p.l0)) (Nat.mul (Nat.sub tail x.j2.a5) p.l1)) (Nat.mul (Nat.sub tail x.j3.a5) p.l2)) (Nat.mul (Nat.sub tail x.j4.a5) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a6 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a6 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a6 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a6 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a6) p.l0)) (Nat.mul (Nat.sub tail x.j2.a6) p.l1)) (Nat.mul (Nat.sub tail x.j3.a6) p.l2)) (Nat.mul (Nat.sub tail x.j4.a6) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a7 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a7 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a7 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a7 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a7) p.l0)) (Nat.mul (Nat.sub tail x.j2.a7) p.l1)) (Nat.mul (Nat.sub tail x.j3.a7) p.l2)) (Nat.mul (Nat.sub tail x.j4.a7) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a8 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a8 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a8 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a8 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a8) p.l0)) (Nat.mul (Nat.sub tail x.j2.a8) p.l1)) (Nat.mul (Nat.sub tail x.j3.a8) p.l2)) (Nat.mul (Nat.sub tail x.j4.a8) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a9 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a9 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a9 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a9 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a9) p.l0)) (Nat.mul (Nat.sub tail x.j2.a9) p.l1)) (Nat.mul (Nat.sub tail x.j3.a9) p.l2)) (Nat.mul (Nat.sub tail x.j4.a9) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a10 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a10 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a10 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a10 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a10) p.l0)) (Nat.mul (Nat.sub tail x.j2.a10) p.l1)) (Nat.mul (Nat.sub tail x.j3.a10) p.l2)) (Nat.mul (Nat.sub tail x.j4.a10) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a11 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a11 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a11 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a11 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a11) p.l0)) (Nat.mul (Nat.sub tail x.j2.a11) p.l1)) (Nat.mul (Nat.sub tail x.j3.a11) p.l2)) (Nat.mul (Nat.sub tail x.j4.a11) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a12 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a12 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a12 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a12 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a12) p.l0)) (Nat.mul (Nat.sub tail x.j2.a12) p.l1)) (Nat.mul (Nat.sub tail x.j3.a12) p.l2)) (Nat.mul (Nat.sub tail x.j4.a12) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a13 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a13 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a13 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a13 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a13) p.l0)) (Nat.mul (Nat.sub tail x.j2.a13) p.l1)) (Nat.mul (Nat.sub tail x.j3.a13) p.l2)) (Nat.mul (Nat.sub tail x.j4.a13) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a14 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a14 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a14 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a14 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a14) p.l0)) (Nat.mul (Nat.sub tail x.j2.a14) p.l1)) (Nat.mul (Nat.sub tail x.j3.a14) p.l2)) (Nat.mul (Nat.sub tail x.j4.a14) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a15 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a15 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a15 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a15 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a15) p.l0)) (Nat.mul (Nat.sub tail x.j2.a15) p.l1)) (Nat.mul (Nat.sub tail x.j3.a15) p.l2)) (Nat.mul (Nat.sub tail x.j4.a15) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a16 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a16 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a16 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a16 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a16) p.l0)) (Nat.mul (Nat.sub tail x.j2.a16) p.l1)) (Nat.mul (Nat.sub tail x.j3.a16) p.l2)) (Nat.mul (Nat.sub tail x.j4.a16) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a17 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a17 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a17 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a17 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a17) p.l0)) (Nat.mul (Nat.sub tail x.j2.a17) p.l1)) (Nat.mul (Nat.sub tail x.j3.a17) p.l2)) (Nat.mul (Nat.sub tail x.j4.a17) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a18 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a18 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a18 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a18 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a18) p.l0)) (Nat.mul (Nat.sub tail x.j2.a18) p.l1)) (Nat.mul (Nat.sub tail x.j3.a18) p.l2)) (Nat.mul (Nat.sub tail x.j4.a18) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a19 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a19 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a19 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a19 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a19) p.l0)) (Nat.mul (Nat.sub tail x.j2.a19) p.l1)) (Nat.mul (Nat.sub tail x.j3.a19) p.l2)) (Nat.mul (Nat.sub tail x.j4.a19) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a20 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a20 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a20 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a20 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a20) p.l0)) (Nat.mul (Nat.sub tail x.j2.a20) p.l1)) (Nat.mul (Nat.sub tail x.j3.a20) p.l2)) (Nat.mul (Nat.sub tail x.j4.a20) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a21 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a21 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a21 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a21 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a21) p.l0)) (Nat.mul (Nat.sub tail x.j2.a21) p.l1)) (Nat.mul (Nat.sub tail x.j3.a21) p.l2)) (Nat.mul (Nat.sub tail x.j4.a21) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a22 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a22 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a22 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a22 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a22) p.l0)) (Nat.mul (Nat.sub tail x.j2.a22) p.l1)) (Nat.mul (Nat.sub tail x.j3.a22) p.l2)) (Nat.mul (Nat.sub tail x.j4.a22) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a23 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a23 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a23 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a23 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a23) p.l0)) (Nat.mul (Nat.sub tail x.j2.a23) p.l1)) (Nat.mul (Nat.sub tail x.j3.a23) p.l2)) (Nat.mul (Nat.sub tail x.j4.a23) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a24 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a24 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a24 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a24 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a24) p.l0)) (Nat.mul (Nat.sub tail x.j2.a24) p.l1)) (Nat.mul (Nat.sub tail x.j3.a24) p.l2)) (Nat.mul (Nat.sub tail x.j4.a24) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a25 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a25 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a25 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a25 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a25) p.l0)) (Nat.mul (Nat.sub tail x.j2.a25) p.l1)) (Nat.mul (Nat.sub tail x.j3.a25) p.l2)) (Nat.mul (Nat.sub tail x.j4.a25) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a26 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a26 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a26 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a26 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a26) p.l0)) (Nat.mul (Nat.sub tail x.j2.a26) p.l1)) (Nat.mul (Nat.sub tail x.j3.a26) p.l2)) (Nat.mul (Nat.sub tail x.j4.a26) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a27 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a27 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a27 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a27 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a27) p.l0)) (Nat.mul (Nat.sub tail x.j2.a27) p.l1)) (Nat.mul (Nat.sub tail x.j3.a27) p.l2)) (Nat.mul (Nat.sub tail x.j4.a27) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a28 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a28 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a28 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a28 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a28) p.l0)) (Nat.mul (Nat.sub tail x.j2.a28) p.l1)) (Nat.mul (Nat.sub tail x.j3.a28) p.l2)) (Nat.mul (Nat.sub tail x.j4.a28) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a29 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a29 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a29 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a29 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a29) p.l0)) (Nat.mul (Nat.sub tail x.j2.a29) p.l1)) (Nat.mul (Nat.sub tail x.j3.a29) p.l2)) (Nat.mul (Nat.sub tail x.j4.a29) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a30 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a30 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a30 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a30 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a30) p.l0)) (Nat.mul (Nat.sub tail x.j2.a30) p.l1)) (Nat.mul (Nat.sub tail x.j3.a30) p.l2)) (Nat.mul (Nat.sub tail x.j4.a30) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a31 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a31 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a31 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a31 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a31) p.l0)) (Nat.mul (Nat.sub tail x.j2.a31) p.l1)) (Nat.mul (Nat.sub tail x.j3.a31) p.l2)) (Nat.mul (Nat.sub tail x.j4.a31) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a32 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a32 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a32 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a32 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a32) p.l0)) (Nat.mul (Nat.sub tail x.j2.a32) p.l1)) (Nat.mul (Nat.sub tail x.j3.a32) p.l2)) (Nat.mul (Nat.sub tail x.j4.a32) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a33 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a33 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a33 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a33 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a33) p.l0)) (Nat.mul (Nat.sub tail x.j2.a33) p.l1)) (Nat.mul (Nat.sub tail x.j3.a33) p.l2)) (Nat.mul (Nat.sub tail x.j4.a33) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a34 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a34 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a34 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a34 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a34) p.l0)) (Nat.mul (Nat.sub tail x.j2.a34) p.l1)) (Nat.mul (Nat.sub tail x.j3.a34) p.l2)) (Nat.mul (Nat.sub tail x.j4.a34) p.l3))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j1.a35 tail) p.h0)) (Nat.mul (Nat.sub x.j2.a35 tail) p.h1)) (Nat.mul (Nat.sub x.j3.a35 tail) p.h2)) (Nat.mul (Nat.sub x.j4.a35 tail) p.h3)) (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j1.a35) p.l0)) (Nat.mul (Nat.sub tail x.j2.a35) p.l1)) (Nat.mul (Nat.sub tail x.j3.a35) p.l2)) (Nat.mul (Nat.sub tail x.j4.a35) p.l3)))⟩

/-- Law means at shift `k = 2`. -/
def meanK2 (tail : Nat) (x : T5) (p : P5) : M := ⟨(mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a0 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a0 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a0 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a0) p.l0)) (Nat.mul (Nat.sub tail x.j3.a0) p.l1)) (Nat.mul (Nat.sub tail x.j4.a0) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a1 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a1 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a1 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a1) p.l0)) (Nat.mul (Nat.sub tail x.j3.a1) p.l1)) (Nat.mul (Nat.sub tail x.j4.a1) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a2 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a2 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a2 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a2) p.l0)) (Nat.mul (Nat.sub tail x.j3.a2) p.l1)) (Nat.mul (Nat.sub tail x.j4.a2) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a3 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a3 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a3 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a3) p.l0)) (Nat.mul (Nat.sub tail x.j3.a3) p.l1)) (Nat.mul (Nat.sub tail x.j4.a3) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a4 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a4 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a4 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a4) p.l0)) (Nat.mul (Nat.sub tail x.j3.a4) p.l1)) (Nat.mul (Nat.sub tail x.j4.a4) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a5 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a5 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a5 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a5) p.l0)) (Nat.mul (Nat.sub tail x.j3.a5) p.l1)) (Nat.mul (Nat.sub tail x.j4.a5) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a6 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a6 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a6 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a6) p.l0)) (Nat.mul (Nat.sub tail x.j3.a6) p.l1)) (Nat.mul (Nat.sub tail x.j4.a6) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a7 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a7 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a7 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a7) p.l0)) (Nat.mul (Nat.sub tail x.j3.a7) p.l1)) (Nat.mul (Nat.sub tail x.j4.a7) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a8 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a8 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a8 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a8) p.l0)) (Nat.mul (Nat.sub tail x.j3.a8) p.l1)) (Nat.mul (Nat.sub tail x.j4.a8) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a9 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a9 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a9 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a9) p.l0)) (Nat.mul (Nat.sub tail x.j3.a9) p.l1)) (Nat.mul (Nat.sub tail x.j4.a9) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a10 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a10 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a10 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a10) p.l0)) (Nat.mul (Nat.sub tail x.j3.a10) p.l1)) (Nat.mul (Nat.sub tail x.j4.a10) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a11 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a11 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a11 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a11) p.l0)) (Nat.mul (Nat.sub tail x.j3.a11) p.l1)) (Nat.mul (Nat.sub tail x.j4.a11) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a12 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a12 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a12 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a12) p.l0)) (Nat.mul (Nat.sub tail x.j3.a12) p.l1)) (Nat.mul (Nat.sub tail x.j4.a12) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a13 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a13 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a13 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a13) p.l0)) (Nat.mul (Nat.sub tail x.j3.a13) p.l1)) (Nat.mul (Nat.sub tail x.j4.a13) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a14 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a14 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a14 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a14) p.l0)) (Nat.mul (Nat.sub tail x.j3.a14) p.l1)) (Nat.mul (Nat.sub tail x.j4.a14) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a15 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a15 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a15 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a15) p.l0)) (Nat.mul (Nat.sub tail x.j3.a15) p.l1)) (Nat.mul (Nat.sub tail x.j4.a15) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a16 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a16 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a16 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a16) p.l0)) (Nat.mul (Nat.sub tail x.j3.a16) p.l1)) (Nat.mul (Nat.sub tail x.j4.a16) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a17 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a17 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a17 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a17) p.l0)) (Nat.mul (Nat.sub tail x.j3.a17) p.l1)) (Nat.mul (Nat.sub tail x.j4.a17) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a18 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a18 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a18 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a18) p.l0)) (Nat.mul (Nat.sub tail x.j3.a18) p.l1)) (Nat.mul (Nat.sub tail x.j4.a18) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a19 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a19 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a19 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a19) p.l0)) (Nat.mul (Nat.sub tail x.j3.a19) p.l1)) (Nat.mul (Nat.sub tail x.j4.a19) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a20 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a20 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a20 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a20) p.l0)) (Nat.mul (Nat.sub tail x.j3.a20) p.l1)) (Nat.mul (Nat.sub tail x.j4.a20) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a21 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a21 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a21 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a21) p.l0)) (Nat.mul (Nat.sub tail x.j3.a21) p.l1)) (Nat.mul (Nat.sub tail x.j4.a21) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a22 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a22 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a22 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a22) p.l0)) (Nat.mul (Nat.sub tail x.j3.a22) p.l1)) (Nat.mul (Nat.sub tail x.j4.a22) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a23 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a23 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a23 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a23) p.l0)) (Nat.mul (Nat.sub tail x.j3.a23) p.l1)) (Nat.mul (Nat.sub tail x.j4.a23) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a24 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a24 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a24 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a24) p.l0)) (Nat.mul (Nat.sub tail x.j3.a24) p.l1)) (Nat.mul (Nat.sub tail x.j4.a24) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a25 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a25 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a25 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a25) p.l0)) (Nat.mul (Nat.sub tail x.j3.a25) p.l1)) (Nat.mul (Nat.sub tail x.j4.a25) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a26 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a26 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a26 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a26) p.l0)) (Nat.mul (Nat.sub tail x.j3.a26) p.l1)) (Nat.mul (Nat.sub tail x.j4.a26) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a27 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a27 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a27 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a27) p.l0)) (Nat.mul (Nat.sub tail x.j3.a27) p.l1)) (Nat.mul (Nat.sub tail x.j4.a27) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a28 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a28 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a28 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a28) p.l0)) (Nat.mul (Nat.sub tail x.j3.a28) p.l1)) (Nat.mul (Nat.sub tail x.j4.a28) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a29 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a29 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a29 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a29) p.l0)) (Nat.mul (Nat.sub tail x.j3.a29) p.l1)) (Nat.mul (Nat.sub tail x.j4.a29) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a30 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a30 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a30 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a30) p.l0)) (Nat.mul (Nat.sub tail x.j3.a30) p.l1)) (Nat.mul (Nat.sub tail x.j4.a30) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a31 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a31 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a31 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a31) p.l0)) (Nat.mul (Nat.sub tail x.j3.a31) p.l1)) (Nat.mul (Nat.sub tail x.j4.a31) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a32 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a32 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a32 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a32) p.l0)) (Nat.mul (Nat.sub tail x.j3.a32) p.l1)) (Nat.mul (Nat.sub tail x.j4.a32) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a33 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a33 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a33 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a33) p.l0)) (Nat.mul (Nat.sub tail x.j3.a33) p.l1)) (Nat.mul (Nat.sub tail x.j4.a33) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a34 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a34 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a34 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a34) p.l0)) (Nat.mul (Nat.sub tail x.j3.a34) p.l1)) (Nat.mul (Nat.sub tail x.j4.a34) p.l2))), (mclamp (Nat.add (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j2.a35 tail) p.h0)) (Nat.mul (Nat.sub x.j3.a35 tail) p.h1)) (Nat.mul (Nat.sub x.j4.a35 tail) p.h2)) (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j2.a35) p.l0)) (Nat.mul (Nat.sub tail x.j3.a35) p.l1)) (Nat.mul (Nat.sub tail x.j4.a35) p.l2)))⟩

/-- Law means at shift `k = 3`. -/
def meanK3 (tail : Nat) (x : T5) (p : P5) : M := ⟨(mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a0 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a0 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a0) p.l0)) (Nat.mul (Nat.sub tail x.j4.a0) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a1 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a1 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a1) p.l0)) (Nat.mul (Nat.sub tail x.j4.a1) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a2 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a2 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a2) p.l0)) (Nat.mul (Nat.sub tail x.j4.a2) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a3 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a3 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a3) p.l0)) (Nat.mul (Nat.sub tail x.j4.a3) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a4 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a4 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a4) p.l0)) (Nat.mul (Nat.sub tail x.j4.a4) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a5 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a5 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a5) p.l0)) (Nat.mul (Nat.sub tail x.j4.a5) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a6 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a6 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a6) p.l0)) (Nat.mul (Nat.sub tail x.j4.a6) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a7 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a7 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a7) p.l0)) (Nat.mul (Nat.sub tail x.j4.a7) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a8 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a8 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a8) p.l0)) (Nat.mul (Nat.sub tail x.j4.a8) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a9 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a9 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a9) p.l0)) (Nat.mul (Nat.sub tail x.j4.a9) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a10 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a10 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a10) p.l0)) (Nat.mul (Nat.sub tail x.j4.a10) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a11 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a11 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a11) p.l0)) (Nat.mul (Nat.sub tail x.j4.a11) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a12 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a12 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a12) p.l0)) (Nat.mul (Nat.sub tail x.j4.a12) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a13 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a13 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a13) p.l0)) (Nat.mul (Nat.sub tail x.j4.a13) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a14 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a14 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a14) p.l0)) (Nat.mul (Nat.sub tail x.j4.a14) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a15 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a15 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a15) p.l0)) (Nat.mul (Nat.sub tail x.j4.a15) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a16 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a16 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a16) p.l0)) (Nat.mul (Nat.sub tail x.j4.a16) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a17 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a17 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a17) p.l0)) (Nat.mul (Nat.sub tail x.j4.a17) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a18 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a18 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a18) p.l0)) (Nat.mul (Nat.sub tail x.j4.a18) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a19 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a19 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a19) p.l0)) (Nat.mul (Nat.sub tail x.j4.a19) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a20 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a20 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a20) p.l0)) (Nat.mul (Nat.sub tail x.j4.a20) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a21 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a21 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a21) p.l0)) (Nat.mul (Nat.sub tail x.j4.a21) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a22 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a22 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a22) p.l0)) (Nat.mul (Nat.sub tail x.j4.a22) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a23 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a23 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a23) p.l0)) (Nat.mul (Nat.sub tail x.j4.a23) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a24 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a24 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a24) p.l0)) (Nat.mul (Nat.sub tail x.j4.a24) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a25 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a25 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a25) p.l0)) (Nat.mul (Nat.sub tail x.j4.a25) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a26 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a26 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a26) p.l0)) (Nat.mul (Nat.sub tail x.j4.a26) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a27 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a27 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a27) p.l0)) (Nat.mul (Nat.sub tail x.j4.a27) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a28 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a28 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a28) p.l0)) (Nat.mul (Nat.sub tail x.j4.a28) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a29 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a29 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a29) p.l0)) (Nat.mul (Nat.sub tail x.j4.a29) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a30 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a30 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a30) p.l0)) (Nat.mul (Nat.sub tail x.j4.a30) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a31 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a31 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a31) p.l0)) (Nat.mul (Nat.sub tail x.j4.a31) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a32 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a32 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a32) p.l0)) (Nat.mul (Nat.sub tail x.j4.a32) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a33 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a33 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a33) p.l0)) (Nat.mul (Nat.sub tail x.j4.a33) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a34 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a34 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a34) p.l0)) (Nat.mul (Nat.sub tail x.j4.a34) p.l1))), (mclamp (Nat.add (Nat.add (Nat.mul 100000000 tail) (Nat.mul (Nat.sub x.j3.a35 tail) p.h0)) (Nat.mul (Nat.sub x.j4.a35 tail) p.h1)) (Nat.add (Nat.add 0 (Nat.mul (Nat.sub tail x.j3.a35) p.l0)) (Nat.mul (Nat.sub tail x.j4.a35) p.l1)))⟩

def emK0 (t : TB) (p : P5) : EM := ⟨meanK0 t.tail t.t000 p, meanK0 t.tail t.t001 p, meanK0 t.tail t.t010 p, meanK0 t.tail t.t011 p, meanK0 t.tail t.t100 p, meanK0 t.tail t.t101 p, meanK0 t.tail t.t110 p, meanK0 t.tail t.t111 p⟩

def emK1 (t : TB) (p : P5) : EM := ⟨meanK1 t.tail t.t000 p, meanK1 t.tail t.t001 p, meanK1 t.tail t.t010 p, meanK1 t.tail t.t011 p, meanK1 t.tail t.t100 p, meanK1 t.tail t.t101 p, meanK1 t.tail t.t110 p, meanK1 t.tail t.t111 p⟩

def emK2 (t : TB) (p : P5) : EM := ⟨meanK2 t.tail t.t000 p, meanK2 t.tail t.t001 p, meanK2 t.tail t.t010 p, meanK2 t.tail t.t011 p, meanK2 t.tail t.t100 p, meanK2 t.tail t.t101 p, meanK2 t.tail t.t110 p, meanK2 t.tail t.t111 p⟩

def emK3 (t : TB) (p : P5) : EM := ⟨meanK3 t.tail t.t000 p, meanK3 t.tail t.t001 p, meanK3 t.tail t.t010 p, meanK3 t.tail t.t011 p, meanK3 t.tail t.t100 p, meanK3 t.tail t.t101 p, meanK3 t.tail t.t110 p, meanK3 t.tail t.t111 p⟩

def emK (k : Nat) (t : TB) (p : P5) : EM := match k with
  | 0 => emK0 t p
  | 1 => emK1 t p
  | 2 => emK2 t p
  | _ => emK3 t p

/-- The table at the largest `low ≤ fl`. -/
def pick (fl : Nat) (d : TB) : List TB → TB
  | [] => d
  | t :: rest => match Nat.ble t.low fl with
    | true => pick fl t rest
    | false => d

/-- One `(d, w)` box `[l, h] × [d, t]` at `v = V`, shift `k`, `P(Y = 0) ≤ A/S`; split on failure. -/
def blk (E : Endpoint) (k V A : Nat) (p : P5) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, l, h, d, t =>
    match pick (Nat.sub (Nat.add 100 (Nat.add V l)) (Nat.add t 1)) E.tab0 E.tabs with
    | TB.mk lw tl x0 x1 x2 x3 x4 x5 x6 x7 =>
    match emK k (TB.mk lw tl x0 x1 x2 x3 x4 x5 x6 x7) p with
    | EM.mk f0 f1 f2 f3 f4 f5 f6 f7 =>
    let e := EM.mk f0 f1 f2 f3 f4 f5 f6 f7
    let p0 := Nat.max E.pmin (Nat.add 100 (Nat.add V l))
    let p1 := Nat.max E.pmin (Nat.add 100 (Nat.add V h))
    match trial V A l h d t (Nat.blt (Nat.add V l) E.lowT) (Hf E p0) (Hf E p1) E.e1 E.e2 E.pmin e with
    | true => true
    | false =>
      match Nat.ble (Nat.sub h l) 1 && Nat.ble (Nat.sub t d) 1 with
      | true => false
      | false =>
        match Nat.blt (Nat.sub t d) (Nat.sub h l) with
        | true => let m := Nat.div (Nat.add h l) 2
                  blk E k V A p fuel l m d t && blk E k V A p fuel m h d t
        | false => let m := Nat.div (Nat.add t d) 2
                   blk E k V A p fuel l h d m && blk E k V A p fuel l h m t

/-- All `w`-pieces (consecutive breakpoints), each with `d ∈ [0, 1]`. -/
def pieces (E : Endpoint) (k V A : Nat) (p : P5) : List Nat → Bool
  | a :: b :: rest => blk E k V A p 17 a b 0 100 && pieces E k V A p (b :: rest)
  | _ => true

/-- Insert into an ascending list (duplicates kept). -/
def insAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => match Nat.ble x y with
    | true => x :: y :: l
    | false => y :: insAsc x l

/-- Insert `x` if `0 < x < e`. -/
def insC (x e : Nat) (l : List Nat) : List Nat :=
  match Nat.blt 0 x && Nat.blt x e with
  | true => insAsc x l
  | false => l

/-- Breakpoints of `w ∈ [0, min(2, pmax − 1 − v)]` at `pmin − 1 − v`, `2 − v`, `1`. -/
def bpts (E : Endpoint) (V : Nat) : List Nat :=
  let e := Nat.min 200 (Nat.sub E.pmax (Nat.add 100 V))
  insC (Nat.sub E.pmin (Nat.add 100 V)) e (insC (Nat.sub 200 V) e (insC 100 e [0, e]))

/-- All shifts `k` with `100(k+1) + iu ≤ pmax`; `P(Y = 0) ≤ h₀` only at `k = 0`. -/
def kloop (E : Endpoint) (iu : Nat) (p : P5) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, k => match Nat.ble (Nat.add (Nat.mul 100 (Nat.add k 1)) iu) E.pmax with
    | false => true
    | true =>
      pieces E k (Nat.add (Nat.mul 100 k) iu) (cond (Nat.beq k 0) p.h0 0) p
          (bpts E (Nat.add (Nat.mul 100 k) iu)) &&
        kloop E iu p fuel (Nat.add k 1)

/-- `C(n, j)` for `j ≤ 4`. -/
def ch4 (n j : Nat) : Nat := match j with
  | 0 => 1
  | 1 => n
  | 2 => Nat.div (Nat.mul n (Nat.sub n 1)) 2
  | 3 => Nat.div (Nat.mul (Nat.mul n (Nat.sub n 1)) (Nat.sub n 2)) 6
  | _ => Nat.div (Nat.mul (Nat.mul (Nat.mul n (Nat.sub n 1)) (Nat.sub n 2)) (Nat.sub n 3)) 24

/-- Binomial enclosure of `S·P(Bin(n, iu/(100 n)) = j)`: `(⌈v/D⌉, ⌊v/D⌋)`,
`v = S·C(n,j)·iu^j·(100n − iu)^(n−j)`, `D = (100 n)^n` (and `0` for `j > n`). -/
def binNum (n iu j : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.mul 100000000 (ch4 n j)) (Nat.pow iu j))
    (Nat.pow (Nat.sub (Nat.mul 100 n) iu) (Nat.sub n j))

def probsB (n iu : Nat) : P5 :=
  let D := Nat.pow (Nat.mul 100 n) n
  let v0 := binNum n iu 0
  let v1 := binNum n iu 1
  let v2 := binNum n iu 2
  let v3 := binNum n iu 3
  let v4 := binNum n iu 4
  ⟨Nat.div (Nat.add v0 (Nat.sub D 1)) D, Nat.div (Nat.add v1 (Nat.sub D 1)) D,
   Nat.div (Nat.add v2 (Nat.sub D 1)) D, Nat.div (Nat.add v3 (Nat.sub D 1)) D,
   Nat.div (Nat.add v4 (Nat.sub D 1)) D,
   Nat.div v0 D, Nat.div v1 D, Nat.div v2 D, Nat.div v3 D, Nat.div v4 D⟩

/-- `n!` -/
def fct : Nat → Nat
  | 0 => 1
  | n+1 => Nat.mul (n+1) (fct n)

/-- `iu^j · 100^(24−j) · 24!/j!`, the `j`-th Taylor term of `e^(−iu/100)` times `100^24 · 24!`. -/
def tay (iu j : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.pow iu j) (Nat.pow 100 (Nat.sub 24 j)))
    (Nat.div 620448401733239439360000 (fct j))

/-- Even and odd parts of the degree-24 Taylor sum. -/
def tayE (iu : Nat) : Nat :=
  (List.range 13).foldl (fun s i => Nat.add s (tay iu (Nat.mul 2 i))) 0
def tayO (iu : Nat) : Nat :=
  (List.range 12).foldl (fun s i => Nat.add s (tay iu (Nat.add (Nat.mul 2 i) 1))) 0

/-- Poisson enclosure of `S·P(Poi(iu/100) = j)`: with `a` the degree-24 partial sum of
`e^(−iu/100)` and `v` its last term, `(⌈S·a·f⌉, ⌊S·(a − v)·f⌋)`, `f = iu^j/(100^j j!)`. -/
def poiHi (aN iu j : Nat) : Nat :=
  let num := Nat.mul (Nat.mul 100000000 (Nat.pow iu j)) aN
  let den := Nat.mul (Nat.mul (Nat.pow 100 j) (fct j))
    (Nat.mul (Nat.pow 100 24) 620448401733239439360000)
  Nat.div (Nat.add num (Nat.sub den 1)) den
def poiLo (aN iu j : Nat) : Nat :=
  let num := Nat.mul (Nat.mul 100000000 (Nat.pow iu j)) aN
  let den := Nat.mul (Nat.mul (Nat.pow 100 j) (fct j))
    (Nat.mul (Nat.pow 100 24) 620448401733239439360000)
  Nat.div num den

def probsP (iu : Nat) : P5 :=
  let aN := Nat.sub (tayE iu) (tayO iu)
  let bN := Nat.sub aN (Nat.pow iu 24)
  ⟨poiHi aN iu 0, poiHi aN iu 1, poiHi aN iu 2, poiHi aN iu 3, poiHi aN iu 4,
   poiLo bN iu 0, poiLo bN iu 1, poiLo bN iu 2, poiLo bN iu 3, poiLo bN iu 4⟩

/-- Probability bounds of the law node `n` (`0` = Poisson) at `s = iu/100`. -/
def probs (n iu : Nat) : P5 := match n with
  | 0 => probsP iu
  | _ => probsB n iu

/-- **One chunk**: every chamber of the law node `(n, s = iu/100)` at endpoint data `E` passes. -/
def lawOK (E : Endpoint) (n iu : Nat) : Bool :=
  (Nat.beq n 0 || Nat.ble iu (Nat.mul 100 n)) &&
    kloop E iu (probs n iu) (Nat.add (Nat.div E.pmax 100) 2) 0

/-- A nonmixed endpoint of the draft's table (rationals as `num/den`), with the flat/ramp flag. -/
structure Spec where
  (bN bD rN rD WN WD capN capD betaN betaD : Nat) (ramp : Bool)

/-- The 21 nonmixed endpoints in the draft's order (`ext_panels.jobs(False)`). -/
def specs : List Spec := [
  ⟨1, 1, 0, 1, 0, 1, 1, 1, 53, 100, false⟩,
  ⟨11, 40, 0, 1, 0, 1, 2, 5, 509, 1000, false⟩,
  ⟨2, 5, 0, 1, 0, 1, 2, 5, 509, 1000, false⟩,
  ⟨1, 5, 1, 10, 3, 50, 2, 5, 53, 100, true⟩,
  ⟨17, 50, 17, 100, 17, 200, 2, 5, 53, 100, true⟩,
  ⟨11, 40, 163, 1000, 49, 500, 2, 5, 53, 100, false⟩,
  ⟨3, 10, 163, 1000, 49, 500, 2, 5, 53, 100, false⟩,
  ⟨3, 10, 9, 50, 21, 200, 2, 5, 53, 100, false⟩,
  ⟨33, 100, 9, 50, 21, 200, 2, 5, 53, 100, false⟩,
  ⟨33, 100, 1, 5, 243, 2000, 2, 5, 53, 100, false⟩,
  ⟨71, 200, 1, 5, 243, 2000, 2, 5, 53, 100, false⟩,
  ⟨71, 200, 1, 5, 31, 250, 2, 5, 53, 100, false⟩,
  ⟨2, 5, 1, 5, 31, 250, 2, 5, 53, 100, false⟩,
  ⟨2, 5, 1, 5, 389, 4000, 1, 2, 53, 100, false⟩,
  ⟨1, 2, 1, 5, 23, 250, 1, 2, 53, 100, false⟩,
  ⟨1, 2, 1, 5, 23, 250, 3, 5, 53, 100, false⟩,
  ⟨3, 5, 1, 5, 159, 2000, 3, 5, 53, 100, false⟩,
  ⟨3, 5, 1, 5, 159, 2000, 1, 1, 53, 100, false⟩,
  ⟨9, 10, 1, 5, 79, 2000, 1, 1, 53, 100, false⟩,
  ⟨9, 10, 1, 8, 9, 200, 1, 1, 53, 100, false⟩,
  ⟨1, 1, 1, 8, 7, 200, 1, 1, 53, 100, false⟩]

end Reservations.Exterior.CertKernel
