import Lean.Elab.Term

/-! ## Compact notation for the optional table witnesses

The elaborator expands a hexadecimal literal into a natural number.
Every expanded word is checked against the original table in the kernel.
-/

open Lean Elab Term

elab "word272%" n:num : term => do
  let m := n.getNat
  let mut a := 0
  for k in [:65] do
    let d := (m >>> (32*(64-k))) &&& 4294967295
    a := (a <<< 272) + d
  return mkRawNatLit a
