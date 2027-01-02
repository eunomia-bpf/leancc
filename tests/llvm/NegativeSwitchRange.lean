import Solver.Llvm.Semantics

/-! Negative soundness tests for `switch` case values the extractor must
never hand the evaluator: a case value is a 64-bit word, so a value
below `0` or above `2^64 - 1` names no selector. The extractor rejects
such literals at their selector width (see
`test_negative_switch_range.py`); this suite pins the evaluator side of
the boundary that remains, so a case value outside the word range can
never be produced by a `Term.switch` the extractor emits, and the
untampered in-range cases dispatch as before. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A case value of `2^64` masks to 0 under `mask 64`, so it would
-- dispatch on a selector reading 0: exactly the wrap the extractor
-- rejects, which is why only in-range cases ever reach `finish`.
#guard (match finish empty (.i 32) (.switch (.int 32 0) "d" [⟨2 ^ 64, "zero"⟩]) with
  | some (.jump "zero") => true | _ => false)
-- The untampered zero case still wins over the default.
#guard (match finish empty (.i 32) (.switch (.int 32 0) "d" [⟨0, "zero"⟩]) with
  | some (.jump "zero") => true | _ => false)
-- The largest in-range case value still dispatches.
#guard (match finish empty (.i 32)
    (.switch (.int 64 (2 ^ 64 - 1)) "d" [⟨2 ^ 64 - 1, "top"⟩]) with
  | some (.jump "top") => true | _ => false)
-- A case value below the word range masks onto a large word; the
-- extractor rejects the literal, so only an in-range negative spelling
-- (e.g. `i8 -1` → case 255) ever reaches dispatch.
#guard (match finish empty (.i 32) (.switch (.int 64 (-1)) "d" [⟨-1, "neg"⟩]) with
  | some (.jump "neg") => true | _ => false)
