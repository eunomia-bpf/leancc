import Solver.Conformance

/-! Standalone generic solver command (`klean-solve` / `klean solve`). -/
namespace Solver.CLI

def usage : String :=
  String.intercalate "\n" [
    "usage: klean-solve <flow|cache|protocol|asm|linked|equiv|conformance> [ARGS...]",
    "  flow [args...]         Run the generic Flow invariant solver (solver/flow/solve.py)",
    "  flow --work-dir IR --cutpoints FILE [--snapshot-build DIR]   Check SSA invariants and budgets",
    "  flow scc [args...]     Infer and replay call graph summaries over LLVM IR",
    "  flow calls [args...]   Close direct call chains against linked SSA execution",
    "  flow resource [args...]  Infer and replay nested counter summaries over LLVM IR",
    "  cache [args...]        Run incremental cached Flow replay (solver/flow/cache.py)",
    "  protocol PACK --ir FILE   Check callback bounds, Flow and reader drain",
    "  asm [args...]          Replay inline assembly and report remaining obligations (solver/isa/discharge.py)",
    "  asm --linked ELF --json FILE [--load-bias N] [--ssa-dir IR]   Check x86-64 control flow and pair memory effects",
    "  linked --user-copy ELF --pack FILE --work-dir DIR   Check repeated byte copies and fault fixups",
  "  linked --shadow ELF --work-dir DIR   Check interrupt admission around x86-64 IF updates and STI; HLT",
  "  linked ELF --continuation-writes --work-dir DIR   Replay stores from direct call continuations",
    "  linked ELF --work-dir DIR   Replay sequential write exclusion on linked x86-64 ranges",
    "  equiv [args...]        Replay structural relational and Flow certificates (solver/llvm/equiv.py)",
    "  conformance [out.json] Emit verified conformance test vectors"
  ]

private def resolveRoot (cwd : System.FilePath) : IO System.FilePath := do
  match (← IO.getEnv "KLEAN_ROOT") with
  | some p => if p.isEmpty then return cwd else return ⟨p⟩
  | none => return cwd

private def runPython (root : System.FilePath) (script : System.FilePath)
    (args : List String) : IO UInt32 := do
  let full := root / script
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #[toString full] ++ args.toArray
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  child.wait

def run (cwd : System.FilePath) (args : List String) : IO UInt32 := do
  let root ← resolveRoot cwd
  match args with
  | [] | ["-h"] | ["--help"] | ["help"] =>
      IO.println usage
      return 0
  | "flow" :: "calls" :: rest =>
      runPython root ("solver" / "flow" / "call_closure.py") rest
  | "flow" :: "scc" :: rest =>
      runPython root ("solver" / "flow" / "scc_summary.py") rest
  | "flow" :: "resource" :: rest =>
      runPython root ("solver" / "flow" / "resource_tx.py") rest
  | "flow" :: rest =>
      runPython root ("solver" / "flow" / "solve.py") rest
  | "cache" :: rest =>
      runPython root ("solver" / "flow" / "cache.py") rest
  | "protocol" :: rest =>
      runPython root ("solver" / "flow" / "protocol.py") rest
  | "asm" :: rest =>
      runPython root ("solver" / "isa" / "discharge.py") rest
  | "linked" :: "--user-copy" :: rest =>
      runPython root ("solver" / "isa" / "user_copy.py") rest
  | "linked" :: "--shadow" :: rest =>
      runPython root ("solver" / "isa" / "shadow.py") rest
  | "linked" :: rest =>
      runPython root ("solver" / "isa" / "linked.py") rest
  | "equiv" :: rest =>
      runPython root ("solver" / "llvm" / "equiv.py") rest
  | "conformance" :: rest =>
      let json := Klean.Conformance.vectorsJsonText
      match rest with
      | [] => IO.println json; return 0
      | outPath :: _ => IO.FS.writeFile outPath (json ++ "\n"); return 0
  | cmd :: _ =>
      IO.eprintln s!"klean-solve: unknown subcommand '{cmd}'"
      IO.eprintln usage
      return 2

end Solver.CLI

