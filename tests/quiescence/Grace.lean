import Solver.Certificate.Reclamation

open Solver.Core Solver.Machine Solver.EndToEnd.Quiescence

variable {base : Platform} {d : DeviceSpec}

/-- Both caches may still hold the region. One flush closes every later trace. -/
example (s u : DMA.State base d) (r : Region) (tr : Trace) (revoked : Revoked s r)
    (noRefs : ∀ c p, r p = true → p ∉ s.memorySys.refs c)
    (idle : s.iommu.outstanding = [])
    (later : Steps (DMA.machine base d) (DMA.flushAll s) tr u) :
    DMA.Isolated u r ∧ ∀ l ∈ tr, DMA.Avoids r l := by
  have flush : (DMA.machine base d).step s .tau (DMA.flushAll s) := DMA.Step.flushCaches s
  have first : Run (DMA.machine base d) s [s, DMA.flushAll s] (DMA.flushAll s) :=
    .step flush (.refl _)
  have done := no_access_after_grace first (.refl _) revoked
    (fun c p hp => ⟨s, by simp, noRefs c p hp⟩)
    (fun c v p _ => ⟨DMA.flushAll s, by simp, by simp [tlb, DMA.flushAll]⟩)
    (fun k v a _ => ⟨DMA.flushAll s, by simp, by simp [iotlb, DMA.flushAll]⟩)
    (fun k p _ => ⟨DMA.flushAll s, by simp, by simp [pins, DMA.flushAll, idle]⟩)
    later
  exact ⟨done.1, done.2.1⟩

/-- Revoking the mapping alone does not stop a cached translation. -/
example (s : DMA.State base d) (c : CpuId) (v : CpuVA) (p : PhysAddr) (r : Region)
    (stale : MMU.hitRange (s.cpus c).tlb v p 1 = true) :
    ∃ t l, (DMA.machine base d).step (DMA.revokeRegion s r) l t ∧
      l = .vis (.memRead c .normal p 1 (DMA.readLE s.memory p 1) .none) :=
  ⟨_, _, DMA.Step.cpuRead (DMA.revokeRegion s r) c v p 1 stale, rfl⟩
