import CriticalCounting.Fourier.SwitchWitness

open Finset

namespace CriticalCounting.Fourier.Switch

theorem freeSet_writePatch {n : ℕ} (r : Partial n) (p : Patch n) :
    freeSet (writePatch r p) = freeSet r \ (p.map Prod.fst).toFinset := by
  ext i
  simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    List.mem_toFinset]
  rw [writePatch_eq, ← patchValue_none_iff]
  cases h : patchValue p i <;> simp

structure PrefixWitness {n : ℕ} (F : Formula n) (r : Partial n) (j : ℕ) where
  records : List Batch
  ps : List (Patch n)
  zs : List (Patch n)
  trace : CertifiedTrace F r records ps zs
  wellFormed : RecordsWellFormed records
  noRepeat : (zs.flatten.map Prod.fst).Nodup
  exactSize : recordSize records = zs.flatten.length
  lower : j ≤ recordSize records
  upper : recordSize records ≤ j+1

def PrefixWitness.empty {n : ℕ} (F : Formula n) (r : Partial n) : PrefixWitness F r 0 :=
  ⟨[],[],[],CertifiedTrace.nil r,by simp [RecordsWellFormed],by simp,rfl,by decide,by decide⟩

noncomputable def prepend_prefix {n : ℕ} (F : Formula n) {r : Partial n} {c : Clause n}
    {p : Patch n} {b : Batch} {j : ℕ}
    (hsel : firstOpen r F = some c) (hnd : (c.map Prod.fst).Nodup)
    (hp : p.map Prod.fst = BatchChoice r c)
    (hread : readBatch c b = some p) (hLen : b.length = p.length)
    (hb : b ≠ [] ∧ ∀ x ∈ b, x.1 < 2) (w : PrefixWitness F (writePatch r p) j) :
    PrefixWitness F r (b.length + j) := by
  refine ⟨b :: w.records, p :: w.ps, falsifyPatch r c :: w.zs,
    step_certifies F hsel hnd hp hread w.trace, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hb
    · exact w.wellFormed v hv
  · simp only [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨?_,w.noRepeat,?_⟩
    · rw [falsifyPatch_support]
      exact BatchChoice_nodup r c hnd
    · intro i hi v htail eq
      subst v
      have hfree := w.trace.fresh i htail
      have hn := (patchValue_none_iff p i).1 (writePatch_none hfree).1
      apply hn
      rwa [hp, ← falsifyPatch_support]
  · have hz : (falsifyPatch r c).length = p.length := by
      have hh := congrArg List.length ((falsifyPatch_support r c).trans hp.symm)
      simpa only [List.length_map] using hh
    simp only [recordSize, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
    rw [show (w.records.map List.length).sum = w.zs.flatten.length from w.exactSize, hLen, hz]
  · exact Nat.add_le_add_left w.lower b.length
  · change b.length + recordSize w.records ≤ b.length + j + 1
    have := w.upper
    omega

/-- The first prefix crossing j queries has j or j+1 queries. All batches
belong to the same canonical run, and carry a verified switching trace. -/
theorem canonical_prefix {n : ℕ} (F : Formula n)
    (hw : ∀ c ∈ F, c.length ≤ 2 ∧ (c.map Prod.fst).Nodup)
    (fuel : ℕ) (r : Partial n) (hj : ℕ) (hdepth : hj ≤ (canonical F fuel r).depth) :
    Nonempty (PrefixWitness F r hj) := by
  classical
  induction fuel generalizing r hj with
  | zero =>
    have eq : hj = 0 := by simpa [canonical, DecisionTree.depth] using hdepth
    subst hj
    exact ⟨PrefixWitness.empty F r⟩
  | succ fuel ih =>
    by_cases h0 : hj = 0
    · subst hj
      exact ⟨PrefixWitness.empty F r⟩
    cases hsel : firstOpen r F with
    | none =>
      have hz : hj = 0 := by simpa [canonical, hsel, DecisionTree.depth] using hdepth
      exact False.elim (h0 hz)
    | some c =>
      obtain ⟨pre,post,hF,_,_⟩ := firstOpen_some r F c hsel
      have hc : c ∈ F := by rw [hF]; simp
      obtain ⟨hlen,hnd⟩ := hw c hc
      cases hbatch : BatchChoice r c with
      | nil =>
        have hz : hj = 0 := by simpa [canonical, hsel, hbatch, DecisionTree.depth] using hdepth
        exact False.elim (h0 hz)
      | cons i is =>
        have hn : (i::is).Nodup := hbatch ▸ BatchChoice_nodup r c hnd
        obtain ⟨p,hp,hd⟩ := batch_longest (i::is) hn (canonical F fuel) r
        have hp' : p.map Prod.fst = BatchChoice r c := hp.trans hbatch.symm
        obtain ⟨b,hread,hs,hi⟩ := readBatch_exists c p (fun v hv => by
          rw [hp'] at hv
          obtain ⟨q,hq,_⟩ := (mem_BatchChoice r c v).mp hv
          exact List.mem_map.mpr ⟨(v,q),hq,rfl⟩)
        have hbl : b.length = (i::is).length := by
          simpa only [hs, List.length_map] using congrArg List.length hp
        have hbpos : 0 < b.length := by simp [hbl]
        have hb2 : b.length ≤ 2 := hbl.trans_le
          ((congrArg List.length hbatch).symm.trans_le ((BatchChoice_length_le r c).trans hlen))
        have hb : b ≠ [] ∧ ∀ q ∈ b, q.1 < 2 := by
          refine ⟨(fun h => by simp [h] at hbpos), fun q hq => (hi q hq).trans_le hlen⟩
        have hd' : hj ≤ b.length + (canonical F fuel (writePatch r p)).depth := by
          simpa only [canonical,hsel,hbatch,hd, ← hbl] using hdepth
        by_cases hshort : hj ≤ b.length
        · let w := prepend_prefix F hsel hnd hp' hread hs hb (PrefixWitness.empty F (writePatch r p))
          refine ⟨⟨w.records,w.ps,w.zs,w.trace,w.wellFormed,w.noRepeat,w.exactSize,?_,?_⟩⟩
          · simpa [w, prepend_prefix, PrefixWitness.empty, recordSize] using hshort
          · have he : recordSize w.records = b.length := by
              simp [w, prepend_prefix, PrefixWitness.empty, recordSize]
            rw [he]
            omega
        · have hh : hj - b.length ≤ (canonical F fuel (writePatch r p)).depth := by omega
          obtain ⟨w⟩ := ih (writePatch r p) (hj - b.length) hh
          have heq : b.length + (hj - b.length) = hj := by omega
          exact ⟨heq ▸ prepend_prefix F hsel hnd hp' hread hs hb w⟩

end CriticalCounting.Fourier.Switch
