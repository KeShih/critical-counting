import CriticalCounting.Fourier.SwitchTree
import CriticalCounting.Fourier.SwitchTrace
import CriticalCounting.Fourier.SwitchTags

namespace CriticalCounting.Fourier.Switch

theorem batch_longest {n : ℕ} (s : List (Fin n)) (hnd : s.Nodup)
    (next : Partial n → DecisionTree n) (r : Partial n) :
    ∃ p : Patch n, p.map Prod.fst = s ∧
      (runBatch s next r).depth = s.length + (next (writePatch r p)).depth := by
  induction s generalizing r with
  | nil => exact ⟨[],rfl,by simp [runBatch, writePatch]⟩
  | cons i s ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hnd
    let L := (runBatch s next (setBit r i false)).depth
    let R := (runBatch s next (setBit r i true)).depth
    let b : Bool := decide (L ≤ R)
    have hm : max L R = (runBatch s next (setBit r i b)).depth := by
      by_cases h : L ≤ R
      · rw [max_eq_right h]
        simp [b, h, R]
      · rw [max_eq_left (Nat.le_of_not_ge h)]
        simp [b, h, L]
    obtain ⟨p,hp,hd⟩ := ih hn (setBit r i b)
    refine ⟨(i,b)::p, by simp [hp], ?_⟩
    have hw : writePatch (setBit r i b) p = writePatch r ((i,b)::p) := by
      change writePatch (writePatch r [(i,b)]) p = _
      rw [writePatch_comm r [(i,b)] p (fun v => by
        by_cases hv : v = i
        · subst v
          exact Or.inr ((patchValue_none_iff p i).2 (by simp [hp, hi]))
        · exact Or.inl ((patchValue_none_iff [(i,b)] v).2 (by simp [hv])))]
      rfl
    change max L R + 1 = _
    rw [hm, hd, hw, List.length_cons]
    omega

/-- Any patch whose variables occur in a clause admits a positional record
of the same length, with every position less than the width of the clause. -/
theorem readBatch_exists {n : ℕ} (c : Clause n) (p : Patch n)
    (h : ∀ i ∈ p.map Prod.fst, i ∈ c.map Prod.fst) :
    ∃ b : Batch, readBatch c b = some p ∧ b.length = p.length ∧
      ∀ x ∈ b, x.1 < c.length := by
  induction p with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons q ps ih =>
    rcases q with ⟨i,b⟩
    obtain ⟨l, hl, hi⟩ := List.mem_map.mp (h i (by simp))
    obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp hl
    obtain ⟨tail,ht,he,hn⟩ := ih (fun v hv => h v (by simp [hv]))
    refine ⟨(j,b)::tail, ?_, by simp [he], ?_⟩
    · simp [readBatch, List.getElem?_eq_getElem hj, hget, ht, hi]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hj
      · exact hn x hx


def falsifyPatch {n : ℕ} (r : Partial n) (c : Clause n) : Patch n :=
  (c.filter fun l => r l.1 == none).map fun l => (l.1, !l.2)

theorem falsifyPatch_support {n : ℕ} (r : Partial n) (c : Clause n) :
    (falsifyPatch r c).map Prod.fst = BatchChoice r c := by
  simp [falsifyPatch, BatchChoice, List.map_map, Function.comp_def]

theorem patchValue_of_mem {n : ℕ} (p : Patch n) (i : Fin n) (b : Bool)
    (hnd : (p.map Prod.fst).Nodup) (hm : (i,b) ∈ p) :
    patchValue p i = some b := by
  induction p with
  | nil => contradiction
  | cons a ps ih =>
    rcases a with ⟨j,c⟩
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with eq | hm
    · cases eq
      simp [patchValue, writePatch]
    · have hj : i ≠ j := by
        intro eq
        apply hnd'.1
        exact List.mem_map.mpr ⟨(i,b),hm,eq⟩
      simpa [patchValue, writePatch, hj] using ih hnd'.2 hm

theorem falsifyPatch_value {n : ℕ} (r : Partial n) (c : Clause n)
    (hnd : (c.map Prod.fst).Nodup) (l : Literal n) (hl : l ∈ c) (hf : r l.1 = none) :
    patchValue (falsifyPatch r c) l.1 = some (!l.2) := by
  apply patchValue_of_mem
  · rw [falsifyPatch_support]
    exact BatchChoice_nodup r c hnd
  · exact List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [hf]⟩,rfl⟩

theorem step_certifies {n : ℕ} (F : Formula n) {r : Partial n} {c : Clause n}
    {p : Patch n} {b : Batch} {bs : List Batch} {ps zs : List (Patch n)}
    (hopen : firstOpen r F = some c)
    (hnd : (c.map Prod.fst).Nodup)
    (hp : p.map Prod.fst = BatchChoice r c)
    (hread : readBatch c b = some p)
    (hrest : CertifiedTrace F (writePatch r p) bs ps zs) :
    CertifiedTrace F r (b::bs) (p::ps) (falsifyPatch r c::zs) := by
  obtain ⟨pre,post,hF,hprior,hcur⟩ := firstOpen_some r F c hopen
  apply CertifiedTrace.cons hF hprior hcur hread ?_ ?_ (falsifyPatch_value r c hnd) hrest
  · intro i
    rw [hp, falsifyPatch_support]
  · intro i hi
    rw [falsifyPatch_support] at hi
    obtain ⟨b,hm,hf⟩ := (mem_BatchChoice r c i).mp hi
    exact hf

end CriticalCounting.Fourier.Switch
