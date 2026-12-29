import CritFPTAS.engaDefsEng

/-!
# enga node `engA_size_le` (Node E-BITS: output size of Engine A)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.engA_size_le` (v1);
its type is `P_engA_size_le` (`engaDefsEng.lean`). Proved here as `N.engA_size_le`, assuming the
node `step_grid` (`P_step_grid`, an explicit hypothesis), and restated verbatim as
`N.engA_size_le_proof`.

Source (contact.md §5.3 with COMPUTABLE-SIMPLIFIED.md §3 Step 3, "`engA_spec`: … with size and
time bounds"): "every rational of the run lies on the grid `1/(D^{s+3}(LM)^s)` with modulus `≤ 1`
(masses sum to `≤ 1`)".

## Proof

* **One cut** (`engA_size_le_step_inv`). `step_grid` asks for a uniform bound `nE` on the
  lengths of *all* erased sets `I.ers u ℓ`; `engA_size_le` has no `Fintype U` and no `ErsLE`, so
  such a bound need not exist. The cut only reads `I.ers` at the states of its input records
  (`extend`), and herding never reads `I.ers` (`gramE` uses `L`, `arr`, `next`). So each cut is
  run on the instance `engA_size_le_ersCut I recs`, whose erased sets are those of `I` at the
  states of `recs` and `[]` elsewhere: it has the same cut (`engA_size_le_step_ersCut`) and the
  finite bound `nE` = the sum of the lengths of the erased sets at those states. The erased-set
  length `e` is likewise the sum over `recs`. Only the mass and weight grids and the mass bound
  are kept.
* **The run** (`engA_size_le_runFrom_inv`): after `r` cuts, masses on `Q·(L·M)^r`, weights on
  `W·D^r`, total mass `≤ 1`, length `≤ |recs|·(L·M)^r`. From the start: `Q = W = D`
  (`Valid`).
* **Output.** If `(L·M)^s = 0` (`M = 0` and `s ≥ 1`) the final list is empty and the output is
  `0`, of size `1`. Otherwise every summand `m·w·fin` lies on `G = D(LM)^s · D·D^s · D` with
  modulus `≤ m` (`|w|, |fin| ≤ 1`), so the sum lies on `G` with modulus `≤ mass ≤ 1`
  (`engA_size_le_sum_grid`), and
  `sizeQ ≤ gsz G 1 = 2·size G ≤ 2(3 size D + s(L+M) + s·size D + 2) ≤ (s+L+M+size D+2)^5`.

## Reuse

`CriticalCounting.Walks.Cost`: `OnGrid`, `OnGrid.mul`, `OnGrid.sizeQ_le`, `gsz`;
`CriticalCounting.Ising.Cost` (`TimeM.lean`): `sizeQ`, `size_mul_le`, `size_pow_le`,
`size_le_self`; the frozen sub-node `step_grid` (`P_step_grid`); Mathlib `List.flatMap_congr`,
`List.le_sum_of_mem`, `List.eq_nil_of_length_eq_zero`, `Nat.pow_le_pow_left`.
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA
open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost

section Cut

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- The instance `I` with its erased sets kept at the states of `recs` and emptied elsewhere
(a proof device: one cut from `recs` is the same for both instances, `engA_size_le_step_ersCut`). -/
def engA_size_le_ersCut (I : Inst U X) (recs : List (Rec U X)) : Inst U X :=
  { I with ers := fun u ℓ => if u ∈ recs.map Rec.u then I.ers u ℓ else [] }

/-- The avoidance rows never read the erased sets. -/
theorem engA_size_le_avoidRow_ersCut (I : Inst U X) (recs : List (Rec U X)) (F : List X)
    (u : U) : ∀ r, avoidRow (engA_size_le_ersCut I recs) F u r = avoidRow I F u r
  | 0 => rfl
  | r + 1 => by
    simp only [avoidRow, engA_size_le_avoidRow_ersCut I recs F u r]
    rfl

theorem engA_size_le_gramE_ersCut (I : Inst U X) (recs : List (Rec U X)) :
    gramE (engA_size_le_ersCut I recs) = gramE I := by
  funext u r c c'
  simp only [gramE, avoid, engA_size_le_avoidRow_ersCut]

/-- Herding never reads the erased sets. -/
theorem engA_size_le_herdPool_ersCut (I : Inst U X) (recs : List (Rec U X)) (M r : ℕ) (u : U)
    (cs : List (Cand X)) :
    herdPool (engA_size_le_ersCut I recs) M r u cs = herdPool I M r u cs := by
  cases cs with
  | nil => rfl
  | cons c0 cs => simp only [herdPool, engA_size_le_gramE_ersCut]

/-- The extension of a record of `recs` reads the erased sets only at its own state. -/
theorem engA_size_le_extend_ersCut (I : Inst U X) (recs : List (Rec U X)) (j : ℕ) (c : Rec U X)
    (hc : c ∈ recs) : extend (engA_size_le_ersCut I recs) j c = extend I j c := by
  have hm : c.u ∈ recs.map Rec.u := List.mem_map_of_mem hc
  simp only [extend, engA_size_le_ersCut, if_pos hm]

/-- One cut from `recs` is the same for `I` and for `engA_size_le_ersCut I recs`. -/
theorem engA_size_le_step_ersCut (I : Inst U X) (recs : List (Rec U X)) (M j r : ℕ) :
    step (engA_size_le_ersCut I recs) M j r recs = step I M j r recs := by
  unfold step
  rw [List.flatMap_congr (fun c hc => engA_size_le_extend_ersCut I recs j c hc)]
  simp only [engA_size_le_herdPool_ersCut]

/-- **One cut** (from `step_grid`, at the instance `engA_size_le_ersCut I recs`): the mass grid
is multiplied by `L·M`, the weight grid by `D`; the total mass stays `≤ 1`; the length is
multiplied by at most `L·M`. No bound on the erased sets of `I` is needed. -/
theorem engA_size_le_step_inv (H_step_grid : P_step_grid) (I : Inst U X) (D M j r Q W : ℕ)
    (hwt : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) (recs : List (Rec U X))
    (hrec : ∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w)
    (hmass : mass recs ≤ 1) :
    (∀ c ∈ step I M j r recs,
        OnGrid (Q * I.L * M) 1 c.m ∧ 0 ≤ c.m ∧ OnGrid (W * D) 1 c.w) ∧
      mass (step I M j r recs) ≤ 1 ∧
      (step I M j r recs).length ≤ recs.length * I.L * M := by
  let nE : ℕ :=
    ((recs.map Rec.u).flatMap fun u => (List.finRange I.L).map fun ℓ => (I.ers u ℓ).length).sum
  let e : ℕ := (recs.map fun c => c.E.length).sum
  have hers : ∀ u ℓ, ((engA_size_le_ersCut I recs).ers u ℓ).length ≤ nE := by
    intro u ℓ
    simp only [engA_size_le_ersCut]
    split_ifs with h
    · exact List.le_sum_of_mem
        (List.mem_flatMap.2 ⟨u, h, List.mem_map.2 ⟨ℓ, List.mem_finRange ℓ, rfl⟩⟩)
    · simp
  have hrec' :
      ∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e :=
    fun c hc => ⟨(hrec c hc).1, (hrec c hc).2.1, (hrec c hc).2.2,
      List.le_sum_of_mem (List.mem_map_of_mem hc)⟩
  obtain ⟨h1, h2, h3⟩ :=
    H_step_grid (engA_size_le_ersCut I recs) D nE M j r Q W e hwt hers recs hrec' hmass
  rw [engA_size_le_step_ersCut] at h1 h2 h3
  exact ⟨fun c hc => ⟨(h1 c hc).1, (h1 c hc).2.1, (h1 c hc).2.2.1⟩, h2, h3⟩

/-- **The run**: after `r` cuts, masses on `Q·(L·M)^r`, weights on `W·D^r`, total mass `≤ 1`,
length `≤ |recs|·(L·M)^r`. -/
theorem engA_size_le_runFrom_inv (H_step_grid : P_step_grid) (I : Inst U X) (D M : ℕ)
    (hwt : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) :
    ∀ (r j Q W : ℕ) (recs : List (Rec U X)),
      (∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w) → mass recs ≤ 1 →
      (∀ c ∈ runFrom I M j r recs,
          OnGrid (Q * (I.L * M) ^ r) 1 c.m ∧ 0 ≤ c.m ∧ OnGrid (W * D ^ r) 1 c.w) ∧
        mass (runFrom I M j r recs) ≤ 1 ∧
        (runFrom I M j r recs).length ≤ recs.length * (I.L * M) ^ r
  | 0, j, Q, W, recs, hrec, hmass => by
    simp only [runFrom, pow_zero, mul_one]
    exact ⟨hrec, hmass, le_rfl⟩
  | r + 1, j, Q, W, recs, hrec, hmass => by
    obtain ⟨h1, h2, h3⟩ := engA_size_le_step_inv H_step_grid I D M j r Q W hwt recs hrec hmass
    obtain ⟨g1, g2, g3⟩ :=
      engA_size_le_runFrom_inv H_step_grid I D M hwt r (j + 1) (Q * I.L * M) (W * D)
        (step I M j r recs) h1 h2
    have eQ : Q * I.L * M * (I.L * M) ^ r = Q * (I.L * M) ^ (r + 1) := by ring
    have eW : W * D * D ^ r = W * D ^ (r + 1) := by ring
    simp only [runFrom]
    refine ⟨fun c hc => ?_, g2, ?_⟩
    · rw [← eQ, ← eW]
      exact g1 c hc
    · calc _ ≤ (step I M j r recs).length * (I.L * M) ^ r := g3
        _ ≤ recs.length * I.L * M * (I.L * M) ^ r := Nat.mul_le_mul_right _ h3
        _ = recs.length * (I.L * M) ^ (r + 1) := by ring

omit [DecidableEq U] [DecidableEq X] in
/-- A sum of grid points of modulus `≤ m` each: it is on the grid, of modulus `≤` the mass. -/
theorem engA_size_le_sum_grid {G : ℕ} (f : U → ℚ) (l : List (Rec U X))
    (h : ∀ c ∈ l, OnGrid G 1 (c.m * c.w * f c.u) ∧ |c.m * c.w * f c.u| ≤ c.m) :
    (∃ z : ℤ, (l.map fun c => c.m * c.w * f c.u).sum * G = z) ∧
      |(l.map fun c => c.m * c.w * f c.u).sum| ≤ mass l := by
  induction l with
  | nil => exact ⟨⟨0, by simp⟩, by simp [mass]⟩
  | cons a l ih =>
    obtain ⟨⟨z, hz⟩, hb⟩ := ih fun c hc => h c (List.mem_cons_of_mem a hc)
    obtain ⟨⟨z0, hz0, _⟩, hb0⟩ := h a List.mem_cons_self
    refine ⟨⟨z0 + z, ?_⟩, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      push_cast
      rw [← hz0, ← hz]
      ring
    · simp only [mass, List.map_cons, List.sum_cons] at hb ⊢
      exact (abs_add_le _ _).trans (add_le_add hb0 hb)

end Cut

/-- **Node E-BITS** (`engA_size_le`), from `step_grid`. -/
theorem engA_size_le (H_step_grid : P_step_grid) : P_engA_size_le := by
  refine ⟨5, fun U X _ _ I start D M hv => ?_⟩
  have hB2 : 2 ≤ I.s + I.L + M + Nat.size D + 2 := by omega
  have hstart : ∀ c ∈ start, OnGrid D 1 c.m ∧ 0 ≤ c.m ∧ OnGrid D 1 c.w := fun c hc =>
    ⟨(hv.start_m c hc).1, (hv.start_m c hc).2, hv.start_w c hc⟩
  obtain ⟨g1, g2, g3⟩ :=
    engA_size_le_runFrom_inv H_step_grid I D M hv.wt_grid I.s 0 D D start hstart hv.mass_le
  by_cases hz : (I.L * M) ^ I.s = 0
  · -- `M = 0` and `s ≥ 1`: the final list is empty, the output is `0`
    have hnil : runFrom I M 0 I.s start = [] := by
      rw [hz, mul_zero] at g3
      exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 g3)
    have e0 : engA I M start = 0 := by
      simp only [engA, hnil, List.map_nil, List.sum_nil]
    rw [e0]
    have h0 : sizeQ (0 : ℚ) = 1 := by decide
    rw [h0]
    exact Nat.one_le_pow _ _ (by omega)
  · have hD : 0 < D := hv.D_pos
    have hLM : 0 < (I.L * M) ^ I.s := Nat.pos_of_ne_zero hz
    set G := D * (I.L * M) ^ I.s * (D * D ^ I.s) * D with hGdef
    have hG : 0 < G := by positivity
    have hterm : ∀ c ∈ runFrom I M 0 I.s start,
        OnGrid G 1 (c.m * c.w * I.fin c.u) ∧ |c.m * c.w * I.fin c.u| ≤ c.m := by
      intro c hc
      obtain ⟨hm, hm0, hw⟩ := g1 c hc
      have hf := hv.fin_grid c.u
      refine ⟨by simpa using (hm.mul hw).mul hf, ?_⟩
      have hw1 : |c.w| ≤ 1 := by obtain ⟨_, _, h⟩ := hw; exact_mod_cast h
      have hf1 : |I.fin c.u| ≤ 1 := by obtain ⟨_, _, h⟩ := hf; exact_mod_cast h
      rw [abs_mul, abs_mul, abs_of_nonneg hm0]
      exact (mul_le_of_le_one_right (mul_nonneg hm0 (abs_nonneg _)) hf1).trans
        (mul_le_of_le_one_right hm0 hw1)
    obtain ⟨⟨z, hzG⟩, hb⟩ := engA_size_le_sum_grid I.fin (runFrom I M 0 I.s start) hterm
    have hgrid : OnGrid G 1 (engA I M start) :=
      ⟨z, hzG, hb.trans (by exact_mod_cast g2)⟩
    have hs : sizeQ (engA I M start) ≤ gsz G 1 := hgrid.sizeQ_le hG
    -- `size G ≤ 3 size D + s(L+M) + s·size D + 2`
    have hsG : Nat.size G ≤ 3 * Nat.size D + I.s * (I.L + M) + I.s * Nat.size D + 2 := by
      have a0 : Nat.size G = Nat.size (D * (I.L * M) ^ I.s * (D * D ^ I.s) * D) := by
        rw [hGdef]
      have a1 := size_mul_le (D * (I.L * M) ^ I.s * (D * D ^ I.s)) D
      have a2 := size_mul_le (D * (I.L * M) ^ I.s) (D * D ^ I.s)
      have a3 := size_mul_le D ((I.L * M) ^ I.s)
      have a4 := size_mul_le D (D ^ I.s)
      have a5 := size_pow_le (I.L * M) I.s
      have a6 := size_pow_le D I.s
      have a7 := size_mul_le I.L M
      have a8 := size_le_self I.L
      have a9 := size_le_self M
      have a10 : I.s * Nat.size (I.L * M) ≤ I.s * (I.L + M) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hgsz : gsz G 1 = 2 * Nat.size G := by
      simp only [gsz, one_mul]; ring
    -- the final polynomial comparison
    set B := I.s + I.L + M + Nat.size D + 2 with hB
    have p1 : I.s * (I.L + M) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have p2 : I.s * Nat.size D ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have p3 : 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB2
    have p4 : 8 * (B * B) ≤ B ^ 5 := by
      have h8 : 8 ≤ B ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ B ^ 3 := Nat.pow_le_pow_left hB2 3
      calc 8 * (B * B) ≤ B ^ 3 * (B * B) := Nat.mul_le_mul_right _ h8
        _ = B ^ 5 := by ring
    rw [hgsz] at hs
    omega

/-- **Node E-BITS**, restated with the frozen type of `CritFPTAS.EngA.engA_size_le`
(`EngANodes.lean:115`), conditional on the frozen sub-node `step_grid` (`EngANodes.lean:128`),
whose type is copied verbatim as the hypothesis. -/
theorem engA_size_le_proof
    (H_step_grid : ∀ {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X)
      (D nE M j r Q W e : ℕ),
      (∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) → (∀ u ℓ, (I.ers u ℓ).length ≤ nE) →
      ∀ (recs : List (Rec U X)),
      (∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) →
        mass recs ≤ 1 →
      (∀ c ∈ step I M j r recs, OnGrid (Q * I.L * M) 1 c.m ∧ 0 ≤ c.m ∧
          OnGrid (W * D) 1 c.w ∧ c.E.length ≤ e + nE) ∧
        mass (step I M j r recs) ≤ 1 ∧ (step I M j r recs).length ≤ recs.length * I.L * M) :
    ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [DecidableEq X]
      (I : Inst U X) (start : List (Rec U X)) (D M : ℕ), I.Valid D start →
        sizeQ (engA I M start) ≤ (I.s + I.L + M + Nat.size D + 2) ^ C :=
  engA_size_le @H_step_grid

end CritFPTAS.EngA.N
