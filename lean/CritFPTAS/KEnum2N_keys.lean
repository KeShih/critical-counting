import CritFPTAS.KEnum2N_darts
import CritFPTAS.klakitN_effKeysAtLM_time_le

/-!
# kenum2 nodes K1–K3: time of one layer of re-priced keys

Frozen statements: `KEnum2Nodes.lean` (`CritFPTAS.KEnum2.outcomesLM_time_le`,
`effKeysAtLM_layer_le`, `effKeysAtLM_arith`); design log `formalization/reports/KENUM2-design.md`
§3.  Node-file convention: namespace `CritFPTAS.KEnum2.N`, each node theorem with the frozen
statement verbatim.  No `may_assume`.  This file defines no computation.  It imports the sorry-free
node file `KEnum2N_darts` only for the helpers `le_pow_self` and `gT_le_pow`.

Proofs: K1 = `suppRowM_time` plus the old proof of `KEnum.N.effKeysAtLM_time_le_outcomesLM`
(reports at `ce := gT V d`); K2 = the old `KEnum.N.effKeysAtLM_time_le_layer`, verbatim on the new
mirror; K3 = the old arithmetic `KEnum.N.effKeysAtLM_time_le_arith` at `ce := gT V d`,
`n := |V|`, plus the context-lookup term `D·L·(suppT V d j + 1) ≤ Y^(3K+2d+9)`;
`C = 8K + 2d + 17`, `K = 2·qEff d + d!·d + d + 4`.

Status labels: **[PROVED]** sorry-free.
-/

namespace CritFPTAS.KEnum2.N

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val flatMapL_time flatMapL_time_le
  hc_sum_map_le_mul hc_mapL_time_le)
open CritFPTAS.EngA (gT suppT)

section Keys

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **[PROVED] (node K1, frozen statement verbatim)** Time of the joint outcomes of one context: the
context lookup (`suppRowM`, exactly `suppT V d j + 1`; source: "the context lookup must now be
charged") plus the old bound of `KEnum.N.effKeysAtLM_time_le_outcomesLM` ("`k(k + N(Rm + 1) + 2) +
1 + k((NQ)^k + 2NQ + 1)` when the support lists have length `≤ N`, each listed tuple costs `≤ Rm`
and has `≤ Q` reports"), with the reports priced at `ce := gT V d`. -/
theorem outcomesLM_time_le {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) {N Rm Q : ℕ} (hN : ∀ i, (sE.L i j p c ℓ).length ≤ N)
    (hR : ∀ i T, T ∈ sE.L i j p c ℓ → (KEnum.reportsLM (gT V d) Ls Ds T).time ≤ Rm)
    (hRl : ∀ i T, T ∈ sE.L i j p c ℓ → (KEnum.reportsL Ls Ds T).length ≤ Q) :
    (outcomesLM Ls Ds sE j p c ℓ).time ≤ suppT V d j + 1 +
      (𝔗.k * (𝔗.k + N * (Rm + 1) + 2) + 1 + 𝔗.k * ((N * Q) ^ 𝔗.k + 2 * (N * Q) + 1)) := by
  simp only [outcomesLM, time_bind, suppRowM_time, suppRowM_val]
  refine Nat.add_le_add_left (Nat.add_le_add ?_ ?_) _
  · refine (hc_mapL_time_le _ (c := 𝔗.k + N * (Rm + 1) + 1) (fun i => ?_) _).trans ?_
    · simp only [time_bind, readF, time_charge, val_charge]
      have hi := i.isLt
      have hfl : (flatMapL (KEnum.reportsLM (gT V d) Ls Ds) (sE.L i j p c ℓ)).time ≤
          N * (Rm + 1) + 1 := by
        rw [flatMapL_time]
        have h1 := hc_sum_map_le_mul (sE.L i j p c ℓ)
          (fun T => (KEnum.reportsLM (gT V d) Ls Ds T).time) (fun T hT => hR i T hT)
        have h2 := hN i
        calc _ ≤ (sE.L i j p c ℓ).length * Rm + (sE.L i j p c ℓ).length + 1 := by omega
          _ = (sE.L i j p c ℓ).length * (Rm + 1) + 1 := by ring
          _ ≤ N * (Rm + 1) + 1 := by gcongr
      omega
    · rw [List.length_finRange]
  · refine (KEnum.N.effKeysAtLM_time_le_listProdM (Y := N * Q) _ (fun xs hxs => ?_)).trans ?_
    · rw [mapL_val] at hxs
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxs
      simp only [val_bind, readF, val_charge, flatMapL_val, KEnum.reportsLM_val]
      rw [List.length_flatMap]
      calc _ ≤ (sE.L i j p c ℓ).length * Q := hc_sum_map_le_mul _ _ (fun T hT => hRl i T hT)
        _ ≤ N * Q := Nat.mul_le_mul_right _ (hN i)
    · rw [mapL_val, List.length_map, List.length_finRange]

/-- **[PROVED] (node K2, frozen statement verbatim)** Time of one layer of keys from per-context
bounds (source: the old `KEnum.N.effKeysAtLM_time_le_layer`, "`effKeysAtLM ≤ |Ds|(|Ls|(Out + B +
2) + 2) + 1` (`flatMapL_time_le` twice)"). -/
theorem effKeysAtLM_layer_le {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (j : ℕ) {Out B : ℕ}
    (hO : ∀ p c ℓ, (outcomesLM Ls Ds sE j p c ℓ).time ≤ Out)
    (hB : ∀ p c ℓ, (KEnum.outcomesL Ls Ds sE j p c ℓ).length ≤ B) :
    (effKeysAtLM Ls Ds sE j).time ≤ Ds.length * (Ls.length * (Out + B + 2) + 2) + 1 := by
  unfold effKeysAtLM
  refine (flatMapL_time_le _ (c := Ls.length * (Out + B + 2) + 1) (fun x => ?_) Ds).trans
    (le_of_eq (by ring))
  refine (flatMapL_time_le _ (c := Out + B + 1) (fun ℓ => ?_) Ls).trans (le_of_eq (by ring))
  simp only [time_bind, outcomesLM_val]
  rw [KEnum.N.effKeysAtLM_time_le_mapL_pure]
  have h1 := hO x.1 x.2 ℓ
  have h2 := hB x.1 x.2 ℓ
  omega

end Keys

/-- **[PROVED] (node K3, frozen statement verbatim)** The structural bound of one layer on the
canonical lists (`|Ds| ≤ K·|V|`, `|Ls| = d!·d`, `q = qEff d`, reports at `ce := gT V d`, context
lookups at `suppT V d j + 1`) is polynomial in `|V|·N^k·q^{km} + j + m + k + |V|` (source, recipe
D-P2: "restated with `(… + Fintype.card V + 2)^C` in place of `(ce + 1)·…`"; the old base
`n·N^k·q^{km} + n + m + k + 2` with `n := |V|`, plus `j` for the context price).
`C = 8K + 2d + 17`, `K = 2·qEff d + d!·d + d + 4`. -/
theorem effKeysAtLM_arith (d : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] (j k m N D : ℕ), 1 ≤ Fintype.card V →
      D ≤ (2 * qEff d + d.factorial * d + d + 4) * Fintype.card V →
      D * ((d.factorial * d) * (suppT V d j + 1 +
        (k * (k + N * (m * (D * (gT V d + d.factorial * d + 2) + 1 + qEff d ^ m +
          2 * qEff d + 2) + 1) + 2) + 1 +
          k * ((N * qEff d ^ m) ^ k + 2 * (N * qEff d ^ m) + 1)) +
        (N * qEff d ^ m) ^ k + 2) + 2) + 1 ≤
      (Fintype.card V * N ^ k * qEff d ^ (k * m) + j + m + k + Fintype.card V + 2) ^ C := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * qEff d + d.factorial * d + d + 4 := ⟨_, rfl⟩
  refine ⟨8 * K + 2 * d + 17, ?_⟩
  intro V _ j k m N D hv hD
  rw [← hK] at hD
  obtain ⟨g, hg⟩ : ∃ g, g = gT V d := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = qEff d := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = d.factorial * d := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = suppT V d j := ⟨_, rfl⟩
  have hsg : s = (j + 1) * g * (L + 1) := by rw [hs, hg, hL]; rfl
  rw [← hg, ← hv', ← hq, ← hL, ← hs]
  rw [← hv'] at hv hD
  have hq1 : 1 ≤ q := by rw [hq]; unfold qEff; omega
  have hKq : 2 * q + 2 ≤ K := by rw [hK, ← hq]; omega
  have hKL : L + 2 ≤ K := by rw [hK, ← hL]; omega
  have hKd : d + 4 ≤ K := by rw [hK]; omega
  -- the old arithmetic at `ce := g`, `n := v`, `Q := q^m`
  have hold := KEnum.N.effKeysAtLM_time_le_arith K g v k m N D L q (q ^ m) hKL hKq hD hv
    (Nat.one_le_pow _ _ hq1)
  rw [← pow_mul, Nat.mul_comm m k] at hold
  -- the bases
  obtain ⟨Y, hY⟩ : ∃ Y, Y = v * N ^ k * q ^ (k * m) + j + m + k + v + 2 := ⟨_, rfl⟩
  rw [← hY]
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hXY : v * N ^ k * q ^ (k * m) + v + m + k + 2 ≤ Y := by omega
  -- the split `E_new = E_old + D·L·(s+1)`
  have hsplit : D * (L * (s + 1 +
        (k * (k + N * (m * (D * (g + L + 2) + 1 + q ^ m + 2 * q + 2) + 1) + 2) + 1 +
          k * ((N * q ^ m) ^ k + 2 * (N * q ^ m) + 1)) + (N * q ^ m) ^ k + 2) + 2) + 1 =
      (D * (L * (k * (k + N * (m * (D * (g + L + 2) + 1 + q ^ m + 2 * q + 2) + 1) + 2) + 1 +
        k * ((N * q ^ m) ^ k + 2 * (N * q ^ m) + 1) + (N * q ^ m) ^ k + 2) + 2) + 1) +
      D * L * (s + 1) := by ring
  rw [hsplit]
  -- (a) the old part
  have hg1 : g + 1 ≤ Y ^ (2 * d + 8) := by
    have h1 := gT_le_pow V d Y (by omega)
    rw [← hg] at h1
    calc g + 1 ≤ Y ^ (2 * d + 6) + Y ^ (2 * d + 6) := by
          have : 1 ≤ Y ^ (2 * d + 6) := Nat.one_le_pow _ _ hY1
          omega
      _ = 2 * Y ^ (2 * d + 6) := by ring
      _ ≤ Y ^ 2 * Y ^ (2 * d + 6) :=
          Nat.mul_le_mul_right _ (hY2.trans (Nat.le_self_pow (by norm_num) Y))
      _ = Y ^ (2 * d + 8) := by rw [← pow_add]; congr 1; ring
  have hA : D * (L * (k * (k + N * (m * (D * (g + L + 2) + 1 + q ^ m + 2 * q + 2) + 1) + 2) + 1 +
        k * ((N * q ^ m) ^ k + 2 * (N * q ^ m) + 1) + (N * q ^ m) ^ k + 2) + 2) + 1 ≤
      Y ^ (8 * K + 2 * d + 16) := by
    refine hold.trans ?_
    calc (g + 1) * (v * N ^ k * q ^ (k * m) + v + m + k + 2) ^ (K * 8 + 8)
        ≤ Y ^ (2 * d + 8) * Y ^ (K * 8 + 8) :=
          Nat.mul_le_mul hg1 (Nat.pow_le_pow_left hXY _)
      _ = Y ^ (8 * K + 2 * d + 16) := by rw [← pow_add]; congr 1; ring
  -- (b) the context-lookup part
  have hKY : K ≤ Y ^ K := le_pow_self hY2 K
  have hvY : v ≤ Y := by omega
  have hjY : j + 1 ≤ Y := by omega
  have hgY : g ≤ Y ^ (2 * d + 6) := by
    have h1 := gT_le_pow V d Y (by omega)
    rwa [← hg] at h1
  have hB : D * L * (s + 1) ≤ Y ^ (3 * K + 2 * d + 9) := by
    have hD' : D ≤ Y ^ K * Y := hD.trans (Nat.mul_le_mul hKY hvY)
    have hL' : L ≤ Y ^ K := (by omega : L ≤ K).trans hKY
    have hL1 : L + 1 ≤ Y ^ K := (by omega : L + 1 ≤ K).trans hKY
    have hs1 : s + 1 ≤ 2 * ((j + 1) * g * (L + 1)) := by
      have hg1' : 1 ≤ g := by have := four_le_gT V d; omega
      have : 1 ≤ (j + 1) * g * (L + 1) :=
        Nat.mul_pos (Nat.mul_pos (by omega) hg1') (by omega)
      omega
    have hs2 : s + 1 ≤ Y * (Y * Y ^ (2 * d + 6) * Y ^ K) :=
      hs1.trans (Nat.mul_le_mul hY2 (Nat.mul_le_mul (Nat.mul_le_mul hjY hgY) hL1))
    have hprod : D * L * (s + 1) ≤ (Y ^ K * Y) * Y ^ K * (Y * (Y * Y ^ (2 * d + 6) * Y ^ K)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hD' hL') hs2
    refine hprod.trans (le_of_eq ?_)
    rw [show 3 * K + 2 * d + 9 = K + 1 + K + 1 + 1 + (2 * d + 6) + K by ring]
    simp only [pow_add, pow_one]
    ring
  -- (c) the sum
  have hle : Y ^ (3 * K + 2 * d + 9) ≤ Y ^ (8 * K + 2 * d + 16) :=
    Nat.pow_le_pow_right hY1 (by omega)
  calc _ ≤ Y ^ (8 * K + 2 * d + 16) + Y ^ (3 * K + 2 * d + 9) := Nat.add_le_add hA hB
    _ ≤ 2 * Y ^ (8 * K + 2 * d + 16) := by omega
    _ ≤ Y * Y ^ (8 * K + 2 * d + 16) := Nat.mul_le_mul_right _ hY2
    _ = Y ^ (8 * K + 2 * d + 17) := by rw [← pow_succ']

end CritFPTAS.KEnum2.N
