import CritFPTAS.CITNMDefs

/-!
# CN-M2b `citKsM_time_le`: time of `CITNM.citKsM` via the `TabBound`/`tabW` bridge

Obligation `contactasm`, node `CN-M2b citKsM_time_le` (new sub-statement; time-analogue of
`CN-M1c` in `reports/CONTACTASM-design.md` §"CN-M2 `citNM_time_le`, parallel round
2026-12-25": the time bound of `CITNM.citKsM` (`CITNMDefs.lean:497`), folding the
`qEff d ^ (𝔗.k * m)` factor of `KEnum2.effKeysAtListM_time_le` (`KEnum2Final.lean:187`)
into `AlgTSpec.tabW` (`AlgTSpec.lean:333,338`) via a table bound `TabBound 𝔗 K Ns mm B`.

`citKsM n ceK P sE t` (`CITNMDefs.lean:497`) is `let L ← KEnum2.effKeysAtListM P n sE t;
dedupL ceK L`, so its time is the sum of the two stages. Stage 1 reuses
`KEnum2.effKeysAtListM_time_le` verbatim at `N := Ns`, `m := mm` (the hypothesis `hm` that
lemma needs, `∀ i p c ℓ T, T ∈ 𝔗.supp i j p c ℓ → T.length ≤ mm`, is *exactly*
`𝔗.TupleLenLE mm`, i.e. the third conjunct of `TabBound 𝔗 K Ns mm B` — so the `m ≤ mm` bridge
the task hint warns about is free: we literally instantiate `m` at `mm`, no inequality needed).
Stage 2 (`dedupL`) is bounded by `dedupL_time_le` (`Walks/Cost/HCBase.lean:478`) applied to
the length of `KEnum2.effKeysAtListM`'s output list, identified (`KEnum2.effKeysAtListM_val`,
`KEnum2Mirror.lean:220`) with `KEnum.effKeysAtList` and bounded by `KEnum.length_effKeysAtList_le`
(`klakitFinal.lean:363`, same `hN`/`hm` inputs, **not** supplied by `TabBound` — `TabBound`'s
`Ns` bounds `𝔗.SuppCardLE`, i.e. `(𝔗.supp …).card`, not the length of the caller's *list*
enumeration `sE.L …`, which need not be duplicate-free (`SuppEnum` has no `Nodup` field,
`KEnumDefs.lean:85`); this file adds the length bound on `sE.L` as an explicit hypothesis `hN`,
exactly mirroring the shape `effKeysAtListM_time_le` already requires).

The exponent bridge `Ns ^ 𝔗.k * qEff d ^ (𝔗.k * mm) ≤ tabW d K Ns mm B + 1`
(`pow_mul_pow_le_tabW_succ` below) uses only `𝔗.k ≤ K` (`TabBound`'s first conjunct) and
monotonicity of `(· ^ ·)`; the `+1` slack absorbs the degenerate case `Ns = 0, 𝔗.k = 0 < K`
(where `Ns ^ 𝔗.k = 1` but `Ns ^ K = 0`).

**Reuse (exact names):**
* `CritFPTAS.KEnum2.effKeysAtListM_time_le` (`KEnum2Final.lean:187`) — stage 1, verbatim.
* `CritFPTAS.KEnum2.effKeysAtListM_val` (`KEnum2Mirror.lean:220`) — value identification.
* `CritFPTAS.KEnum.length_effKeysAtList_le` (`klakitFinal.lean:363`) — stage 2 length bound.
* `CriticalCounting.Walks.Cost.dedupL_time_le` (`Walks/Cost/HCBase.lean:478`) — stage 2 time.
* `AlgTSpec.TabBound`, `AlgTSpec.tabW`, `AlgTSpec.qEff` (`AlgTSpec.lean:333,338,328`).
* `Finset.card_le_univ`, `Nat.pow_le_pow_right`, `Nat.pow_le_pow_left`, `Nat.lt_two_pow_self`.

**Negative search (exact strings, empty in `CritFPTAS` and `CriticalCounting`):**
`citKsM_time_le`, `pow_mul_pow_le_tabW`, `TabBound.*effKeysAtList`.

No `admit`/`native_decide`/`sorry` in this file: it compiles clean.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.KEnum (SuppEnum length_effKeysAtList_le effKeysAtList)

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Bridge lemma.** With `k ≤ K`, the `(N, m)`-shaped outcome count `N ^ k * qEff d ^ (k * m)`
is dominated (up to `+1`, absorbing the `N = 0, k = 0 < K` corner case) by `tabW d K N m B`. -/
theorem pow_mul_pow_le_tabW_succ (d K N m B k : ℕ) (hk : k ≤ K) :
    N ^ k * qEff d ^ (k * m) ≤ tabW d K N m B + 1 := by
  unfold tabW
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · subst hN0
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0; simp
    · have h0 : (0 : ℕ) ^ k = 0 := Nat.zero_pow (by omega)
      simp [h0]
  · have hq1 : 1 ≤ qEff d := by unfold qEff; omega
    have h1 : N ^ k ≤ N ^ K := Nat.pow_le_pow_right hN1 hk
    have h2 : qEff d ^ (k * m) ≤ qEff d ^ (K * m) :=
      Nat.pow_le_pow_right hq1 (Nat.mul_le_mul_right m hk)
    have h3 : N ^ k * qEff d ^ (k * m) ≤ N ^ K * qEff d ^ (K * m) := Nat.mul_le_mul h1 h2
    omega

/-- **CN-M2b (this node).** Time of `citKsM` (layer `t`, vertex count `n`, key price `ceK`),
re-expressed through any table bound `TabBound 𝔗 K Ns mm B`, given a length bound `Ns` on the
caller's own support enumeration `sE.L` (not supplied by `TabBound`, see the module docstring). -/
theorem citKsM_time_le (d : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n ceK : ℕ)
      {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (t K Ns mm B : ℕ),
      TabBound 𝔗 K Ns mm B →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ Ns) →
      (citKsM n ceK P sE t).time ≤
        (ceK + 2) * (Fintype.card V * (tabW d K Ns mm B + 1) + n + t + mm + K +
          Fintype.card V + ceK + d + 4) ^ C := by
  obtain ⟨C₁, hC₁⟩ := CritFPTAS.KEnum2.effKeysAtListM_time_le d
  -- `Dc`: the fixed-`d` constant bounding `(d+2) * (d! * d)` from `length_effKeysAtList_le`;
  -- `e2`: an exponent large enough that `(Dc+1)^2 ≤ Y^e2` whenever `2 ≤ Y` (`Nat.lt_two_pow_self`).
  set Dc : ℕ := d.factorial * d * (d + 2) with hDc
  set e2 : ℕ := (Dc + 1) ^ 2 with he2
  set Cm : ℕ := C₁ + e2 + 2 with hCm
  refine ⟨Cm + 1, ?_⟩
  intro V _ _ P n ceK 𝔗 sE t K Ns mm B hTab hN
  obtain ⟨hk, -, hTup, -⟩ := hTab
  have hY2 : 2 ≤ Fintype.card V * (tabW d K Ns mm B + 1) + n + t + mm + K +
      Fintype.card V + ceK + d + 4 := by omega
  set Y : ℕ := Fintype.card V * (tabW d K Ns mm B + 1) + n + t + mm + K +
    Fintype.card V + ceK + d + 4 with hYdef
  have hY1 : 1 ≤ Y := by omega
  -- `citKsM`'s two stages
  have heq : (citKsM n ceK P sE t).time =
      (CritFPTAS.KEnum2.effKeysAtListM P n sE t).time +
      (dedupL ceK (CritFPTAS.KEnum2.effKeysAtListM P n sE t).val).time := by
    simp only [citKsM, time_bind]
  rw [heq]
  -- Stage 1: `effKeysAtListM_time_le` verbatim at `N := Ns`, `m := mm`.
  have hbound1 := hC₁ V P n 𝔗 sE t Ns mm (fun i p c ℓ => hN i t p c ℓ)
    (fun i p c ℓ T hmem => hTup i t p c ℓ T hmem)
  have hbr : Ns ^ 𝔗.k * qEff d ^ (𝔗.k * mm) ≤ tabW d K Ns mm B + 1 :=
    pow_mul_pow_le_tabW_succ d K Ns mm B 𝔗.k hk
  have hbase1 : Fintype.card V * Ns ^ 𝔗.k * qEff d ^ (𝔗.k * mm) + n + t + mm + 𝔗.k +
      Fintype.card V + 2 ≤ Y := by
    have hm4 : Fintype.card V * Ns ^ 𝔗.k * qEff d ^ (𝔗.k * mm) ≤
        Fintype.card V * (tabW d K Ns mm B + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbr
    rw [hYdef]; omega
  have hterm1 : (CritFPTAS.KEnum2.effKeysAtListM P n sE t).time ≤ Y ^ C₁ :=
    hbound1.trans (Nat.pow_le_pow_left hbase1 C₁)
  have hterm1' : (CritFPTAS.KEnum2.effKeysAtListM P n sE t).time ≤ (ceK + 2) * Y ^ Cm := by
    refine hterm1.trans ?_
    calc Y ^ C₁ ≤ Y ^ Cm := Nat.pow_le_pow_right hY1 (by omega)
      _ ≤ (ceK + 2) * Y ^ Cm := Nat.le_mul_of_pos_left _ (by omega)
  -- Stage 2: `dedupL`, via the length bound on `effKeysAtList`.
  have hval : (CritFPTAS.KEnum2.effKeysAtListM P n sE t).val =
      effKeysAtList P n sE t := CritFPTAS.KEnum2.effKeysAtListM_val P n sE t
  have hlen0 := length_effKeysAtList_le P n sE t Ns mm hN hTup
  have hScard : P.S.card ≤ Fintype.card V := Finset.card_le_univ _
  have hlen : (effKeysAtList P n sE t).length ≤ Dc * Y := by
    calc (effKeysAtList P n sE t).length
        ≤ P.S.card * (d + 2) * (d.factorial * d) * (Ns ^ 𝔗.k * qEff d ^ (𝔗.k * mm)) := by
          rw [mul_assoc] at hlen0 ⊢; exact hlen0
      _ ≤ Fintype.card V * (d + 2) * (d.factorial * d) * (tabW d K Ns mm B + 1) := by
          gcongr
      _ = Dc * (Fintype.card V * (tabW d K Ns mm B + 1)) := by rw [hDc]; ring
      _ ≤ Dc * Y := by
          refine Nat.mul_le_mul_left _ ?_
          rw [hYdef]; omega
  have hded := dedupL_time_le ceK (CritFPTAS.KEnum2.effKeysAtListM P n sE t).val
  rw [hval] at hded
  have hlen1 : (effKeysAtList P n sE t).length + 1 ≤ (Dc + 1) * Y := by
    have : Dc * Y + 1 ≤ (Dc + 1) * Y := by
      have : Dc * Y + Y = (Dc + 1) * Y := by ring
      omega
    omega
  have hterm2 : (dedupL ceK (effKeysAtList P n sE t)).time ≤ e2 * Y ^ 2 * (ceK + 2) := by
    refine hded.trans ?_
    have hsq : ((effKeysAtList P n sE t).length + 1) ^ 2 ≤ e2 * Y ^ 2 := by
      calc ((effKeysAtList P n sE t).length + 1) ^ 2 ≤ ((Dc + 1) * Y) ^ 2 :=
            Nat.pow_le_pow_left hlen1 2
        _ = e2 * Y ^ 2 := by rw [he2]; ring
    exact Nat.mul_le_mul_right _ hsq
  have hYe2 : e2 ≤ Y ^ e2 := by
    calc e2 ≤ 2 ^ e2 := (Nat.lt_two_pow_self (n := e2)).le
      _ ≤ Y ^ e2 := Nat.pow_le_pow_left hY2 e2
  have hterm2' : (dedupL ceK (effKeysAtList P n sE t)).time ≤ (ceK + 2) * Y ^ Cm := by
    refine hterm2.trans ?_
    calc e2 * Y ^ 2 * (ceK + 2) = (ceK + 2) * (e2 * Y ^ 2) := by ring
      _ ≤ (ceK + 2) * (Y ^ e2 * Y ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hYe2)
      _ = (ceK + 2) * Y ^ (e2 + 2) := by rw [pow_add]
      _ ≤ (ceK + 2) * Y ^ Cm := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 (by omega))
  rw [hval]
  calc (CritFPTAS.KEnum2.effKeysAtListM P n sE t).time +
        (dedupL ceK (effKeysAtList P n sE t)).time
      ≤ (ceK + 2) * Y ^ Cm + (ceK + 2) * Y ^ Cm := Nat.add_le_add hterm1' hterm2'
    _ = 2 * ((ceK + 2) * Y ^ Cm) := by ring
    _ ≤ Y * ((ceK + 2) * Y ^ Cm) := Nat.mul_le_mul_right _ hY2
    _ = (ceK + 2) * Y ^ (Cm + 1) := by ring

end CritFPTAS.CITNM
