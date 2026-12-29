import CritFPTAS.IntegT4MPSB

/-!
# Satisfiability of `ContactIntSpecT`: node CITR (proved, round 1)

Design: `formalization/reports/I4-design.md` (R1.7, R1.8).  integration.md §§3–4 before rounding.

* `length_of_mem_reportsOf`, `effOut_card_le`, `card_keysAt_le`, `size_le_of_mem_keysAt` — the
  number of keys of a layer is `≤ (n+1) n |Letter| (tabW + 1)` and each key has size
  `≤ t + tabW + 1` (if a key exists with a trial, the supports are nonempty, so `Ns ≥ 1` and
  `k·mm < 2^{K mm} ≤ tabW`).
* `mpsObj_size_le` — width, entry count and key size of the MPS objective.
* **`contact_integration_real`** (CITR) — SUB families per cut and dart (`choose`), padded to
  `Mx = ⌊((n+2)/ε)^{C_S}⌋₊`; accuracy from `chain_err` and `mps_valR`; `Bounded 1` from
  `mpsObj_bounded`; size `≤ Y^{5 C_S + |Letter| + 12}`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace CritFPTAS.I4

variable {d : ℕ}

theorem length_of_mem_reportsOf {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) :
    ∀ (T : List V) {r : TrialReport V d}, r ∈ P.reportsOf T → r.length = T.length
  | [], r, hr => by simp [DirectedProblem.reportsOf] at hr; subst hr; rfl
  | a :: T, r, hr => by
    simp only [DirectedProblem.reportsOf, Finset.mem_image, Finset.mem_product] at hr
    obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hr
    simp [length_of_mem_reportsOf P T hx]

theorem effOut_card_le {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {K Ns mm B : ℕ} (hTB : TabBound 𝔗 K Ns mm B) (t : ℕ) (pr : Option V)
    (c : V) (ℓ : Letter d) : (P.effOutcomes 𝔗 t pr c ℓ).card ≤ tabW d K Ns mm B + 1 := by
  refine (P.card_effOutcomes_le 𝔗 hTB.2.1 hTB.2.2.1 t pr c ℓ).trans ?_
  unfold tabW qEff
  set q := 1 + (d + 2) * Fintype.card (Letter d)
  have hq : 1 ≤ q := by omega
  rcases Nat.eq_zero_or_pos Ns with h0 | hpos
  · subst h0
    rcases Nat.eq_zero_or_pos 𝔗.k with hk | hk
    · rw [hk]; simp
    · rw [zero_pow (by omega)]; simp
  · have e1 : Ns ^ 𝔗.k ≤ Ns ^ K := Nat.pow_le_pow_right hpos hTB.1
    have e2 : q ^ (𝔗.k * mm) ≤ q ^ (K * mm) := Nat.pow_le_pow_right hq (Nat.mul_le_mul_right _ hTB.1)
    have := Nat.mul_le_mul e1 e2
    omega

theorem card_keysAt_le {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {K Ns mm B : ℕ} (hTB : TabBound 𝔗 K Ns mm B) (t : ℕ) :
    (keysAt P 𝔗 t).card ≤
      (Fintype.card V + 1) * Fintype.card V * Fintype.card (Letter d) * (tabW d K Ns mm B + 1) := by
  unfold keysAt
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ x : (Option V × V) × Letter d, ((P.effOutcomes 𝔗 t x.1.1 x.1.2 x.2).image _).card
      ≤ ∑ _x : (Option V × V) × Letter d, (tabW d K Ns mm B + 1) :=
        Finset.sum_le_sum fun x _ => Finset.card_image_le.trans (effOut_card_le P 𝔗 hTB t _ _ _)
    _ = _ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_option]

theorem size_le_of_mem_keysAt {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {K Ns mm B : ℕ} (hTB : TabBound 𝔗 K Ns mm B) {t : ℕ} {κ : TKey V d}
    (hκ : κ ∈ keysAt P 𝔗 t) : κ.size ≤ t + tabW d K Ns mm B + 1 := by
  simp only [keysAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hκ
  obtain ⟨x, o, ho, rfl⟩ := hκ
  simp only [DirectedProblem.effOutcomes, Finset.mem_biUnion, Fintype.mem_piFinset] at ho
  obtain ⟨T, hT, ho⟩ := ho
  have hlen : ∀ i, (o i).length ≤ mm := fun i =>
    (length_of_mem_reportsOf P (T i) (ho i)).trans_le (hTB.2.2.1 i t _ _ _ (T i) (hT i))
  have hsum : ((List.ofFn o).map List.length).sum ≤ 𝔗.k * mm := by
    rw [List.map_ofFn, List.sum_ofFn]
    calc ∑ i, (List.length ∘ o) i ≤ ∑ _i : Fin 𝔗.k, mm := Finset.sum_le_sum fun i _ => hlen i
      _ = 𝔗.k * mm := by simp
  have hkm : 𝔗.k * mm ≤ tabW d K Ns mm B := by
    rcases Nat.eq_zero_or_pos 𝔗.k with hk | hk
    · rw [hk, zero_mul]; exact Nat.zero_le _
    · -- the supports are nonempty, so `Ns ≥ 1`
      have hNs : 1 ≤ Ns := by
        have hmem := hT ⟨0, hk⟩
        have hc := hTB.2.1 ⟨0, hk⟩ t x.1.1 x.1.2 x.2
        have := Finset.card_pos.2 ⟨_, hmem⟩
        omega
      unfold tabW qEff
      have e1 : 𝔗.k * mm ≤ K * mm := Nat.mul_le_mul_right _ hTB.1
      have e2 : K * mm < 2 ^ (K * mm) := Nat.lt_two_pow_self
      have e3 : 2 ^ (K * mm) ≤ (1 + (d + 2) * Fintype.card (Letter d)) ^ (K * mm) :=
        Nat.pow_le_pow_left (by
          have : 1 ≤ Fintype.card (Letter d) := Fintype.card_pos_iff.2 ⟨x.2⟩
          nlinarith) _
      have e4 : 1 ≤ Ns ^ K := Nat.one_le_pow _ _ hNs
      have e5 := Nat.mul_le_mul e4 (le_refl ((1 + (d + 2) * Fintype.card (Letter d)) ^ (K * mm)))
      omega
  show t + ((List.ofFn o).map List.length).sum + 1 ≤ _
  omega

theorem mpsObj_size_le {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (F : ProjFam V d) (Mx h : ℕ) {K Ns mm B : ℕ}
    (hTB : TabBound 𝔗 K Ns mm B) :
    (mpsObj P 𝔗 F Mx h).r + (mpsObj P 𝔗 F Mx h).ent.length + (mpsObj P 𝔗 F Mx h).keySize ≤
      (1 + (Fintype.card V + 1) * Fintype.card V * Mx) +
        h * ((Fintype.card V + 1) * Fintype.card V * Fintype.card (Letter d) *
          (tabW d K Ns mm B + 1)) * (h + tabW d K Ns mm B + 2) := by
  set W := tabW d K Ns mm B
  set cK := (Fintype.card V + 1) * Fintype.card V * Fintype.card (Letter d) * (W + 1)
  set S := (Finset.range h).sigma fun t => keysAt P 𝔗 t with hS
  have hr : (mpsObj P 𝔗 F Mx h).r = 1 + (Fintype.card V + 1) * Fintype.card V * Mx := by
    show Fintype.card (Om V Mx) = _
    simp [Fintype.card_option, Fintype.card_prod]
    ring
  have hlen : (mpsObj P 𝔗 F Mx h).ent.length = S.card := by
    rw [mpsObj_ent]; erw [List.length_map]; exact Finset.length_toList _
  have hS : S.card ≤ h * cK := by
    rw [hS, Finset.card_sigma]
    calc ∑ t ∈ Finset.range h, (keysAt P 𝔗 t).card ≤ ∑ _t ∈ Finset.range h, cK :=
          Finset.sum_le_sum fun t _ => card_keysAt_le P 𝔗 hTB t
      _ = h * cK := by simp
  have hks : (mpsObj P 𝔗 F Mx h).keySize ≤ S.card * (h + W + 1) := by
    unfold ObjRealT.keySize
    rw [mpsObj_ent]
    erw [List.map_map, Finset.sum_map_toList]
    calc ∑ x ∈ S, ((fun e : TKey V d × Matrix (Fin (Fintype.card (Om V Mx)))
          (Fin (Fintype.card (Om V Mx))) ℝ => e.1.size) ∘ fun x => (x.2, fun i j =>
            coreC P 𝔗 F Mx h x.1 x.2 ((Fintype.equivFin (Om V Mx)).symm i)
              ((Fintype.equivFin (Om V Mx)).symm j))) x
        ≤ ∑ _x ∈ S, (h + W + 1) := Finset.sum_le_sum fun x hx => by
          have hx' := Finset.mem_sigma.1 hx
          have := size_le_of_mem_keysAt P 𝔗 hTB hx'.2
          have : x.1 < h := Finset.mem_range.1 hx'.1
          show x.2.size ≤ h + W + 1
          omega
      _ = S.card * (h + W + 1) := by simp
  have := Nat.mul_le_mul_right (h + W + 2) hS
  have e : S.card * (h + W + 2) = S.card + S.card * (h + W + 1) := by ring
  generalize S.card * (h + W + 1) = X at e hks
  generalize h * cK * (h + W + 2) = Y at this
  generalize S.card * (h + W + 2) = Z at e this
  omega

/-- **Node CITR (proved) — contact integration before rounding** (integration.md §§3–4).

Source: "At cut `j` take the direct sum `U_j` from (I17) over end darts, with identity at the
initial cut. … Insert `U_j U_j^*` at interior cuts, starting from the input side. At each insertion
the earlier factors are contractions, and the exact remaining adjoint yields `b(P)`. By (I14),
(I17) the change at one dart is at most `ε+√(3δ)((n+2)/ε)^{C_θ}`. … The finite signed matrices
are `U_j^* L_{j,α} U_{j−1}`, with integration against one replacing `U_t^*`. … The matrix
coefficients of §3 and the number of entries and letters are polynomially bounded."

A real objective (one entry per effective key and layer; cores
`C_{j,κ}[k',k] = ∑_{(P,ℓ,T) ↦ κ} μ(Pℓ) φ'_{k'}(Pℓ) φ_k(P) ∏ law(T)`) with all entries in
`[-1, 1]` (Cauchy–Schwarz in `L²(μ)`), error `≤ η/2` against every unit datum in every real
Hilbert space, and width, number of entries and key sizes polynomial.  Proof: SUB
(`subspace_exists`, families chosen per cut and dart at `ε = min 1 (η/(2(h+1)(n+1)))`), CHAIN
(`chain_err`: error `≤ h ε √#darts ≤ η/2`), MPS (`mps_valR`, `mpsObj_bounded`,
`mpsObj_size_le`). -/
theorem contact_integration_real (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (h : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
      ∃ o : ObjRealT V d, o.Bounded 1 ∧
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
            (u v : E) (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          |o.valR h M u v - liveInt P 𝔗 h u v M| ≤ (η : ℝ) / 2) ∧
        ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
          o.r + o.ent.length + o.keySize ≤
            (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨CS, hSUB⟩ := subspace_exists hd a CJ k₀ ha hCJ
  have hd1 : 1 ≤ d := by omega
  refine ⟨5 * CS + Fintype.card (Letter d) + 12, fun V _ _ P 𝔗 h η hη htc => ?_⟩
  set n := Fintype.card V with hn
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη
  set ε : ℝ := min 1 ((η : ℝ) / (2 * ((h : ℝ) + 1) * ((n : ℝ) + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  choose m φ hcount hortho hprop using fun j δ => hSUB V P j δ ε hε0 hε1
  set F : ProjFam V d := ⟨m, φ⟩ with hF
  set Mx : ℕ := ⌊(((n : ℝ) + 2) / ε) ^ CS⌋₊ with hMx
  have hm : ∀ j δ, F.m j δ ≤ Mx := fun j δ => Nat.le_floor (hcount j δ)
  refine ⟨mpsObj P 𝔗 F Mx h, mpsObj_bounded P 𝔗 F Mx hd1 hortho h,
    fun E _ _ _ u v M hU => ?_, fun K Ns mm B hTB => ?_⟩
  · -- accuracy: MPS + CHAIN
    have hMt : ∀ t p c ℓ o, ‖toTM M 𝔗.k t p c ℓ o‖ ≤ 1 := fun t p c ℓ o => hU.2.2 _
    rw [mps_valR P 𝔗 F Mx h M u hm v]
    have hch := chain_err P 𝔗 F (toTM M 𝔗.k) hd1 hortho hMt hU.1 hε0.le
      (fun j δ mm X => hprop j δ 𝔗 htc E (toTM M 𝔗.k) v hMt hU.2.1 mm X) h
    rw [abs_sub_comm]
    refine hch.trans ?_
    have hcard : Real.sqrt (Fintype.card (Option V × V)) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (Fintype.card (Option V × V) : ℝ) = ((n : ℝ) + 1) * n := by
        simp [Fintype.card_prod, Fintype.card_option, hn]
      rw [this]; nlinarith
    have hεle : ε ≤ (η : ℝ) / (2 * ((h : ℝ) + 1) * ((n : ℝ) + 1)) := min_le_right _ _
    calc (h : ℝ) * (ε * Real.sqrt (Fintype.card (Option V × V)))
        ≤ (h : ℝ) * ((η : ℝ) / (2 * ((h : ℝ) + 1) * ((n : ℝ) + 1)) * ((n : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul hεle hcard (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (η : ℝ) / 2 := by
          rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          nlinarith
  · -- sizes
    refine (mpsObj_size_le P 𝔗 F Mx h hTB).trans ?_
    rw [← hn]
    set W := tabW d K Ns mm B with hW
    set I := ⌈(η : ℚ)⁻¹⌉₊ with hI
    set Y := n + W + h + I + 2 with hY
    set L := Fintype.card (Letter d) with hL
    have hY2 : 2 ≤ Y := by omega
    have hY1 : 1 ≤ Y := by omega
    have hI1 : 1 ≤ I := Nat.one_le_iff_ne_zero.2 (by
      rw [hI]; exact (Nat.ceil_pos.2 (inv_pos.2 hη)).ne')
    -- the padded width
    have hMx : Mx ≤ Y ^ (5 * CS) := by
      have hIr : (η : ℝ)⁻¹ ≤ (I : ℝ) := by
        have := Nat.le_ceil ((η : ℚ)⁻¹)
        rw [hI]; exact_mod_cast this
      have hinv : 1 / ε ≤ 2 * ((h : ℝ) + 1) * ((n : ℝ) + 1) * I := by
        have hpos : (0 : ℝ) < 2 * ((h : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
        have hI1r : (1 : ℝ) ≤ I := by exact_mod_cast hI1
        rcases le_total 1 ((η : ℝ) / (2 * ((h : ℝ) + 1) * ((n : ℝ) + 1))) with hle | hle
        · rw [hε, min_eq_left hle, div_one]
          have : (1 : ℝ) ≤ 2 * ((h : ℝ) + 1) * ((n : ℝ) + 1) := by
            have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
            nlinarith
          nlinarith
        · rw [hε, min_eq_right hle, one_div, inv_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hIr hpos.le
      have hbase : ((n : ℝ) + 2) / ε ≤ (Y : ℝ) ^ 5 := by
        rw [div_eq_mul_one_div]
        have hY' : ((n : ℝ) + 2) ≤ Y := by rw [hY]; push_cast; linarith [(Nat.cast_nonneg I : (0:ℝ) ≤ I), (Nat.cast_nonneg W : (0:ℝ) ≤ W), (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
        have h2 : (2 : ℝ) ≤ Y := by exact_mod_cast hY2
        have hh : ((h : ℝ) + 1) ≤ Y := by rw [hY]; push_cast; linarith [(Nat.cast_nonneg I : (0:ℝ) ≤ I), (Nat.cast_nonneg W : (0:ℝ) ≤ W), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        have hn1 : ((n : ℝ) + 1) ≤ Y := by linarith
        have hIY : (I : ℝ) ≤ Y := by rw [hY]; push_cast; linarith [(Nat.cast_nonneg W : (0:ℝ) ≤ W), (Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
        calc ((n : ℝ) + 2) * (1 / ε) ≤ (Y : ℝ) * (2 * ((h : ℝ) + 1) * ((n : ℝ) + 1) * I) :=
              mul_le_mul hY' hinv (by positivity) (by positivity)
          _ ≤ (Y : ℝ) * ((Y : ℝ) * Y * Y * Y) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul (mul_le_mul (mul_le_mul h2 hh (by positivity) (by positivity))
                hn1 (by positivity) (by positivity)) hIY (by positivity) (by positivity)
          _ = (Y : ℝ) ^ 5 := by ring
      have h1 : (Mx : ℝ) ≤ (((n : ℝ) + 2) / ε) ^ CS := Nat.floor_le (by positivity)
      have h2 : (((n : ℝ) + 2) / ε) ^ CS ≤ ((Y : ℝ) ^ 5) ^ CS :=
        pow_le_pow_left₀ (by positivity) hbase _
      have : (Mx : ℝ) ≤ (Y : ℝ) ^ (5 * CS) := by rw [pow_mul]; exact h1.trans h2
      exact_mod_cast this
    have hLY : L ≤ Y ^ L := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY2 L)
    have hnY : n + 1 ≤ Y := by omega
    have hnY' : n ≤ Y := by omega
    have hWY : W + 1 ≤ Y := by omega
    have hhY : h ≤ Y := by omega
    have hhW : h + W + 2 ≤ Y := by omega
    have t1 : (n + 1) * n * Mx ≤ Y * Y * Y ^ (5 * CS) :=
      Nat.mul_le_mul (Nat.mul_le_mul hnY hnY') hMx
    have t2 : h * ((n + 1) * n * L * (W + 1)) * (h + W + 2) ≤ Y * (Y * Y * Y ^ L * Y) * Y :=
      Nat.mul_le_mul (Nat.mul_le_mul hhY (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hnY hnY')
        hLY) hWY)) hhW
    set E := 5 * CS + L + 5 with hE
    have pw : ∀ {a b : ℕ}, a ≤ b → Y ^ a ≤ Y ^ b := fun h => Nat.pow_le_pow_right hY1 h
    have t1' : Y * Y * Y ^ (5 * CS) ≤ Y ^ E := by
      rw [show Y * Y * Y ^ (5 * CS) = Y ^ (5 * CS + 2) by ring]; exact pw (by omega)
    have t2' : Y * (Y * Y * Y ^ L * Y) * Y ≤ Y ^ E := by
      rw [show Y * (Y * Y * Y ^ L * Y) * Y = Y ^ (L + 5) by ring]; exact pw (by omega)
    have t3 : 1 ≤ Y ^ E := Nat.one_le_pow _ _ (by omega)
    have t4 : 3 * Y ^ E ≤ Y ^ (5 * CS + L + 12) := by
      have : Y ^ (5 * CS + L + 12) = Y ^ 7 * Y ^ E := by rw [hE, ← pow_add]; ring_nf
      rw [this]
      have : 3 ≤ Y ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left hY2 7)
      exact Nat.mul_le_mul_right _ this
    omega

end CritFPTAS.I4
