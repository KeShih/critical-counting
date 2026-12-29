import CritFPTAS.IntegT4CIT
import CritFPTAS.IntegT4KDF

/-!
# Satisfiability of `ContactIntSpecT`, part 3: the nodes as consumed, the assembly and the target

Design: `formalization/reports/I4-design.md`.

## Target (proved; sorry-free since round 2)

`exists_contactIntSpecT hd tab : ∃ contactInt, ContactIntSpecT hd tab contactInt` for **every**
local table `tab` (and every `d ≥ 2`, every radius `rt`).  `#print axioms`: `propext`,
`Classical.choice`, `Quot.sound` only.

## The DAG (round 2: every node proved)

```
KD  a5_term_decomp (= a5_term_decomp_proof, IntegT4KDF) ──────────────┐
CIT contact_integration (= contact_integration_of_real, IntegT4CIT) ─┐   │
CONTRACT contract_known (proved, IntegT4Contract) ───────────────────┼─ JCIT jterm_approx (proved)
TENSOR tensor_unitData (proved, IntegT4Tensor) ──────────────────────┘   │
OBJSUM objSum_exists (proved, IntegT4Sum) ──────────────────────────────┼─ contactExistsC_holds
                                                                        │   (proved from KD, JCIT,
                                                                        │    OBJSUM)
IntegT4: N0, N1 (proved) ───────────────────────────────────────────────┴─ exists_contactIntSpecT
```

* **CIT** is integration.md §4's theorem for a single public table: "We construct a signed rational
  matrix product on the enlarged alphabet whose sum against **every** contraction product
  approximates its true live integral to additive error `η`."  It is `contact_integration_of_real`
  (`IntegT4CIT.lean`), proved from CITR and RND; CITR rests on SUB, CHAIN, MPS.
* **KD** is algorithm.md §4's reduction of the (A5) slice functional at a known rational state to
  finitely many live integrals of **joint** products (unknown ⊗ known, with local coefficients and
  letter selections in the known matrices) on joint tables with fixed constants.  It is
  `a5_term_decomp_proof` (`IntegT4KDF.lean`), proved in `IntegT4KLoc` (local residual form),
  `IntegT4KFac` (joint tables, factorization, ball decoding), `IntegT4KD` (the terms and the exact
  identity `a5C_eq_terms`), `IntegT4KDB`/`IntegT4KDF` (bounds).
* **CONTRACT** is "Contracting the known matrices into it, leaving the letter of the variable and
  summing the other labels, produces an ordinary rational matrix product objective on that
  variable's alphabet." (algorithm.md §4); **TENSOR**: "The error is uniform by tensoring the known
  and unknown contractions, dividing out their radii first."
* **OBJSUM**: "the remaining objectives can be added by block sums on the same alphabet."
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

variable {d : ℕ}

/-! ## The nodes -/

section Nodes

/-- **CIT (proved from CITR and RND, `IntegT4CIT.lean`) — contact integration on one public
table** (integration.md §4).  The statement consumed by `jterm_approx`; identical to
`contact_integration_of_real`. -/
theorem contact_integration (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (h : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
      ∃ o : ObjRepT V d,
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
            (u v : E) (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          |o.valT h M u v - liveInt P 𝔗 h u v M| ≤ η) ∧
        ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
          o.size ≤ (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C :=
  contact_integration_of_real hd a CJ k₀ ha hCJ

/-- **Node KD (proved, round 2: `a5_term_decomp_proof`, `IntegT4KDF.lean`) — the (A5) slice
functional at a known state is a finite sum of joint terms** (algorithm.md §4).

Source: "It separates over all components. The products in each summand use at most two
prediction occurrences and fixed local coefficients. To evaluate a child occurrence against a
parent use the extended raw step with the specified letter. … When the unknown is the child, keep
its own letter on its original table. Average over that letter, multiply by `d` and impose the
selected position for this summand. Restricting to live extensions is exact for the terms
involving that variable. The earlier factors then use the prefix, the current order, and the local
failed-slot substitutions. Any other child occurrence has the same old prefix and its own
specified letter. No term requiring the value of a prediction at a failed child remains. Routing a
bounded number of alternative steps this way preserves (A2)." and "dividing out their radii
first … A polynomial number of summands and the known radii cost only polynomial losses in
accuracy."

For fixed table constants there are joint constants `(a', CJ', k₀')` and an exponent `C₁` such
that for every input of `ContactIntSpecT` (known state `x` of radius `ρ`) and each component, the
functional `g ↦ a5(evalPairL x)(slice t g)` on readings of `tabs t` is **exactly** `∑_i val(τ_i)`
for joint terms `τ_i` with `hU = t`, joint tables with constants `(a', CJ', k₀')`, total scale
`Σ|σ_i| ≤ C₁(ρ + 1)` (the radius enters linearly), polynomially many terms of polynomial size, and
joint table bounds polynomial in the given ones.  Sub-DAG: §4 of the design report (local
residual form `resLoc`, arrival decoding by a ball read, joint-table factorization, letter
substitution, root term). -/
theorem a5_term_decomp (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (a CJ : ℝ) (k₀ : ℕ)
    (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ (a' CJ' : ℝ) (k₀' C₁ : ℕ), 0 < a' ∧ 0 ≤ CJ' ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t ρ : ℕ) (cmp : Bool),
      (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
      (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      ∃ (m : ℕ) (τ : Fin m → JTerm V d),
        (∀ i, (τ i).Contr ∧ (τ i).hU = t ∧ TabConst a' CJ' k₀' (τ i).tab) ∧
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
            (u v : E) (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          a5C hd P (P.tableFactor tab) (evalPairL P tabs x) cmp
              (slice t (readFn P (tabs t) u v M)) = ∑ i, (τ i).val P M u v) ∧
        ∑ i, |((τ i).σ : ℝ)| ≤ (ρ : ℝ) * C₁ + C₁ ∧
        m ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ ∧
        (∀ i, (τ i).size ≤ (x.1.size + x.2.size + t + 2) ^ C₁) ∧
        ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) → ∀ i,
          ∃ K' Ns' mm' B' : ℕ, TabBound (τ i).tab K' Ns' mm' B' ∧
            tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁ :=
  a5_term_decomp_proof hd tab a CJ k₀ ha hCJ

end Nodes

/-! ## Assembly -/

section Assembly

/-- **JCIT (proved from CIT, CONTRACT, TENSOR): a joint term is approximated by an objective on
the unknown's keys.**  Apply CIT to the joint table and the joint data (unit by TENSOR), contract
the known matrices (CONTRACT), and scale by `σ` (`smulQ`). -/
theorem jterm_approx (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (τ : JTerm V d) (η : ℚ), 0 < η → τ.Contr → TabConst a CJ k₀ τ.tab →
      ∃ o : ObjRepT V d,
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
            (u v : E) (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          |o.valT τ.hU M u v - τ.val P M u v| ≤ |(τ.σ : ℝ)| * η) ∧
        ∀ K Ns mm B : ℕ, TabBound τ.tab K Ns mm B →
          o.size ≤ (Fintype.card V + tabW d K Ns mm B + τ.size + ⌈η⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨C₀, hC₀⟩ := contact_integration hd a CJ k₀ ha hCJ
  obtain ⟨c, hc⟩ := contract_known (d := d)
  refine ⟨(C₀ + 2) * c + 1, fun V _ _ P τ η hη hτ htc => ?_⟩
  obtain ⟨o₀, hacc, hsz⟩ := hC₀ V P τ.tab τ.h η hη htc
  obtain ⟨o₁, hval, hsz₁⟩ := hc τ hτ o₀
  refine ⟨o₁.smulQ τ.σ, fun E _ _ _ u v M hU => ?_, fun K Ns mm B hTB => ?_⟩
  · rw [ObjRepT.valT_smulQ, hval, JTerm.val, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hacc _ _ _ _ (tensor_unitData τ hτ hU)) (abs_nonneg _)
  · set Y := Fintype.card V + tabW d K Ns mm B + τ.size + ⌈η⁻¹⌉₊ + 2 with hY
    have hY2 : 2 ≤ Y := by omega
    have hY1 : 1 ≤ Y := by omega
    have h0 : o₀.size ≤ Y ^ C₀ := (hsz K Ns mm B hTB).trans
      (Nat.pow_le_pow_left (by have := τ.h_le_size; omega) _)
    have hτY : τ.size + 2 ≤ Y ^ C₀ + Y ^ C₀ * 0 + Y := by omega
    have h1 : o₀.size + τ.size + 2 ≤ Y ^ (C₀ + 2) := by
      have a1 : o₀.size ≤ Y ^ (C₀ + 1) := h0.trans (pow_mono_exp hY1 (by omega))
      have a2 : τ.size + 2 ≤ Y ^ (C₀ + 1) := le_pow_of_le hY1 (by omega) (by omega)
      have := add_le_pow_succ hY2 a1 a2
      simpa [add_assoc] using this
    have h2 : o₁.size ≤ Y ^ ((C₀ + 2) * c) := by
      calc o₁.size ≤ (o₀.size + τ.size + 2) ^ c := hsz₁
        _ ≤ (Y ^ (C₀ + 2)) ^ c := Nat.pow_le_pow_left h1 c
        _ = Y ^ ((C₀ + 2) * c) := by rw [← pow_mul]
    have h3 : (o₁.smulQ τ.σ).size ≤ o₁.size * (1 + τ.size) := by
      have e1 := ObjRepT.size_smulQ_le τ.σ o₁
      have e2 : o₁.r * sizeQ τ.σ ≤ o₁.size * τ.size :=
        Nat.mul_le_mul (ObjRepT.r_le_size o₁) (JTerm.sizeQ_σ_le_size τ)
      calc (o₁.smulQ τ.σ).size ≤ o₁.size + o₁.size * τ.size := by omega
        _ = o₁.size * (1 + τ.size) := by ring
    calc (o₁.smulQ τ.σ).size ≤ o₁.size * (1 + τ.size) := h3
      _ ≤ Y ^ ((C₀ + 2) * c) * Y := Nat.mul_le_mul h2 (by omega)
      _ = Y ^ ((C₀ + 2) * c + 1) := by ring

/-- **The existence form on complete spaces holds (proved from KD, JCIT, OBJSUM).**  Each
component is the block sum of the JCIT objectives of its joint terms, at accuracy
`η' = η / (ρ C₁ + C₁ + 1)`. -/
theorem contactExistsC_holds (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) :
    ContactExistsC hd tab := by
  intro a CJ k₀ ha hCJ
  obtain ⟨a', CJ', k₀', C₁, ha', hCJ', hKD⟩ := a5_term_decomp hd tab a CJ k₀ ha hCJ
  obtain ⟨C₂, hJ⟩ := jterm_approx hd a' CJ' k₀' ha' hCJ'
  set G₀ := 3 * (C₁ + (2 * C₁ + 8) * C₂ + 1) with hG₀
  refine ⟨G₀ + 1, fun V _ _ P tabs Lv x t η ρ hη htc h1 h2 hg => ?_⟩
  set k : ℕ := ρ * C₁ + C₁ + 1 with hk
  have hk0 : (0 : ℚ) < k := by rw [hk]; positivity
  set η' : ℚ := η / k with hη'
  have hη'0 : 0 < η' := div_pos hη hk0
  set I := ⌈η⁻¹⌉₊ with hI
  set sx := x.1.size + x.2.size with hsx
  -- the ceiling of the inverse budget
  have hceil : ⌈η'⁻¹⌉₊ ≤ k * I := by
    have : η'⁻¹ = (k : ℚ) * η⁻¹ := by rw [hη', inv_div, div_eq_mul_inv]
    rw [this]
    refine Nat.ceil_le.2 ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  -- one component
  have comp : ∀ cmp : Bool, ∃ s : ObjRepT V d,
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
          (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |s.valT t M u v - a5C hd P (P.tableFactor tab) (evalPairL P tabs x) cmp
            (slice t (readFn P (tabs t) u v M))| ≤ η) ∧
      ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
        s.size ≤ (Fintype.card V + tabW d K Ns mm B + sx + ρ + Lv + t + I + 2) ^ G₀ := by
    intro cmp
    obtain ⟨m, τ, hτ, hid, hσ, hm, hsz, htb⟩ := hKD V P tabs Lv x t ρ cmp htc h1 h2 hg
    have hJ' := fun i => hJ V P (τ i) η' hη'0 (hτ i).1 (hτ i).2.2
    choose o hoacc hosz using hJ'
    obtain ⟨s, hsval, hssz⟩ := objSum_exists o
    refine ⟨s, fun E _ _ _ u v M hU => ?_, fun K Ns mm B hTB => ?_⟩
    · rw [hsval, hid E u v M hU, ← Finset.sum_sub_distrib]
      have hk' : ((ρ : ℝ) * C₁ + C₁) * (η' : ℝ) ≤ η := by
        have hkr : ((k : ℚ) : ℝ) = (ρ : ℝ) * C₁ + C₁ + 1 := by rw [hk]; push_cast; ring
        have hη'r : ((η' : ℚ) : ℝ) = (η : ℝ) / ((k : ℚ) : ℝ) := by rw [hη']; push_cast; ring
        rw [hη'r, hkr]
        have hpos : (0 : ℝ) < (ρ : ℝ) * C₁ + C₁ + 1 := by positivity
        have hηr : (0 : ℝ) ≤ η := by exact_mod_cast hη.le
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
      calc |∑ i, ((o i).valT t M u v - (τ i).val P M u v)|
          ≤ ∑ i, |(o i).valT t M u v - (τ i).val P M u v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |((τ i).σ : ℝ)| * η' := Finset.sum_le_sum fun i _ => by
            have := hoacc i E u v M hU
            rwa [(hτ i).2.1] at this
        _ = (∑ i, |((τ i).σ : ℝ)|) * η' := by rw [Finset.sum_mul]
        _ ≤ ((ρ : ℝ) * C₁ + C₁) * η' :=
            mul_le_mul_of_nonneg_right hσ (by exact_mod_cast hη'0.le)
        _ ≤ η := hk'
    · set Z := Fintype.card V + tabW d K Ns mm B + sx + ρ + Lv + t + I + 2 with hZ
      have hZ2 : 2 ≤ Z := by omega
      have hZ1 : 1 ≤ Z := by omega
      have pw : ∀ {e e' : ℕ}, e ≤ e' → Z ^ e ≤ Z ^ e' := fun h => pow_mono_exp hZ1 h
      have hC1 : C₁ + 1 ≤ Z ^ C₁ :=
        (nat_le_two_pow C₁).trans (Nat.pow_le_pow_left hZ2 C₁)
      -- the base of each JCIT bound
      have hbase : ∀ i, ∀ K' Ns' mm' B' : ℕ,
          tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁ →
          Fintype.card V + tabW d K' Ns' mm' B' + (τ i).size + ⌈η'⁻¹⌉₊ + 2 ≤ Z ^ (2 * C₁ + 8) := by
        intro i K' Ns' mm' B' hW
        have e1 : Fintype.card V + 2 ≤ Z ^ (2 * C₁ + 5) := le_pow_of_le hZ1 (by omega) (by omega)
        have e2 : tabW d K' Ns' mm' B' ≤ Z ^ (2 * C₁ + 5) :=
          hW.trans ((Nat.pow_le_pow_left (by omega) C₁).trans (pw (by omega)))
        have e3 : (τ i).size ≤ Z ^ (2 * C₁ + 5) :=
          (hsz i).trans ((Nat.pow_le_pow_left (by omega) C₁).trans (pw (by omega)))
        have e4 : ⌈η'⁻¹⌉₊ ≤ Z ^ (2 * C₁ + 5) := by
          have hkZ : k ≤ Z ^ (C₁ + 1) := by
            calc k ≤ (ρ + 1) * (C₁ + 1) := by rw [hk]; nlinarith
              _ ≤ Z * Z ^ C₁ := Nat.mul_le_mul (by omega) hC1
              _ = Z ^ (C₁ + 1) := by ring
          calc ⌈η'⁻¹⌉₊ ≤ k * I := hceil
            _ ≤ Z ^ (C₁ + 1) * Z := Nat.mul_le_mul hkZ (by omega)
            _ = Z ^ (C₁ + 2) := by ring
            _ ≤ Z ^ (2 * C₁ + 5) := pw (by omega)
        have s1 := add_le_pow_succ hZ2 e1 e2
        have s2 := add_le_pow_succ hZ2 e3 e4
        have s1' : Fintype.card V + 2 + tabW d K' Ns' mm' B' ≤ Z ^ (2 * C₁ + 7) :=
          s1.trans (pw (by omega))
        have s2' : (τ i).size + ⌈η'⁻¹⌉₊ ≤ Z ^ (2 * C₁ + 7) := s2.trans (pw (by omega))
        have s3 := add_le_pow_succ hZ2 s1' s2'
        calc Fintype.card V + tabW d K' Ns' mm' B' + (τ i).size + ⌈η'⁻¹⌉₊ + 2
            = Fintype.card V + 2 + tabW d K' Ns' mm' B' + ((τ i).size + ⌈η'⁻¹⌉₊) := by ring
          _ ≤ Z ^ (2 * C₁ + 7 + 1) := s3
          _ = Z ^ (2 * C₁ + 8) := by ring_nf
      have hoi : ∀ i, (o i).size ≤ Z ^ ((2 * C₁ + 8) * C₂) := by
        intro i
        obtain ⟨K', Ns', mm', B', hTB', hW⟩ := htb K Ns mm B hTB i
        calc (o i).size ≤ (Fintype.card V + tabW d K' Ns' mm' B' + (τ i).size + ⌈η'⁻¹⌉₊ + 2) ^ C₂ :=
              hosz i K' Ns' mm' B' hTB'
          _ ≤ (Z ^ (2 * C₁ + 8)) ^ C₂ := Nat.pow_le_pow_left (hbase i K' Ns' mm' B' hW) C₂
          _ = Z ^ ((2 * C₁ + 8) * C₂) := by rw [← pow_mul]
      have hmZ : m ≤ Z ^ C₁ := hm.trans (Nat.pow_le_pow_left (by omega) C₁)
      have hS : ∑ i, (o i).size + 1 ≤ Z ^ (C₁ + (2 * C₁ + 8) * C₂ + 1) := by
        have : ∑ i, (o i).size ≤ m * Z ^ ((2 * C₁ + 8) * C₂) := by
          calc ∑ i, (o i).size ≤ ∑ _i : Fin m, Z ^ ((2 * C₁ + 8) * C₂) :=
                Finset.sum_le_sum fun i _ => hoi i
            _ = m * Z ^ ((2 * C₁ + 8) * C₂) := by simp
        have h' : ∑ i, (o i).size ≤ Z ^ (C₁ + (2 * C₁ + 8) * C₂) :=
          this.trans ((Nat.mul_le_mul_right _ hmZ).trans (by rw [pow_add]))
        exact add_le_pow_succ hZ2 h' (Nat.one_le_pow _ _ (by omega))
      calc s.size ≤ (∑ i, (o i).size + 1) ^ 3 := hssz
        _ ≤ (Z ^ (C₁ + (2 * C₁ + 8) * C₂ + 1)) ^ 3 := Nat.pow_le_pow_left hS 3
        _ = Z ^ G₀ := by rw [← pow_mul, hG₀]; ring_nf
  obtain ⟨s₁, hs₁a, hs₁s⟩ := comp true
  obtain ⟨s₂, hs₂a, hs₂s⟩ := comp false
  refine ⟨(s₁, s₂), fun E _ _ _ u v M hU => ⟨?_, ?_⟩, fun K Ns mm B hTB => ?_⟩
  · simpa [a5C] using hs₁a E u v M hU
  · simpa [a5C] using hs₂a E u v M hU
  · have e1 := hs₁s K Ns mm B hTB
    have e2 := hs₂s K Ns mm B hTB
    have hb : Fintype.card V + tabW d K Ns mm B + sx + ρ + Lv + t + I + 2 =
        Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + I + 2 := by
      rw [hsx]; ring
    rw [hb] at e1 e2
    show s₁.size + s₂.size ≤ _
    exact add_le_pow_succ (by omega) e1 e2

/-- **TARGET: `ContactIntSpecT` is satisfiable for every local table** (in particular for the HYP-M
table that `proposition_accuracy_of_approxHypT` produces existentially).  Proved from the nodes
CIT, CONTRACT, TENSOR, OBJSUM, KD and the proved reductions N0, N1. -/
theorem exists_contactIntSpecT (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) :
    ∃ contactInt : ContactIntProcT d, ContactIntSpecT hd tab contactInt :=
  exists_contactIntSpecT_of_C (contactExistsC_holds hd tab)

end Assembly

end I4

end CritFPTAS
