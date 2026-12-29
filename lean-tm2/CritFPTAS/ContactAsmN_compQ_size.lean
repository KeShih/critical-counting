import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM: CA-S1 `compQ_size_card` (new internal sub-lemma)

Design log `formalization/reports/CONTACTASM-design.md` §4 (node CA-S `compQ_size`); report §14.
`compQ_size` (`ContactAsmNodes.lean:97`) bounds `(compQ ...).size`; its proof combines two
independent halves (cf. the model proof `I4.contactExistsC_holds`, `IntegT4Nodes.lean:175`, steps
`hoi`/`hmZ`/`hS`): a **per-term** bound (`tabW`/`η` arithmetic, via `CITN.citN`'s size bound and
CA-KD's `TabBound`/`TabConst` chain) and an **index-counting** bound (the number of terms, from
CA-KD's `.length` field, combined with the per-term bound into a bound on the block sum). This
file isolates the second half as a stand-alone, non-frozen sub-lemma `compQ_size_card`, proved
here in full (no `sorry`), for CA-S2 (the full `compQ_size` node) to apply with `S` instantiated to
whatever per-term size bound the CIT-N/CA-KD chain supplies.

* **Reused** (exact names): `ObjRepT.bsum`, `.size_bsum` (`IntegT4Sum.lean:162`), `.len_le_size`
  (`IntegT4Sum.lean:187`), `.r_le_size` (`IntegT4Base.lean:60`), `.zero`/`.size`
  (`AlgTSpec.lean:281,286`); the list assembly `ContactAsm.objSumL` (`ContactAsmDefs.lean:204`);
  the proof pattern of `ObjRepT.objSum_strong`/`I4.objSum_exists` (`IntegT4Sum.lean:182,222`),
  transferred here from `Fin m` to `List` (negative search: no existing `List`-indexed block-sum
  size lemma for `objSumL`, only the `Fin m` form).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace CritFPTAS.ContactAsm

open Finset
open CritFPTAS.I4 CritFPTAS.KEnum
open CriticalCounting.Ising.Cost (sizeQ)

variable {d : ℕ}

section CardBound

variable {V : Type} [DecidableEq V]

/-- The width of a block sum of a list is the sum of the widths. -/
theorem objSumL_r : ∀ os : List (ObjRepT V d), (objSumL os).r = (os.map ObjRepT.r).sum
  | [] => rfl
  | o :: os => by
      show (ObjRepT.bsum o (objSumL os)).r = (List.map ObjRepT.r (o :: os)).sum
      rw [show (ObjRepT.bsum o (objSumL os)).r = o.r + (objSumL os).r from rfl, objSumL_r os,
        List.map_cons, List.sum_cons]

/-- The entry count of a block sum of a list is the sum of the entry counts. -/
theorem objSumL_ent_length : ∀ os : List (ObjRepT V d),
    (objSumL os).ent.length = (os.map fun o => o.ent.length).sum
  | [] => rfl
  | o :: os => by
      have hlen : (ObjRepT.bsum o (objSumL os)).ent.length =
          o.ent.length + (objSumL os).ent.length := by simp [ObjRepT.bsum]
      show (ObjRepT.bsum o (objSumL os)).ent.length =
        (List.map (fun q : ObjRepT V d => q.ent.length) (o :: os)).sum
      rw [hlen, objSumL_ent_length os, List.map_cons, List.sum_cons]

/-- **The combinatorial size bound for `objSumL`** (the iterated-sum half of
`ObjRepT.objSum_strong`, IntegT4Sum.lean:182, transferred from `Fin m` to `List`): the size is
controlled by the sum of the sizes and the (sum of entry counts) times (sum of widths)². -/
theorem objSumL_size_le : ∀ os : List (ObjRepT V d),
    (objSumL os).size ≤ (os.map ObjRepT.size).sum +
      (os.map fun o => o.ent.length).sum * (os.map ObjRepT.r).sum ^ 2
  | [] => by simp [objSumL, ObjRepT.zero, ObjRepT.size]
  | o :: os => by
      have ih := objSumL_size_le os
      have hr : (objSumL os).r = (os.map ObjRepT.r).sum := objSumL_r os
      have hl : (objSumL os).ent.length = (os.map fun o => o.ent.length).sum :=
        objSumL_ent_length os
      have hb := ObjRepT.size_bsum o (objSumL os)
      -- Eliminate `.ent.length` from `hb` first (safe: a plain `ℕ` value), then `.r`
      -- (now safe too, since the one subterm whose *type* depended on `.r`, namely
      -- `(objSumL os).ent.length`, is already gone from `hb`; rewriting `.r` while
      -- `.ent.length` is still present produces a dependent-motive error).
      rw [hl] at hb
      rw [hr] at hb
      show (ObjRepT.bsum o (objSumL os)).size ≤ _
      rw [hb]
      simp only [List.map_cons, List.sum_cons]
      nlinarith [ih, Nat.zero_le (o.ent.length * (os.map ObjRepT.r).sum ^ 2),
        Nat.zero_le ((os.map fun o => o.ent.length).sum * o.r ^ 2),
        Nat.zero_le ((os.map fun o => o.ent.length).sum * (os.map ObjRepT.r).sum ^ 2)]

/-- **The `(Σ size + 1)³` form** (the list analogue of `I4.objSum_exists`, IntegT4Sum.lean:222). -/
theorem objSumL_size_le' (os : List (ObjRepT V d)) :
    (objSumL os).size ≤ ((os.map ObjRepT.size).sum + 1) ^ 3 := by
  have h := objSumL_size_le os
  have hL : (os.map fun o => o.ent.length).sum ≤ (os.map ObjRepT.size).sum :=
    List.sum_le_sum fun o _ => ObjRepT.len_le_size o
  have hR : (os.map ObjRepT.r).sum ≤ (os.map ObjRepT.size).sum :=
    List.sum_le_sum fun o _ => ObjRepT.r_le_size o
  refine h.trans ?_
  generalize (os.map fun o => o.ent.length).sum = L at hL ⊢
  generalize (os.map ObjRepT.r).sum = R at hR ⊢
  generalize (os.map ObjRepT.size).sum = S at hL hR ⊢
  have h1 : L * R ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul hL (Nat.pow_le_pow_left hR 2)
  nlinarith [h1]

/-- A list where every element's image under `g` is `≤ S` has mapped sum `≤ length * S`. -/
theorem list_sum_map_le_card_mul {α : Type*} (l : List α) (g : α → ℕ) (S : ℕ)
    (hg : ∀ x ∈ l, g x ≤ S) : (l.map g).sum ≤ l.length * S := by
  induction l with
  | nil => simp
  | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx : g x ≤ S := hg x List.mem_cons_self
      have hl : (l.map g).sum ≤ l.length * S :=
        ih fun y hy => hg y (List.mem_cons_of_mem _ hy)
      nlinarith [hx, hl]

/-- **CA-S1** `compQ_size_card` (new internal sub-lemma, report §14): the index-counting /
support-size half of `compQ_size`'s arithmetic (COMPUTABLE-SIMPLIFIED.md:605, the
`contactExistsC_holds` arithmetic). If a list of term indices has length `≤ L` and every term's
objective (under `f`) has size `≤ S`, the size of the block sum of those objectives is
`≤ (L·S+1)³`, independent of how `S` itself was bounded. In `compQ_size`'s proof, `l` is
`termsE tab hd P tabs sEs x t cmp`, `L` is its `CA-KD` length bound
`(Fintype.card V + x.1.size + x.2.size + 2) ^ C₁`, `f τE` is `jtermQ p P τE η'`, and `S` is the
per-term `CITN.citN`/`contractQ`/`smulQ` size bound assembled separately (the `tabW`/`η` half,
not proved here). -/
theorem compQ_size_card {α : Type*} (l : List α) (f : α → ObjRepT V d) (L S : ℕ)
    (hl : l.length ≤ L) (hf : ∀ x ∈ l, (f x).size ≤ S) :
    (objSumL (l.map f)).size ≤ (L * S + 1) ^ 3 := by
  have h1 := objSumL_size_le' (l.map f)
  have h2 : ((l.map f).map ObjRepT.size).sum ≤ L * S := by
    rw [List.map_map]
    exact (list_sum_map_le_card_mul l (ObjRepT.size ∘ f) S fun x hx => hf x hx).trans
      (Nat.mul_le_mul_right S hl)
  exact h1.trans (Nat.pow_le_pow_left (by omega) 3)

end CardBound

/-! ## CA-S2 `compQ_size`: the per-term (`tabW`/`η`) half, via `contractQ` and `smulQ` -/

section SizeBound

variable {V : Type} [DecidableEq V]

/-- **The size of `contractQ`** (the construction of `I4.contract_known`, `IntegT4Contract.lean:397`,
applied directly to `contractQ` instead of to its own existential witness: the two branches of
`contractQ`'s `if` are literally `contract_known`'s two witnesses, so the arithmetic of
`contract_known`'s proof — `size_kronObj_le` plus, in the `foldLast` branch, `size_foldLast_le` —
transfers verbatim). Exponent `36`, as in `contract_known`. -/
theorem size_contractQ_le (τ : JTerm V d) (hτ : τ.Contr) (o : ObjRepT V d) :
    (contractQ τ o).size ≤ (o.size + τ.size + 2) ^ 36 := by
  have hk := size_kronObj_le τ hτ o
  set X := o.size + τ.size + 2 with hX
  clear_value X
  unfold contractQ
  split_ifs with hh
  · have hX2 : 2 ≤ X := by omega
    refine (ObjRepT.size_foldLast_le _ _).trans ?_
    have h1 : (kronObj τ o).size + 1 ≤ X ^ 8 := by
      have e1 : X ^ 8 = X * X ^ 7 := by ring
      have h7 : 1 ≤ X ^ 7 := Nat.one_le_pow _ _ (by omega)
      have e2 : 2 * X ^ 7 ≤ X * X ^ 7 := Nat.mul_le_mul_right _ hX2
      omega
    have h2 : 16 ≤ X ^ 4 := (Nat.pow_le_pow_left hX2 4).trans_eq' (by norm_num)
    calc 16 * ((kronObj τ o).size + 1) ^ 4 ≤ X ^ 4 * (X ^ 8) ^ 4 :=
          Nat.mul_le_mul h2 (Nat.pow_le_pow_left h1 4)
      _ = X ^ 36 := by ring
  · exact hk.trans (Nat.pow_le_pow_right (by omega) (by norm_num))

end SizeBound

section SizeBound2

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The per-term size of `jtermQ`** (the construction of `I4.jterm_approx`,
`IntegT4Nodes.lean:128`, specialized: the per-term `CIT-N` size bound is supplied directly as a
hypothesis `hsz` — not derived from `contact_integration`, since `compQ_size`'s own frozen
statement already hands it over per term — and composed with `size_contractQ_le` (`CONTRACT`, here)
and `ObjRepT.size_smulQ_le` (`SCALE`), exactly as `jterm_approx`'s proof composes `contact_integration`
with `contract_known` and `smulQ`. -/
theorem size_jtermQ_le (p : Prec) (P : DirectedProblem V d) (τ : JTerm V d) (sE : SuppEnum τ.tab)
    (hτ : τ.Contr) (η' : ℚ) (_hη' : 0 < η') (K' Ns' mm' B' C₀ : ℕ)
    (hsz : (CITN.citN p V P τ.tab sE τ.h η').size ≤
      (Fintype.card V + tabW d K' Ns' mm' B' + τ.h + ⌈η'⁻¹⌉₊ + 2) ^ C₀) :
    (jtermQ p P ⟨τ, sE⟩ η').size ≤
      (Fintype.card V + tabW d K' Ns' mm' B' + τ.size + ⌈η'⁻¹⌉₊ + 2) ^ ((C₀ + 2) * 36 + 1) := by
  set Y := Fintype.card V + tabW d K' Ns' mm' B' + τ.size + ⌈η'⁻¹⌉₊ + 2 with hY
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have h0 : (CITN.citN p V P τ.tab sE τ.h η').size ≤ Y ^ C₀ :=
    hsz.trans (Nat.pow_le_pow_left (by have := JTerm.h_le_size τ; omega) _)
  have h1 : (CITN.citN p V P τ.tab sE τ.h η').size + τ.size + 2 ≤ Y ^ (C₀ + 2) := by
    have a1 : (CITN.citN p V P τ.tab sE τ.h η').size ≤ Y ^ (C₀ + 1) :=
      h0.trans (pow_mono_exp hY1 (by omega))
    have a2 : τ.size + 2 ≤ Y ^ (C₀ + 1) := le_pow_of_le hY1 (by omega) (by omega)
    have h12 := add_le_pow_succ hY2 a1 a2
    simpa [add_assoc] using h12
  have h2 : (contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).size ≤ Y ^ ((C₀ + 2) * 36) := by
    calc (contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).size
        ≤ ((CITN.citN p V P τ.tab sE τ.h η').size + τ.size + 2) ^ 36 :=
          size_contractQ_le τ hτ _
      _ ≤ (Y ^ (C₀ + 2)) ^ 36 := Nat.pow_le_pow_left h1 36
      _ = Y ^ ((C₀ + 2) * 36) := by rw [← pow_mul]
  have h3 : ((contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).smulQ τ.σ).size ≤
      (contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).size * (1 + τ.size) := by
    have e1 := ObjRepT.size_smulQ_le τ.σ (contractQ τ (CITN.citN p V P τ.tab sE τ.h η'))
    have e2 := Nat.mul_le_mul
      (ObjRepT.r_le_size (contractQ τ (CITN.citN p V P τ.tab sE τ.h η')))
      (JTerm.sizeQ_σ_le_size τ)
    have hring : (contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).size * (1 + τ.size) =
        (contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).size +
          (contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).size * τ.size := by ring
    rw [hring]
    omega
  calc (jtermQ p P ⟨τ, sE⟩ η').size
      = ((contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).smulQ τ.σ).size := by rw [jtermQ]
    _ ≤ (contractQ τ (CITN.citN p V P τ.tab sE τ.h η')).size * (1 + τ.size) := h3
    _ ≤ Y ^ ((C₀ + 2) * 36) * Y := Nat.mul_le_mul h2 (by omega)
    _ = Y ^ ((C₀ + 2) * 36 + 1) := by rw [pow_succ]

end SizeBound2

section Main

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **CA-S2 `compQ_size`** (`ContactAsmNodes.lean:97`; COMPUTABLE-SIMPLIFIED.md:605 "the
`contactExistsC_holds` arithmetic"; `IntegT4Nodes.lean:132,175`; `IntegT4Contract.lean:298,118`;
`IntegT4Sum.lean:208`): the size of one component of `contactQE`.  No `may_assume` beyond what the
frozen statement already supplies as explicit `∀`-hypotheses (the length bound, the `sigTot` bound
and, per term, `τE.τ.Contr`, `τE.τ.size`'s bound, a `TabBound` witness with its `tabW` bound, and
`CITN.citN`'s own size bound at constant `C₀`); `CA-KD termsQ_bounds` is **not** needed as a
dependency, since the statement hands over its conclusions directly instead of leaving them to be
derived. Proved by combining `compQ_size_card` (CA-S1, the index-counting half, this file) with
`size_jtermQ_le` (the per-term half, this file) via the polynomial-bump arithmetic of
`contactExistsC_holds` (`IntegT4Nodes.lean:173`, the `hbase`/`hoi`/`hS` steps), transferred from
`Fin m` to `List`. -/
theorem compQ_size (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (C₀ C₁ : ℕ) : ∃ G : ℕ,
  ∀ (p : Prec) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (ρ : ℕ) (cmp : Bool) (K Ns mm B : ℕ), 0 < η →
    sigTot (termsE tab hd P tabs sEs x t cmp) ≤ (ρ : ℚ) * C₁ + C₁ →
    (termsE tab hd P tabs sEs x t cmp).length ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ →
    (∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧
      τE.τ.size ≤ (x.1.size + x.2.size + t + 2) ^ C₁ ∧
      ∃ K' Ns' mm' B' : ℕ, TabBound τE.τ.tab K' Ns' mm' B' ∧
        tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁ ∧
        ∀ η' : ℚ, 0 < η' → (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').size ≤
          (Fintype.card V + tabW d K' Ns' mm' B' + τE.τ.h + ⌈η'⁻¹⌉₊ + 2) ^ C₀) →
    (compQ tab hd p P tabs sEs x t η cmp).size ≤
      (Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ G := by
  refine ⟨(C₁ + (2 * C₁ + 8) * ((C₀ + 2) * 36 + 1) + 1) * 3,
    fun p V _ _ P tabs sEs Lv x t η ρ cmp K Ns mm B hη hσ hlen hterms => ?_⟩
  set l := termsE tab hd P tabs sEs x t cmp with hl_def
  have hsigpos : (0 : ℚ) ≤ sigTot l := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact abs_nonneg _
  set k' : ℕ := ρ * C₁ + C₁ + 1 with hk'def
  set η' : ℚ := η / (sigTot l + 1) with hη'def
  have hη'0 : 0 < η' := div_pos hη (by linarith)
  set I := ⌈η⁻¹⌉₊ with hI
  set sx := x.1.size + x.2.size with hsx
  have hη'eq : η'⁻¹ = (sigTot l + 1) * η⁻¹ := by rw [hη'def, inv_div, div_eq_mul_inv]
  have hceil : ⌈η'⁻¹⌉₊ ≤ k' * I := by
    refine Nat.ceil_le.2 ?_
    rw [hη'eq]
    have hcast : sigTot l + 1 ≤ (k' : ℚ) := by rw [hk'def]; push_cast; linarith [hσ]
    push_cast
    calc (sigTot l + 1) * η⁻¹ ≤ (k' : ℚ) * η⁻¹ := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ ≤ (k' : ℚ) * (I : ℚ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  set Z := Fintype.card V + tabW d K Ns mm B + sx + ρ + Lv + t + I + 2 with hZdef
  have hZ2 : 2 ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hL : l.length ≤ Z ^ C₁ := hlen.trans (Nat.pow_le_pow_left (by omega) C₁)
  have hkZ : k' ≤ Z ^ (C₁ + 1) := by
    calc k' ≤ (ρ + 1) * (C₁ + 1) := by rw [hk'def]; nlinarith
      _ ≤ Z * Z ^ C₁ :=
          Nat.mul_le_mul (by omega) ((nat_le_two_pow C₁).trans (Nat.pow_le_pow_left hZ2 C₁))
      _ = Z ^ (C₁ + 1) := by ring
  have hIcZ : ⌈η'⁻¹⌉₊ ≤ Z ^ (C₁ + 2) := by
    calc ⌈η'⁻¹⌉₊ ≤ k' * I := hceil
      _ ≤ Z ^ (C₁ + 1) * Z := Nat.mul_le_mul hkZ (by omega)
      _ = Z ^ (C₁ + 2) := by ring
  clear_value Z I sx k' η' l
  have hbound : ∀ τE ∈ l, (jtermQ p P τE η').size ≤ Z ^ ((2 * C₁ + 8) * ((C₀ + 2) * 36 + 1)) := by
    intro τE hτEmem
    obtain ⟨hContr, hsizeτ, K', Ns', mm', B', hTB, hW, hcitn⟩ := hterms τE hτEmem
    have hcitnη' := hcitn η' hη'0
    have hjt := size_jtermQ_le p P τE.τ τE.sE hContr η' hη'0 K' Ns' mm' B' C₀ hcitnη'
    have hbase : Fintype.card V + tabW d K' Ns' mm' B' + τE.τ.size + ⌈η'⁻¹⌉₊ + 2 ≤
        Z ^ (2 * C₁ + 8) := by
      have e1 : Fintype.card V + 2 ≤ Z ^ (2 * C₁ + 5) := le_pow_of_le hZ1 (by omega) (by omega)
      have e2 : tabW d K' Ns' mm' B' ≤ Z ^ (2 * C₁ + 5) :=
        hW.trans ((Nat.pow_le_pow_left (by omega) C₁).trans (pow_mono_exp hZ1 (by omega)))
      have e3 : τE.τ.size ≤ Z ^ (2 * C₁ + 5) :=
        hsizeτ.trans ((Nat.pow_le_pow_left (by omega) C₁).trans (pow_mono_exp hZ1 (by omega)))
      have e4 : ⌈η'⁻¹⌉₊ ≤ Z ^ (2 * C₁ + 5) := hIcZ.trans (pow_mono_exp hZ1 (by omega))
      have s1 := add_le_pow_succ hZ2 e1 e2
      have s2 := add_le_pow_succ hZ2 e3 e4
      have s1' : Fintype.card V + 2 + tabW d K' Ns' mm' B' ≤ Z ^ (2 * C₁ + 7) :=
        s1.trans (pow_mono_exp hZ1 (by omega))
      have s2' : τE.τ.size + ⌈η'⁻¹⌉₊ ≤ Z ^ (2 * C₁ + 7) := s2.trans (pow_mono_exp hZ1 (by omega))
      have s3 := add_le_pow_succ hZ2 s1' s2'
      calc Fintype.card V + tabW d K' Ns' mm' B' + τE.τ.size + ⌈η'⁻¹⌉₊ + 2
          = Fintype.card V + 2 + tabW d K' Ns' mm' B' + (τE.τ.size + ⌈η'⁻¹⌉₊) := by ring
        _ ≤ Z ^ (2 * C₁ + 7 + 1) := s3
        _ = Z ^ (2 * C₁ + 8) := by ring_nf
    have hj2 : (Fintype.card V + tabW d K' Ns' mm' B' + τE.τ.size + ⌈η'⁻¹⌉₊ + 2) ^
        ((C₀ + 2) * 36 + 1) ≤ Z ^ ((2 * C₁ + 8) * ((C₀ + 2) * 36 + 1)) := by
      have := Nat.pow_le_pow_left hbase ((C₀ + 2) * 36 + 1)
      rwa [← pow_mul] at this
    exact hjt.trans hj2
  have hcard := compQ_size_card l (fun τE => jtermQ p P τE η') (Z ^ C₁)
    (Z ^ ((2 * C₁ + 8) * ((C₀ + 2) * 36 + 1))) hL hbound
  have hcompeq : compQ tab hd p P tabs sEs x t η cmp = objSumL (l.map fun τE => jtermQ p P τE η') := by
    simp only [compQ, ← hl_def, ← hη'def]
  rw [hcompeq]
  refine hcard.trans ?_
  have hLS : Z ^ C₁ * Z ^ ((2 * C₁ + 8) * ((C₀ + 2) * 36 + 1)) + 1 ≤
      Z ^ (C₁ + (2 * C₁ + 8) * ((C₀ + 2) * 36 + 1) + 1) := by
    have hmul : Z ^ C₁ * Z ^ ((2 * C₁ + 8) * ((C₀ + 2) * 36 + 1)) ≤
        Z ^ (C₁ + (2 * C₁ + 8) * ((C₀ + 2) * 36 + 1)) := by rw [← pow_add]
    have hone : (1 : ℕ) ≤ Z ^ (C₁ + (2 * C₁ + 8) * ((C₀ + 2) * 36 + 1)) :=
      Nat.one_le_pow _ _ (by omega)
    exact add_le_pow_succ hZ2 hmul hone
  have hZeq : Z = Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t +
      I + 2 := by omega
  have step12 : (Z ^ C₁ * Z ^ ((2 * C₁ + 8) * ((C₀ + 2) * 36 + 1)) + 1) ^ 3 ≤
      Z ^ ((C₁ + (2 * C₁ + 8) * ((C₀ + 2) * 36 + 1) + 1) * 3) := by
    have hpow := Nat.pow_le_pow_left hLS 3
    rwa [← pow_mul] at hpow
  exact step12.trans (le_of_eq (by rw [hZeq]))

end Main

example : P_compQ_size (d := d) := @compQ_size d

end CritFPTAS.ContactAsm
