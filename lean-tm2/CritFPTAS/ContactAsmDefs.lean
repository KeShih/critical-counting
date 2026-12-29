import CritFPTAS.citnFinal
import CritFPTAS.IntegT4Nodes

/-!
# CONTACT-ASM: the computable contact procedure `contactQ` (definitions)

Obligation `contactasm` (COMPUTABLE-SIMPLIFIED.md §1.3 item 7, §3 Step 6); design log
`formalization/reports/CONTACTASM-design.md`. Every definition here is computable and sorry-free
except the proof-only selection `selToList` and the wrapper `contactQ` built from it (D-P1, J1).

* **Ball read** (`ballL`, `ballReadQ`): the noncomputable `PublicTable.ballRead` lists the ball by
  `Finset.toList`; `ballReadQ` lists it by a breadth-first search over darts (slot successors
  `KEnum.dartSucc` and the reverse dart `dartRev`), from the context dart `(p, c)`.
* **Joint terms** (`specTermQ`, `kTermE`, `termOfE`, `termsE`): `I4.specTerm`/`kTerm`/`termOf`
  (IntegT4KFac.lean:349, IntegT4KD.lean:212, :238) with `ballReadQ`, each carrying a support
  enumeration of its joint table (`JTermE`, D-P1); `tidxL` lists `I4.TIdx`.
* **Assembly** (`contractQ`, `jtermQ`, `objSumL`, `compQ`, `contactQE`): per term `citN` on the
  joint table, `kronObj` (plus `foldLast` if `h = hU + 1`, IntegT4Contract.lean:403), `smulQ σ`;
  block sums; per-term accuracy `η / (Σ|σ| + 1)`.
* **Interface** (`ContactIntProcE`, `withSE`, `ContactIntSpecTEAt`, `ContactEndpointEAt`): the
  procedure takes the level tables with support enumerations (D-P1, GAPS.md 2026-12-23 ~15:10);
  the E-specs are the bodies of `ContactIntSpecTAt` (SpecV3Defs.lean:194) and `ContactEndpointAt`
  (SpecV3Endpoint.lean:71) verbatim, for every enumeration; `ContactIntSpecTEAt.withSE`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm

open Finset
open CritFPTAS.I4 CritFPTAS.KEnum

variable {d : ℕ}

/-! ## The computable ball read -/

section Ball

variable {V : Type} [DecidableEq V]

/-- The reverse dart of `(some y, x)`: `(some x, y)` if `y ∈ S` and `x ~ y`. -/
def dartRev (P : DirectedProblem V d) (x : Option V × V) : List (Option V × V) :=
  match x.1 with
  | none => []
  | some y => if y ∈ P.S ∧ P.G.Adj x.2 y then [(some x.2, y)] else []

/-- One breadth-first round of the ball search: every dart, its slot successors and its reverse. -/
def ballStep (P : DirectedProblem V d) (L : List (Option V × V)) : List (Option V × V) :=
  (L.flatMap fun x => x :: (dartSucc P x ++ dartRev P x)).dedup

/-- `k` rounds of the ball search. -/
def ballIter (P : DirectedProblem V d) : ℕ → List (Option V × V) → List (Option V × V)
  | 0, L => L
  | k + 1, L => ballIter P k (ballStep P L)

/-- **The ball list** of radius `r` at the context dart `(p, c)`: the heads of `r` rounds of the
search from `(p, c)`, deduplicated (`[c]` if `c ∉ S`). -/
def ballL (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V) : List V :=
  if c ∈ P.S then ((ballIter P r [(p, c)]).map Prod.snd).dedup else [c]

/-- **The computable ball read** (PublicTableBall.lean:184 with `ballL` for `Finset.toList`). -/
def ballReadQ (P : DirectedProblem V d) (r : ℕ) : PublicTable V d where
  k := 1
  supp := fun _ _ p c _ => {ballL P r p c}
  law := fun _ _ p c _ T => if T = ballL P r p c then 1 else 0
  law_nonneg := by intro i t p c ℓ T; split_ifs <;> norm_num
  law_supp := by
    intro i t p c ℓ T hT
    simp only [Finset.mem_singleton] at hT
    simp [hT]
  law_sum := by intro i t p c ℓ; simp

end Ball

/-! ## Support enumerations of joint tables (D-P1) -/

section SE

variable {V : Type} [DecidableEq V]

/-- The enumeration of an appended table. -/
def seAppend {𝔗₁ 𝔗₂ : PublicTable V d} (s₁ : SuppEnum 𝔗₁) (s₂ : SuppEnum 𝔗₂) :
    SuppEnum (𝔗₁.append 𝔗₂) :=
  ⟨Fin.append s₁.L s₂.L, by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · intro t p c ℓ T
      simpa [PublicTable.append] using s₁.mem_iff i t p c ℓ T
    · intro t p c ℓ T
      simpa [PublicTable.append] using s₂.mem_iff j t p c ℓ T⟩

/-- The enumeration of a letter-substituted table. -/
def seSubst {𝔗 : PublicTable V d} (s : SuppEnum 𝔗) (s₀ : ℕ) (ℓs : Letter d) :
    SuppEnum (substTab 𝔗 s₀ ℓs) :=
  ⟨fun i j p c ℓ => s.L i j p c (if j = s₀ then ℓs else ℓ),
    fun i j p c ℓ T => s.mem_iff i j p c _ T⟩

/-- The enumeration of the computable ball read. -/
def seBall (P : DirectedProblem V d) (r : ℕ) : SuppEnum (ballReadQ P r) :=
  ⟨fun _ _ p c _ => [ballL P r p c], fun _ _ _ _ _ _ => by simp [ballReadQ]⟩

end SE

/-! ## Joint terms with the computable ball read -/

section Terms

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The scheduled joint term with the computable ball read** (`I4.specTerm`,
IntegT4KFac.lean:349, with `ballReadQ`). -/
def specTermQ (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗U 𝔗K : PublicTable V d) (hU h : ℕ)
    (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (abits : ℕ) (σ : ℚ) :
    JTerm V d :=
  mkJ 𝔗U ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb)) hU h c.r
    (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec) abits c.u c.v σ

/-- A joint term together with a support enumeration of its joint table (D-P1). -/
structure JTermE (V : Type) (d : ℕ) where
  τ : JTerm V d
  sE : SuppEnum τ.tab

variable {rt : ℕ} (tab : LocalTable d rt)

/-- **A scheduled joint term** (`I4.kTerm`, IntegT4KD.lean:212, with `ballReadQ`), with the
enumeration of its table built from those of the unknown table `tabs t` and the known table. -/
def kTermE (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (t : ℕ) (𝔗K : PublicTable V d) (sK : SuppEnum 𝔗K)
    (h : ℕ) (cp : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (σ : ℚ) : JTermE V d :=
  ⟨specTermQ P rt (rt + 2) (tabs t) 𝔗K t h cp s₀ ℓs useStep spec (cp.size + SB tab + 3) σ,
    seAppend (sEs t) (seAppend (seSubst sK s₀ ℓs) (seBall P (rt + 2)))⟩

/-- **The joint terms of the (A5) slice functional** (`I4.termOf`, IntegT4KD.lean:238, case by
case, with `kTermE`). -/
def termOfE (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool)
    (ℓ₀ : Letter d) : TIdx x t → JTermE V d
  | .inl ⟨c, j⟩ => kTermE tab P tabs sEs t (tabs t) (sEs t) t ((KMix x c t).comp j) t ℓ₀ false
      (fun _ _ => 0) (gamA P cmp t * Q0 d cmp c * (KMix x c t).coef j)
  | .inr (.inl ⟨c, j⟩) => kTermE tab P tabs sEs t (tabs t) (sEs t) (t + 1) ((KMix x c t).comp j) t
      ℓ₀ false (specA1 tab cmp c) (gamA P cmp t * Kmax tab * (KMix x c t).coef j)
  | .inr (.inr (.inl (ℓ, ⟨c, j⟩))) => kTermE tab P tabs sEs t (tabs (t + 1)) (sEs (t + 1)) (t + 1)
      ((KMix x c (t + 1)).comp j) t ℓ true (specA2 tab cmp ℓ c)
      (gamA P cmp t * Kmax tab * (KMix x c (t + 1)).coef j)
  | .inr (.inr (.inr (.inl ⟨c, j⟩))) => kTermE tab P tabs sEs t (tabs (t - 1)) (sEs (t - 1)) t
      ((KMix x c (t - 1)).comp j) (t - 1) ℓ₀ false (specB0 tab cmp c)
      (gamB P t * Kmax tab * (KMix x c (t - 1)).coef j)
  | .inr (.inr (.inr (.inr (ℓ, ⟨c, j⟩)))) => kTermE tab P tabs sEs t (tabs (t - 1 + 1))
      (sEs (t - 1 + 1)) t ((KMix x c (t - 1 + 1)).comp j) (t - 1) ℓ true (specB1 tab cmp ℓ c)
      (gamB P t * Kmax tab * (KMix x c (t - 1 + 1)).coef j)

/-- The joint term itself. -/
def termOfQ (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool)
    (ℓ₀ : Letter d) (i : TIdx x t) : JTerm V d :=
  (termOfE tab P tabs sEs x t cmp ℓ₀ i).τ

end Terms

/-! ## Enumerating the term index -/

section TIdxL

variable {V : Type} [DecidableEq V]

/-- The pairs `⟨c, j⟩`, `c ∈ [true, false]`, `j < n c`. -/
def sigL (n : Bool → ℕ) : List (Σ c : Bool, Fin (n c)) :=
  [true, false].flatMap fun c => (List.finRange (n c)).map fun j => ⟨c, j⟩

/-- **The list of all term indices** (the five blocks of `I4.TIdx` in order; letters in the order
of `KEnum.lettersQ`). -/
def tidxL {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) : List (TIdx x t) :=
  (sigL fun c => (KMix x c t).len).map Sum.inl ++
  (sigL fun c => (KMix x c t).len).map (fun q => Sum.inr (Sum.inl q)) ++
  (lettersQ d).flatMap (fun ℓ => (sigL fun c => (KMix x c (t + 1)).len).map
    fun q => Sum.inr (Sum.inr (Sum.inl (ℓ, q)))) ++
  (sigL fun c => (KMix x c (t - 1)).len).map (fun q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) ++
  (lettersQ d).flatMap (fun ℓ => (sigL fun c => (KMix x c (t - 1 + 1)).len).map
    fun q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, q)))))

end TIdxL

/-! ## Contraction, per-term objective, block sums -/

section Assembly

variable {V : Type} [DecidableEq V]

/-- **Contract the known matrices** (the construction of `I4.contract_known`,
IntegT4Contract.lean:403): `kronObj`, folding the extra identity layer if `h = hU + 1`. -/
def contractQ (τ : JTerm V d) (o : ObjRepT V d) : ObjRepT V d :=
  if τ.h = τ.hU + 1 then (kronObj τ o).foldLast τ.hU else kronObj τ o

/-- **The objective of one joint term** (the construction of `I4.jterm_approx`,
IntegT4Nodes.lean:132): CIT-N on the joint table at horizon `h`, contracted, scaled by `σ`. -/
def jtermQ [Fintype V] (p : Prec) (P : DirectedProblem V d) (τE : JTermE V d) (η : ℚ) :
    ObjRepT V d :=
  (contractQ τE.τ (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η)).smulQ τE.τ.σ

/-- **Block sum of a list of objectives** (`I4.objSum_exists`, IntegT4Sum.lean:225, as a fixed
right fold of `ObjRepT.bsum`). -/
def objSumL : List (ObjRepT V d) → ObjRepT V d
  | [] => ObjRepT.zero
  | o :: os => ObjRepT.bsum o (objSumL os)

end Assembly

/-! ## The procedure -/

section Proc

variable {V : Type} [Fintype V] [DecidableEq V] {rt : ℕ} (tab : LocalTable d rt)

/-- The letter `(1, 0)` (the `ℓ₀` of `I4.a5_term_decomp_proof`, IntegT4KDF.lean:337). -/
def ell0 (hd : 2 ≤ d) : Letter d := (1, ⟨0, by omega⟩)

/-- **The joint terms of one component at level `t`**, in the order of `tidxL`. -/
def termsE (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool) :
    List (JTermE V d) :=
  (tidxL x t).map (termOfE tab P tabs sEs x t cmp (ell0 hd))

/-- The total scale `Σ |σ_i|` of a list of joint terms. -/
def sigTot (ts : List (JTermE V d)) : ℚ := (ts.map fun τE => |τE.τ.σ|).sum

/-- **One component of the contact procedure** (`I4.contactExistsC_holds`, IntegT4Nodes.lean:175,
made concrete): the block sum of the term objectives at the per-term accuracy
`η / (Σ|σ| + 1)`. -/
def compQ (hd : 2 ≤ d) (p : Prec) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (η : ℚ)
    (cmp : Bool) : ObjRepT V d :=
  objSumL ((termsE tab hd P tabs sEs x t cmp).map fun τE =>
    jtermQ p P τE (η / (sigTot (termsE tab hd P tabs sEs x t cmp) + 1)))

end Proc

/-- **A contact procedure with support enumerations of the level tables** (D-P1:
`ContactIntProcT`, AlgTSpec.lean:318, with the tables' enumerations as an extra input). -/
abbrev ContactIntProcE (d : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d →
    (tabs : ℕ → PublicTable V d) → ((t : ℕ) → SuppEnum (tabs t)) → (Lv : ℕ) → LPair V d Lv →
    ℕ → ℚ → ObjRepT V d × ObjRepT V d

/-- **The computable contact procedure** (COMPUTABLE-SIMPLIFIED.md §3 Step 6, in the D-P1 form). -/
def contactQE (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (p : Prec) : ContactIntProcE d :=
  fun _ _ _ P tabs sEs _ x t η =>
    (compQ tab hd p P tabs sEs x t η true, compQ tab hd p P tabs sEs x t η false)

/-- A selection of support enumerations for every problem and level tables. -/
abbrev SESel (d : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d →
    (tabs : ℕ → PublicTable V d) → (t : ℕ) → SuppEnum (tabs t)

/-- A D-P1 procedure with a fixed selection of enumerations, as a `ContactIntProcT`. -/
def ContactIntProcE.withSE (ci : ContactIntProcE d) (sel : SESel d) : ContactIntProcT d :=
  fun V _ _ P tabs Lv x t η => ci V P tabs (sel V P tabs) Lv x t η

/-- The proof-only selection by `Finset.toList` (`CITN.suppEnumOf`, citnFinal.lean:564). -/
noncomputable def selToList : SESel d := fun _ _ _ _ tabs t => CITN.suppEnumOf (tabs t)

/-- **`contactQ (p : Prec) : ContactIntProcT d`** (§3 Step 6), table-indexed as
`proposition_accuracy_v3_step8` (SpecV3Prop.lean:483) expects: `contactQE` with the proof-only
selection `selToList` (D-P1; the computable top level supplies its own enumerations). -/
noncomputable def contactQ (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (p : Prec) :
    ContactIntProcT d :=
  (contactQE hd tab p).withSE selToList

/-! ## The D-P1 specifications -/

section Specs

/-- **`ContactIntSpecTAt` for D-P1 procedures**: the body of `ContactIntSpecTAt`
(SpecV3Defs.lean:194) verbatim, for every support enumeration `sEs` of the level tables (one
exponent `C` before all inputs). -/
def ContactIntSpecTEAt (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (a CJ : ℝ) (k₀ : ℕ)
    (contactInt : ContactIntProcE d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
          (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |(contactInt V P tabs sEs Lv x t η).1.valT t M u v -
            a5Fst hd P (P.tableFactor tab) (evalPairL P tabs x)
              (slice t (readFn P (tabs t) u v M))| ≤ η ∧
        |(contactInt V P tabs sEs Lv x t η).2.valT t M u v -
            a5Snd hd P (P.tableFactor tab) (evalPairL P tabs x)
              (slice t (readFn P (tabs t) u v M))| ≤ η) ∧
      ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
        (contactInt V P tabs sEs Lv x t η).1.size + (contactInt V P tabs sEs Lv x t η).2.size ≤
          (Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
      (contactInt V P tabs sEs Lv x t η).1.LayerCCP t ∧
      (contactInt V P tabs sEs Lv x t η).2.LayerCCP t

/-- **`ContactEndpointAt` for D-P1 procedures**: the body of `ContactEndpointAt`
(SpecV3Endpoint.lean:71) verbatim, for every support enumeration `sEs`. -/
def ContactEndpointEAt (a CJ : ℝ) (k₀ : ℕ) (contactInt : ContactIntProcE d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
    ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
      (contactInt V P tabs sEs Lv x t η).1.EndpointLE
          (((Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ C
            : ℕ) : ℝ) ∧
      (contactInt V P tabs sEs Lv x t η).2.EndpointLE
          (((Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ C
            : ℕ) : ℝ)

/-- **The D-P1 spec gives the frozen V3 spec for every selection of enumerations.** -/
theorem ContactIntSpecTEAt.withSE {hd : 2 ≤ d} {rt : ℕ} {tab : LocalTable d rt} {a CJ : ℝ}
    {k₀ : ℕ} {ci : ContactIntProcE d} (h : ContactIntSpecTEAt hd tab a CJ k₀ ci) (sel : SESel d) :
    ContactIntSpecTAt hd tab a CJ k₀ (ci.withSE sel) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun V _ _ P tabs Lv x t η ρ => hC V P tabs (sel V P tabs) Lv x t η ρ⟩

/-- **The D-P1 endpoint clause gives the frozen one for every selection.** -/
theorem ContactEndpointEAt.withSE {a CJ : ℝ} {k₀ : ℕ} {ci : ContactIntProcE d}
    (h : ContactEndpointEAt a CJ k₀ ci) (sel : SESel d) :
    ContactEndpointAt a CJ k₀ (ci.withSE sel) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun V _ _ P tabs Lv x t η ρ => hC V P tabs (sel V P tabs) Lv x t η ρ⟩

end Specs

end CritFPTAS.ContactAsm
