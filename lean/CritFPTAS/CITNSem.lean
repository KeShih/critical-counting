import CritFPTAS.CITNDefs
import CritFPTAS.IntegT14Final
import CritFPTAS.IntegT4Nodes

/-!
# CIT-N: the semantic (proof-side) objects and the interface statements

Obligation `citn`; design log `formalization/reports/CITN-design.md`.  This file is **sorry-free**:
it contains the real-valued objects in which the node statements of `CITNNodes.lean` are written,
the two upstream interface statements (copied verbatim from their frozen sources, LOCAL_WORKFLOW
§4c), and proved elementary facts.

## Weighted `L²` on a finite set (contact.md §5.5, Lemmas 7–8)

`wsq μ f = Σ μ f²`, `wip μ f g = Σ μ f g`, `hsSq μ A = Σ_{p,q} μ_p μ_q A(p,q)²` (the squared
Hilbert–Schmidt norm of the operator with kernel `A` on `L²(μ)`), `gramM μ y` (the Gram matrix of
the columns `y_i`), `nysProj μ y Λ` (`Π = Y(G + Λ)⁻¹Y*`), `colProj μ u` (`UU*`, columns `u_k`),
`colProjE` (`UU* ⊗ id_E`).

## Walk objects (contact.md §5.0)

* `lm P w = 1{w live}·mass(|w|)` (the live measure `μ_j`).
* `nCnt P q D = |D(q) ∩ D|` (`I14.typeSet`), `yC P θ J c q` — the clipped kernel column of a centre
  record `c` (dart `δ_c`, type set `D_c`): `1{endDart q = δ_c} 1{N ≤ J} (1+θ)^N`.
* `uCol P θ J cd r k` — the `k`-th column of `U = Y Wᵀ` (padded to width `r`), and `citU` — the
  columns of CIT-N's cut data.
* `Kf`, `K0` — the kernel `K(q,q') = 1{endDart q = endDart q'}(1+θ)^{|D(q)∩D(q')|}` and its clipped
  version; `vD` — the features `v_{(δ,S)}(q) = 1{endDart q = δ}·v_S(q)` (`I4.vS`).
* `stepK P 𝔗 κ p ℓ` — the scalar step operator `L_κ` at `(p, ℓ)`: `Σ_{T ↦ κ} Π law(T)`.
* `exactCore` — the exact core `U_{t+1}^* L_κ U_t` (`[k = 0]` in place of `U_h^*` at the last
  layer: "integration against one").
* `aRun` — the automaton run of a word from a state (the raw dart walk with erased sets, arrivals,
  types and internal liveness), for Lemma 4 and Proposition 11.

## Interface statements (LOCAL_WORKFLOW §4c)

* `EngASpecStmt` — verbatim the statement of `EngA.engA_spec` (v1)
  (`frozen/enga/EngA.lean`, sha256 `4f87c9a497c346136d8d18bb2af57d2b4282960966a188cd475c50c5a43a359b`).
* `InvQUnitLowerStmt` — verbatim the statement of `KLA.invQ_unitLower`
  (`frozen/klakit/KLANodes.lean`, sha256 `34908a94793d6bddf2326fa498f4101f8acf922d6ffafce1dd5e5ce2b9925bcc`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN

open Finset
open scoped RealInnerProductSpace
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## Interface statements -/

/-- **Interface: ENGINE-A** — verbatim the statement of `EngA.engA_spec` (frozen v1,
`frozen/enga/EngA.lean`, sha256 `4f87c9a4…`). -/
def EngASpecStmt : Prop :=
  ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (start : List (Rec U X)) (M D nE cI : ℕ),
    I.Valid D start → ErsLE I start nE → IM.Honest cI → 1 ≤ M →
      |(engA I M start : ℝ) - (target I start : ℝ)| ≤ (I.s : ℝ) / Real.sqrt (M : ℝ) ∧
      sizeQ (engA I M start) ≤ (I.s + I.L + M + Nat.size D + 2) ^ C ∧
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).val =
        engA I M start ∧
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).time ≤
        (I.s + I.L + M + Fintype.card U + nE + start.length + Nat.size D + cI + IM.ceU + IM.ceX +
          2) ^ C

/-- **Interface: K-LA** — verbatim the statement of `KLA.invQ_unitLower` (frozen,
`frozen/klakit/KLANodes.lean`, sha256 `34908a94…`). -/
def InvQUnitLowerStmt : Prop :=
  ∀ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ), (∀ i, L i i = 1) → (∀ i j, i < j → L i j = 0) →
    L * invQ n L = 1

/-! ## Weighted `L²` on a finite set -/

section Weighted

variable {ι : Type*} [Fintype ι]

/-- `‖f‖²_μ = Σ μ f²`. -/
noncomputable def wsq (μ : ι → ℝ) (f : ι → ℝ) : ℝ := ∑ p, μ p * f p ^ 2

/-- `⟨f, g⟩_μ = Σ μ f g`. -/
noncomputable def wip (μ : ι → ℝ) (f g : ι → ℝ) : ℝ := ∑ p, μ p * f p * g p

/-- The squared Hilbert–Schmidt norm on `L²(μ)` of the operator with kernel `A`. -/
noncomputable def hsSq (μ : ι → ℝ) (A : ι → ι → ℝ) : ℝ := ∑ p, ∑ q, μ p * μ q * A p q ^ 2

/-- The Gram matrix `G = Y*Y` of the columns `y_i` in `L²(μ)`. -/
noncomputable def gramM (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i k => wip μ (y i) (y k)

/-- The regularized Nyström projection `Π = Y(G + diag Λ)⁻¹Y*` (contact.md Lemma 7). -/
noncomputable def nysProj (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ) (f : ι → ℝ) :
    ι → ℝ :=
  fun p => ∑ i, ∑ k, y i p * (gramM μ y + Matrix.diagonal Λ)⁻¹ i k * wip μ (y k) f

/-- `UU*` for the columns `u_k`: `f ↦ Σ_k u_k ⟨u_k, f⟩_μ`. -/
noncomputable def colProj (μ : ι → ℝ) {m : ℕ} (u : Fin m → ι → ℝ) (f : ι → ℝ) : ι → ℝ :=
  fun p => ∑ k, u k p * wip μ (u k) f

/-- `UU* ⊗ id_E` on `E`-valued functions. -/
noncomputable def colProjE (μ : ι → ℝ) {m : ℕ} (u : Fin m → ι → ℝ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Z : ι → E) : ι → E :=
  fun p => ∑ k, u k p • ∑ p', (μ p' * u k p') • Z p'

end Weighted

/-! ## Walk objects -/

section Walk

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

open Classical in
/-- **The live measure** `μ_s(w) = 1{w live}·mass(s)` (the decidability of `I4.liveInt`). -/
noncomputable def lm (P : DirectedProblem V d) {s : ℕ} (w : Word d s) : ℝ :=
  if P.live w then mass d s else 0

/-- `|D(q) ∩ D|` for a type list `D`. -/
def nCnt (P : DirectedProblem V d) {s : ℕ} (q : Word d s) (D : List (V × MoveType V d)) : ℕ :=
  (I14.typeSet P q ∩ D.toFinset).card

/-- **The clipped kernel column of a centre record** (contact.md §5.0: `y_w(q) = K₀(q,w)·live(w)`,
`K₀ = (1+θ)^N 1{N ≤ J₀} 1{endDart q = endDart w}`), in terms of the record's dart and type set. -/
noncomputable def yC (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) (c : HRec V d) {s : ℕ}
    (q : Word d s) : ℝ :=
  match c.u with
  | .dead => 0
  | .dart p v =>
    if I14.endDart P q = some (p, v) ∧ nCnt P q c.D ≤ J then (1 + θ) ^ nCnt P q c.D else 0

/-- **The `k`-th column of `U = Y Wᵀ`** of cut data `cd`, padded to width `r`:
`u_k = Σ_i W[k,i] y_i` (contact.md Lemma 8: `U = Y L^{-T} D̂`, `W = D̂ L⁻¹`). -/
noncomputable def uCol (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) (cd : CutD V d) (r : ℕ)
    (k : Fin r) {s : ℕ} (q : Word d s) : ℝ :=
  if hk : k.val < cd.cs.length then
    ∑ i, (cd.W ⟨k.val, hk⟩ i : ℝ) * yC P θ J (cd.cs.get i) q
  else 0

/-- **The columns of CIT-N's cut data** (parameter record `q`, horizon `h`). -/
noncomputable def citU (P : DirectedProblem V d) (q : Par) (h : ℕ) :
    (j : ℕ) → Fin (widthOf P (citCuts P q h) h) → Word d j → ℝ :=
  fun j k w => uCol P (q.θ : ℝ) q.J (cutAt P (citCuts P q h) j) _ k w

/-- **The kernel** `K(q,q') = 1{endDart q = endDart q'}(1+θ)^{|D(q)∩D(q')|}` (block-diagonal over
end darts). -/
noncomputable def Kf (P : DirectedProblem V d) (θ : ℝ) {s : ℕ} (q q' : Word d s) : ℝ :=
  if I14.endDart P q = I14.endDart P q' then
    (1 + θ) ^ (I14.typeSet P q ∩ I14.typeSet P q').card else 0

/-- **The clipped kernel** `K₀ = K·1{N ≤ J₀}`. -/
noncomputable def K0 (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) {s : ℕ} (q q' : Word d s) : ℝ :=
  if (I14.typeSet P q ∩ I14.typeSet P q').card ≤ J then Kf P θ q q' else 0

/-- **The features** `v_{(δ,S)}(q) = 1{endDart q = δ}·θ^{|S|/2} 1{S ⊆ D(q)}`, so that
`Σ v v' = K` on live words (`I4.kernel_eq`). -/
noncomputable def vD (P : DirectedProblem V d) (θ : ℝ) {s : ℕ}
    (x : (Option V × V) × Finset (V × MoveType V d)) (q : Word d s) : ℝ :=
  if I14.endDart P q = some x.1 then I4.vS P θ x.2 q else 0

/-- **The scalar step operator `L_κ` at `(p, ℓ)`**: `Σ_{T ∈ Π supp, key(p,ℓ,T) = κ} Π law(T)` on a
live history (`tableStep` with the indicator of `κ`), `0` on a dead one. -/
noncomputable def stepK (P : DirectedProblem V d) (𝔗 : PublicTable V d) (κ : TKey V d) {t : ℕ}
    (p : Word d t) (ℓ : Letter d) : ℝ :=
  match P.run p with
  | some st =>
    ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t st.pred st.cur ℓ),
      if ((t, st.pred, st.cur, ℓ, List.ofFn (P.report p T)) : TKey V d) = κ then
        ∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ) else 0
  | none => 0

/-- **The exact core** of layer `t` and key `κ` for the columns `u` (width `r`, horizon `h`):
`(U_{t+1}^* L_κ U_t)[k,i] = Σ_w μ_{t+1}(w) u_{t+1,k}(w) (L_κ u_{t,i})(w)`; at the last layer
(`t + 1 = h`) `u_{h,k}` is replaced by `1{k = 0}` ("integration against one"). -/
noncomputable def exactCore (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (u : (j : ℕ) → Fin r → Word d j → ℝ) (t : ℕ) (κ : TKey V d) (k i : Fin r) : ℝ :=
  ∑ w : Word d (t + 1), lm P w *
    (if t + 1 < h then u (t + 1) k w else if k.val = 0 then 1 else 0) *
    stepK P 𝔗 κ (Fin.tail w) (w 0) * u t i (Fin.tail w)

/-! ### The automaton run of a word (the raw dart walk), for Lemma 4 and Proposition 11 -/

/-- The run of the walk automaton on a word `x` (most recent letter first) from the state `u`:
final state, all erased vertices, all arrivals, the departure types, internal liveness (every move
alive and every arrival outside the erased sets of the earlier moves of `x`). -/
def aRun (P : DirectedProblem V d) (u : WSt V) :
    {m : ℕ} → Word d m → WSt V × List V × List V × List (V × MoveType V d) × Bool
  | 0, _ => (u, [], [], [], true)
  | _ + 1, x =>
    let R := aRun P u (Fin.tail x)
    let st := cStep P wSpec 0 (R.1, 0, 0, 0) (x 0)
    (st.1.1, R.2.1 ++ st.2.2.1, R.2.2.1 ++ st.2.1.toList, R.2.2.2.1 ++ hType R.1 (x 0),
      R.2.2.2.2 && decide (st.2.2.2 = 1) && !hit st.2.1 R.2.1)

/-- The erased set `E(p)` of a history (run from the root dart). -/
def ersOf (P : DirectedProblem V d) {j : ℕ} (p : Word d j) : List V :=
  (aRun P (.dart none P.root) p).2.1

/-- **The crossing factor** `α_E(x) = Π_l 1{y_l(x) ∉ E}` of a continuation `x` from the state `u`
(dead or missing arrivals count as avoiding). -/
def alphaE (P : DirectedProblem V d) (E : List V) (u : WSt V) {m : ℕ} (x : Word d m) : ℝ :=
  if (aRun P u x).2.2.1.all (fun y => !decide (y ∈ E)) then 1 else 0

/-- **The `p`-independent multiplier of Lemma 4**:
`m_a(x,q) = (1+θ)^{N_x(q)} 1{a + N_x(q) ≤ J₀} ilive_δ(x) 1{endDart_δ(x) = endDart q}`, a function of
the end dart `δ` of the prefix (not of the prefix). -/
noncomputable def mMul (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) (δ : Option V × V) {m s : ℕ}
    (x : Word d m) (q : Word d s) (a : ℕ) : ℝ :=
  let R := aRun P (.dart δ.1 δ.2) x
  let N := (I14.typeSet P q ∩ R.2.2.2.1.toFinset).card
  if a + N ≤ J ∧ R.2.2.2.2 = true ∧ R.1.toDart = I14.endDart P q then (1 + θ) ^ N else 0

/-! ### Predicates used by the node statements (hypotheses on concrete objects) -/

/-- **Near-contraction** of the columns `u` at a cut: `‖U x‖²_μ ≤ (1+κ)²‖x‖²`. -/
def NCAt (P : DirectedProblem V d) {j r : ℕ} (u : Fin r → Word d j → ℝ) (κ : ℝ) : Prop :=
  ∀ x : Fin r → ℝ, wsq (lm P) (fun w => ∑ k, x k * u k w) ≤ (1 + κ) ^ 2 * ∑ k, x k ^ 2

/-- **(SUB) at the cut `j`** (contact.md Theorem 10): for all complete `E`, unit key data and
terminal vector, `|⟨b_j, (1 − UU*)Z⟩_{μ_j}| ≤ ε ‖Z‖_{μ_j}`, `b_j` the adjoint continuation vector
(`I14.contVec`) with suffix length `h − j`. -/
def SubAt (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h j : ℕ) {r : ℕ}
    (u : Fin r → Word d j → ℝ) (ε : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : TKey V d → E →L[ℝ] E) (v : E), (∀ κ, ‖M κ‖ ≤ 1) → ‖v‖ ≤ 1 → ∀ Z : Word d j → E,
      |∑ w, lm P w * ⟪I14.contVec P 𝔗 (toTM M 𝔗.k) v j (h - j) w, Z w - colProjE (lm P) u Z w⟫| ≤
        ε * Real.sqrt (∑ w, lm P w * ‖Z w‖ ^ 2)

/-- **The key lists**: duplicate-free, of the right time, and containing every key queried by a
live step at a history of length `t`. -/
def KeysOK (P : DirectedProblem V d) (𝔗 : PublicTable V d) (ks : ℕ → List (TKey V d)) (h : ℕ) :
    Prop :=
  ∀ t < h, (ks t).Nodup ∧ (∀ κ ∈ ks t, κ.1 = t) ∧
    ∀ (w : Word d t) (st : WalkState V), P.run w = some st → ∀ (ℓ : Letter d)
      (T : Fin 𝔗.k → List V), (∀ i, T i ∈ 𝔗.supp i t st.pred st.cur ℓ) →
        ((t, st.pred, st.cur, ℓ, List.ofFn (P.report w T)) : TKey V d) ∈ ks t

/-- **(CORES)**: at every layer the cores are within `ζ` of the exact cores, in entrywise `ℓ¹`
summed over the keys. -/
def CoreErr (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (ζ : ℝ) : Prop :=
  ∀ t < h, ((ks t).map fun κ => ∑ k, ∑ i, |(core t κ k i : ℝ) - exactCore P 𝔗 h r u t κ k i|).sum
    ≤ ζ

end Walk

/-! ## Proved elementary facts -/

section Easy

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- `citN` is the objective `mkObj` of its parts (definitional). -/
theorem citN_eq [Fintype V] (p : Prec) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ) :
    citN p V P 𝔗 sE h η =
      mkObj (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h) h (citKs P sE)
        (coreOf P 𝔗 sE (mkPar p (Fintype.card V) h η) h
          (citCuts P (mkPar p (Fintype.card V) h η) h)
          (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h)) :=
  rfl

theorem one_le_foldr_max (l : List ℕ) : 1 ≤ l.foldr max 1 := by
  induction l with
  | nil => simp
  | cons a l ih => exact le_trans ih (le_max_right _ _)

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 1 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- The width is at least `1`. -/
theorem one_le_widthOf (P : DirectedProblem V d) (cu : Array (CutD V d)) (h : ℕ) :
    1 ≤ widthOf P cu h :=
  one_le_foldr_max _

/-- Every cut's centre count is at most the width. -/
theorem length_le_widthOf (P : DirectedProblem V d) (cu : Array (CutD V d)) {h j : ℕ}
    (hj : j < h) : (cutAt P cu j).cs.length ≤ widthOf P cu h :=
  le_foldr_max (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

/-- **The endpoint bound** (SPEC-V3 `ContactEndpointAt` at the CIT level): `f = e = e₀`, so both
endpoint vectors have norm `1` (for `r ≥ 1`). -/
theorem mkObj_endpointLE (r h : ℕ) (hr : 1 ≤ r) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) :
    (mkObj r h ks core).EndpointLE 1 := by
  have key : ∑ p : Fin r, (((e0 r p : ℚ) : ℝ)) ^ 2 = 1 := by
    rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
    · simp [e0]
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [e0, this]
    · simp
  refine ⟨?_, ?_⟩ <;>
    (change ∑ p : Fin r, ((e0 r p : ℚ) : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2; rw [key]; norm_num)

/-- **The endpoint bound of CIT-N.** -/
theorem citN_endpointLE [Fintype V] (p : Prec) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ) : (citN p V P 𝔗 sE h η).EndpointLE 1 :=
  mkObj_endpointLE _ _ (one_le_widthOf _ _ _) _ _

/-- **The CIT-N key lists are good** (K-ENUM coverage `key_mem_effKeysAtList`, deduplication). -/
theorem citKs_ok [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (h : ℕ) : KeysOK P 𝔗 (citKs P sE) h := by
  intro t _
  refine ⟨List.nodup_dedup _, fun κ hκ => ?_, fun w st hst ℓ T hT => ?_⟩
  · exact fst_of_mem_effKeysAtList P _ sE (List.mem_dedup.1 hκ)
  · exact List.mem_dedup.2 (key_mem_effKeysAtList P (Finset.card_le_univ _) sE w hst ℓ hT)

end Easy

end CritFPTAS.CITN
