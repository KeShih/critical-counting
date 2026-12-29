import CritFPTAS.SCPhi2Read
import CritFPTAS.d6phiFinal
import CritFPTAS.SCZ12

/-!
# D6 round 2: proved helpers and proved nodes (`d6phi2Defs`, sorry-free)

Obligation `d6phi2`.  Design log: `reports/SCPHI2-design.md` §§5–6.  Every declaration here is
**proved** (standard axioms); the frozen statements with `sorry` are in the skeleton
`d6phi2Nodes` only.

* `walk_concat` — concatenation of two walks sharing an endpoint (list arithmetic).
* **`filter_g9_slope`** (round-1 D-1/D-2; R04 §4.9, Lemma F (f) on `FGeom`, in slope form): every
  genuine (G9) record at which (I4) holds passes the slope test `t ≤ S₉(m + K₉)`.
* **`filter_exact2`** (FILTER v2, Lemma F (e)+(f) on genuine terms): the version-2 indicator is `1`
  on genuine terms, from the v1 `Filter.filter_exact` (root, proved) and `filter_g9_slope`.
* **`length_key`** (LENGTH v2, for names refined by `k`): from the v1 `length_name` (root, proved).
* **`z12_factor_mean`** (round-1 D-10, the per-placement core of the (Z12)-integrated form): the
  trial average of the (Z12) factors of a family of records with distinct reads and disjoint emitting
  labels is the O_*-direct product `∏_a ∏_{j∈D∩J_a} u_{aj}` (reused `SC.Z12.z12_mean`).
* `k4case2_cases` — the (K4) list is exhaustive (by definition).

**Statement review (2026-12-23).** The (Z12) factor now reads the record's **physical** codes on the
path (`Vals2.Vals.rdCode/emCode`, HIGH-2): `z12_factor_mean` is stated for any family of code sets,
and `z12Avg`, `zDirect` read the physical codes.  `a20Law_prob` uses the accessor `Ok.a20pos` (the
`Ok` conjunction gained the PARAMS-SC #47 clause).

Reused (exact names): `Filter.filter_exact`, `length_name` (`d6phiFinal`, root, proved);
`SC.Z12.z12_mean`, `SC.Z12.phaseProd`, `SC.Z12.emitProd`, `SC.Z12.readProd`, `SC.Z12.expect`
(`SCZ12`, root); `PhiConst2.g9_slope` (`SCPhi2Const`); `List.isChain_append`, `List.IsChain.tail`,
`List.isChain_cons` (Mathlib).
-/

namespace CritFPTAS.SC.Phi

open Finset

namespace Filter

variable {V : Type*}

/-- **Concatenation of walks** (**proved**): if `κ` starts where `A` ends, `A ++ κ.tail` is a walk from
the start of `A` to the end of `κ` with `|A| + |κ| − 1` vertices. -/
theorem walk_concat {G : SimpleGraph V} {A κ : List V} (hA : IsWalk G A) (hκ : IsWalk G κ)
    (hj : κ.head? = A.getLast?) :
    IsWalk G (A ++ κ.tail) ∧ (A ++ κ.tail).head? = A.head? ∧
      (A ++ κ.tail).getLast? = κ.getLast? ∧ (A ++ κ.tail).length + 1 = A.length + κ.length := by
  obtain ⟨hAne, hAc⟩ := hA
  obtain ⟨hκne, hκc⟩ := hκ
  cases κ with
  | nil => exact absurd rfl hκne
  | cons z κ' =>
    simp only [List.head?_cons, List.tail_cons] at hj ⊢
    have hκc' := List.isChain_cons.mp hκc
    refine ⟨⟨by simp [hAne], List.isChain_append.mpr ⟨hAc, hκc'.2, ?_⟩⟩, ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [← hj] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact hκc'.1 y hy
    · cases A with
      | nil => exact absurd rfl hAne
      | cons a A' => simp
    · cases κ' with
      | nil => simp [hj]
      | cons y κ'' =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simp
    · simp; omega

namespace FGeom

variable [DecidableEq V] (X : FGeom V)

/-- **Lemma F (f) on `FGeom`, slope form** (**proved**; R04 §4.9: "`dist(v_o, w) ≤ dist(v_o, z) +
dist(z, w) ≤ m + D_c`. … (I4) gives `dist(w, v_o) ≥ δt − C_Z`. Hence `t ≤ (m + D_c + C_Z)/δ`"; D-1
slope form `t ≤ S(m + K₉)`): a genuine (G9) record `(r_a, A, r_r, L)` at whose receiving end (I4)
holds passes the test `t ≤ S₉(m + K₉)`. -/
theorem filter_g9_slope (K : PhiConst2) (hK : K.Ok) {G0 β : ℕ} (hX : X.FFacts K.Dc G0 β)
    (z : X.Row × List V × X.Row × List V) (hz : X.IsG9W K.Dc z.1 z.2.1 z.2.2.1 z.2.2.2)
    (hI4 : ∀ w, z.2.2.2.getLast? = some w →
      X.I4At K.deltaZ1 K.CZ (X.pos z.1) w (z.2.2.2.length - 1)) :
    X.g9Pass K.S9 K.K9 z := by
  obtain ⟨ra, A, rr, L⟩ := z
  obtain ⟨hAm, -, -, hL, κ, hκ, hκh, hκl, hκlen⟩ := hz
  simp only at hAm hL hκh hκl hκlen hI4 ⊢
  have hAleg : A ∈ X.legs ra := hX.main_sub ra hAm
  have hAw : IsWalk X.G A := (hX.i1c ra A hAleg).2
  have hAh : A.head? = some (X.v (X.pos ra)) := hX.leg_head ra A hAleg
  have hLne : L ≠ [] := by
    rcases hL with h | ⟨_, _, _, h⟩
    · rw [h]; exact List.cons_ne_nil _ _
    · exact h
  obtain ⟨w, hw⟩ : ∃ w, L.getLast? = some w := by
    cases hLl : L.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hLl) hLne
    | some w => exact ⟨w, rfl⟩
  obtain ⟨hμw, hμh, hμl, hμlen⟩ := walk_concat hAw hκ hκh
  have hb := hI4 w hw (A ++ κ.tail) hμw (by rw [hμh, hAh]) (by rw [hμl, hκl, hw])
  unfold g9Pass FG9s
  simp only
  apply K.g9_slope hK
  have hlen : ((A ++ κ.tail).length - 1 : ℕ) ≤ (A.length - 1) + K.Dc := by omega
  have hlen' : (((A ++ κ.tail).length - 1 : ℕ) : ℝ) ≤ ((A.length - 1 : ℕ) : ℝ) + K.Dc := by
    exact_mod_cast hlen
  linarith

/-- **FILTER v2 on genuine terms** (**proved** from the v1 `Filter.filter_exact` and
`filter_g9_slope`; R04 Lemma F (e) with (f): "every unshifted witness whose arriving row is ordinary
… satisfies `t ≤ C_1(1+m)`", in slope form; round-1 K-ID item: "The (G9) factor of D-2 must be
shown to be 1 on genuine terms. This is Lemma F(f) on genuine terms, never piecewise"): with genuine
unshifted and shifted witness lists (v1 hypotheses), genuine (G9) records and (I4) at their receiving
ends (the SC-SHORTENING.I4 input), the version-2 filter indicator is `1`. -/
theorem filter_exact2 (K : PhiConst2) (hK : K.Ok) {G0 β : ℕ} (hX : X.FFacts K.Dc G0 β)
    (un : List (X.Row × X.Row × List V × List V)) (sh : List (X.Row × List V × ℕ))
    (g9 : List (X.Row × List V × X.Row × List V))
    (hun : ∀ x ∈ un, X.IsUnW K.Dc x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ X.pos x.1 < X.pos x.2.1)
    (hsh : ∀ y ∈ sh, ∃ Ω, X.IsStarW y.1 y.2.1 y.2.2 Ω ∨ (X.IsStrW y.1 y.2.1 y.2.2 Ω ∧ Ω ≠ X.owner y.1) ∨
      (X.IsStrW y.1 y.2.1 y.2.2 Ω ∧ Ω = X.owner y.1))
    (hg9 : ∀ z ∈ g9, X.IsG9W K.Dc z.1 z.2.1 z.2.2.1 z.2.2.2)
    (hI4 : ∀ z ∈ g9, ∀ w, z.2.2.2.getLast? = some w →
      X.I4At K.deltaZ1 K.CZ (X.pos z.1) w (z.2.2.2.length - 1)) :
    X.filterInd2 K.Dc K.S9 K.K9 un sh g9 = 1 := by
  rw [X.filterInd2_of_g9 (fun z hz => X.filter_g9_slope K hK hX z (hg9 z hz) (hI4 z hz))]
  exact filter_exact X hX un sh hun hsh

end FGeom

end Filter

/-! ## LENGTH v2 for names refined by `k` -/

variable {d : ℕ}

/-- **LENGTH for v2 names** (**proved** from the v1 `length_name`; `readout.md:29–31`: "`k ≥ 1,
0 ≤ G ≤ m, m ≤ G+l+Ck`"; R-G1; `readout.md:72, 83`): for an implicit record of the universe
(provenance from a valid original placement of the generator), its key's scheduled interval
satisfies the M2 `length` bounds with `C = c1WL + 2g + 4`. -/
theorem length_key (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) {t : ℕ} {I : IRec2 d}
    (hI : I ∈ univ2 K Gn t) (hshape : I.base.implicitShape = true) {H : ℕ}
    {a : AH.SchedInterval (t + 1) H} (ha : (I.key K).schedIv t H = some a) :
    1 ≤ (I.key K).k ∧ (I.key K).G ≤ a.len ∧
      a.len ≤ (I.key K).G + (I.key K).l + (K.c1WL + 2 * K.g + 4) * (I.key K).k ∧
      (∀ x, (I.key K).kind = NK.D x → (I.key K).G ≤ a.off) := by
  have hprov := provGen_provOK horig (mem_univ2 hI).1
  have hfree : I.base.tkind ≠ OKind.wall := by
    intro hw; unfold IRec.implicitShape at hshape; simp [hw] at hshape
  obtain ⟨h1, h2, h3, h4⟩ := length_name K.toV1 hK.v1 I.base hprov hfree
  have hlen : a.len = I.base.padLen K.toV1 ∧ a.off = I.base.offS K.toV1 := by
    unfold NameKey.schedIv at ha
    split_ifs at ha with hc
    cases ha
    exact ⟨rfl, rfl⟩
  refine ⟨h1, ?_, ?_, fun x hx => ?_⟩
  · rw [hlen.1]; exact h2
  · rw [hlen.1]; exact h3
  · rw [hlen.2]
    apply h4
    simp only [IRec2.key] at hx
    unfold IRec.nk at hx
    cases htk : I.base.tkind <;> rw [htk] at hx <;> simp at hx ⊢

/-! ## The (Z12)-integrated form, per placement (D-10) -/

section Z12

variable {V : Type}

/-- **The (Z12) trials integrated first, per placement** (**proved**; round-1 D-10: "Expose the
(Z12)-integrated form of Φ as a lemma (integrate the (Z12) trials before the rest of H)";
`shortening.md:145`: "A family of distinct reads can all be answered in expectation"; FIX-4: "Average
the (Z12) trials by the per-term identity before combination §1 fixes the hidden data"): for a family
of records with pairwise disjoint reads and pairwise disjoint emitting labels, the trial average of
the product of their (Z12) factors is the O_*-direct product over the union of reads and labels. -/
theorem z12_factor_mean (K : PhiConst2) (hK : K.Ok) (X : Hid2.HidIdx V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (u : ℕ → ℕ → ℂ) {ι : Type*} [DecidableEq ι]
    (rd em : ι → Finset ℕ) (R : Finset ι)
    (hRd : (R : Set ι).PairwiseDisjoint (fun I => Vals2.readsA X (rd I)))
    (hEm : (R : Set ι).PairwiseDisjoint em) :
    ∑ ω, (Hid2.z12Law K X ω : ℂ) * ∏ I ∈ R, Vals2.z12Fac K X u (rd I) (em I) ω =
      ∏ a ∈ R.biUnion (fun I => Vals2.readsA X (rd I)), ∏ j ∈ R.biUnion em ∩ Hid2.JA X a, u a.1 j := by
  have hε : 0 < K.epsZ12 := hK.2.2.2.2.1
  have hC : 0 ≤ K.CZ12 := hK.2.2.2.2.2.1
  have hsplit : ∀ ω, ∏ I ∈ R, Vals2.z12Fac K X u (rd I) (em I) ω =
      SC.Z12.phaseProd K.BZ12 (Hid2.JA X) (Hid2.ℓA X) (fun a j => u a.1 j)
        (R.biUnion em) (R.biUnion (fun I => Vals2.readsA X (rd I))) ω := by
    intro ω
    unfold Vals2.z12Fac SC.Z12.phaseProd SC.Z12.emitProd SC.Z12.readProd
    rw [Finset.prod_mul_distrib, Finset.prod_biUnion hRd]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.biUnion_inter, Finset.prod_biUnion]
    intro I hI J hJ hIJ
    exact Disjoint.mono inter_subset_left inter_subset_left (hEm hI hJ hIJ)
  simp_rw [hsplit]
  have := SC.Z12.z12_mean hε hC (Hid2.JA X) (Hid2.ℓA X) hℓ (fun a j => u a.1 j)
    (R.biUnion em) (R.biUnion (fun I => Vals2.readsA X (rd I)))
  unfold SC.Z12.expect at this
  unfold Hid2.z12Law
  unfold PhiConst2.BZ12
  exact this

end Z12


/-! ## The (A20)-fin law and the M2 hidden law (proved) -/

section A20

/-- **The (A20)-fin grid weights sum to one** (**proved**; `SCAn.A20.a20_grid_moments` at `m = n = 0`,
`a20Mom 0 0 = 1`). -/
theorem a20Wt_sum (ε C : ℝ) (hC : 0 < C) (M : ℕ) :
    ∑ jk, SCAn.A20.a20Wt ε C M jk = 1 := by
  have h := SCAn.A20.a20_grid_moments ε C hC M (Nat.zero_le M) (Nat.zero_le M)
  simp only [pow_zero, mul_one] at h
  have h0 : SCAn.A20.a20Mom 0 0 = 1 := by simp [SCAn.A20.a20Mom]
  rw [h0] at h
  exact_mod_cast h

/-- **The (A20)-fin law of `PhiIn2` is a probability law** (**proved**; nonnegativity from the A20-POS
clause of `PhiConst2.Ok`). -/
theorem a20Law_prob {Pth : Type} (K : PhiConst2) (hK : K.Ok) (In : PhiIn2 d Pth) :
    (∀ a, 0 ≤ In.a20Law K a) ∧ ∑ a, In.a20Law K a = 1 := by
  have hpos : ∀ u v : ℝ, 0 ≤ SCAn.A20.a20Dens K.ε0 (SCAn.A20.a20C K.ε0) K.M20 u v :=
    hK.a20pos
  have hC : 0 < SCAn.A20.a20C K.ε0 := SCAn.A20.a20C_pos hK.1.2.2.2.2
  refine ⟨fun a => Finset.prod_nonneg fun τ _ => ?_, ?_⟩
  · unfold SCAn.A20.a20Wt
    exact div_nonneg (hpos _ _) (by positivity)
  · unfold PhiIn2.a20Law
    rw [← Fintype.prod_sum (fun _ jk => SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 jk)]
    rw [a20Wt_sum _ _ hC]
    simp

/-- **Adding finite atoms keeps a probability law** (**proved**). -/
theorem withA20_isProb {H A : Type} [MeasurableSpace H] [MeasurableSpace A] [Fintype A]
    (μ : MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure μ] (w : A → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    MeasureTheory.IsProbabilityMeasure (Hid2.withA20 μ w) := by
  constructor
  unfold Hid2.withA20
  rw [MeasureTheory.Measure.finsetSum_apply]
  simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul]
  have hm : ∀ a : A, (μ.map fun η => (η, a)) Set.univ = 1 := fun a => by
    have hmeas : Measurable fun η : H => (η, a) := Measurable.prodMk measurable_id measurable_const
    rw [MeasureTheory.Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
      MeasureTheory.measure_univ]
  simp only [hm, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw0 a), hw1, ENNReal.ofReal_one]

end A20

/-! ## The (Z12)-integrated and the O_*-direct forms of Φ v2 (definitions for D-10) -/

section D10

variable {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
  (Gn : UnivGen d) (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag)
  (obs : Word d t × (Fin t → Fin m) → Finset ℕ)

/-- The input bundle of Φ v2 at the definitional nodes (abbreviation). -/
noncomputable abbrev In2 := Vals2.mkIn K P X Gn Vl obs

/-- **The (Z12)-free weight of a record** (the v2 weight with the (Z12) factor removed). -/
noncomputable def wFun0 (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X)
    (a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)) (v : ℂ) : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.C (PhiIn.sgnC I.base.sgn * Vals2.val0 X Vl p I (Hid2.drop K X η) v *
      (In2 K P X Gn Vl obs).a20Fac K p I η a) *
    PhiIn.monoU I.base.udeg * MvPolynomial.X 3 ^ I.base.cost K.toV1 * MvPolynomial.X 5 ^ I.base.aux

/-- **The trial average of the (Z12) factors of a placement** (D-10). -/
noncomputable def z12Avg (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X)
    (R D : Finset (IRec2 d)) : ℂ :=
  ∑ ω, (Hid2.z12Law K X ω : ℂ) *
    ((∏ I ∈ R, Vals2.z12Fac K X (Vl.uZ p (Hid2.drop K X η)) (Vl.rdCode p I) (Vl.emCode p I) ω) *
      ∏ J ∈ D, Vals2.z12Fac K X (Vl.uZ p (Hid2.drop K X η)) (Vl.rdCode p J) (Vl.emCode p J) ω)

/-- **The O_*-direct (Z12) value of a placement** (`shortening.md:145`: "A read requests
`∏_{j∈D∩J_a} u_{aj}`"), over the physical read and label codes of the placement on the path. -/
noncomputable def zDirect (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X)
    (R D : Finset (IRec2 d)) : ℂ :=
  ∏ a ∈ (R ∪ D).biUnion (fun I => Vals2.readsA X (Vl.rdCode p I)),
    ∏ j ∈ (R ∪ D).biUnion (Vl.emCode p) ∩ Hid2.JA X a, Vl.uZ p (Hid2.drop K X η) a.1 j

open Classical in
/-- The placement sum with a placement coefficient `c` in place of the (Z12) factors. -/
noncomputable def phiPolyW (c : Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X)
    (a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)) (v : ℂ) : MvPolynomial (Fin 6) ℂ :=
  ∑ R ∈ ((In2 K P X Gn Vl obs).pieceSet K tt).powerset,
    ∑ D ∈ ((In2 K P X Gn Vl obs).nameSet K tt).powerset,
      if PValidR2 K id id ((In2 K P X Gn Vl obs).filt p η) ((In2 K P X Gn Vl obs).obs p) R D then
        MvPolynomial.C (c R D) *
          ((∏ I ∈ R, wFun0 K P X Gn Vl obs p I η a v) * ∏ J ∈ D, wFun0 K P X Gn Vl obs p J η a v)
      else 0

/-- Φ v2 with a placement coefficient `c η` (the hidden law and the (A20) sum as in `PhiIn2.phi`). -/
noncomputable def phiW (c : Hid2.Hid K X → Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
    ((In2 K P X Gn Vl obs).a20Law K a : ℂ) *
      MvPolynomial.aeval (PhiIn.evalAt u z v) (phiPolyW K P X Gn Vl obs (c η) tt p η a v)
    ∂(Hid2.muPhi2 K P X)

/-- **Φ v2 in the (Z12)-integrated form** (D-10: "integrate the (Z12) trials before the rest of
H"). -/
noncomputable def phiZ (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ)
    (z v : ℂ) : ℂ :=
  phiW K P X Gn Vl obs (fun η => z12Avg K X Vl p η) tt ext p u z v

/-- **Φ v2 in the O_*-direct form** (W-L §4.2: "Φ as used in combination §§1–3 reads O_* directly";
P-Z12). -/
noncomputable def phiD (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ)
    (z v : ℂ) : ℂ :=
  phiW K P X Gn Vl obs (fun η => zDirect K X Vl p η) tt ext p u z v

/-- The trial average equals the direct value on a family with disjoint records, reads and labels
(**proved** from `z12_factor_mean`). -/
theorem z12Avg_eq_zDirect (hK : K.Ok) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X) {R D : Finset (IRec2 d)}
    (hRD : Disjoint R D)
    (hRd : ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
      (fun I => Vals2.readsA X (Vl.rdCode p I)))
    (hEm : ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint (Vl.emCode p)) :
    z12Avg K X Vl p η R D = zDirect K X Vl p η R D := by
  unfold z12Avg zDirect
  simp_rw [← Finset.prod_union hRD]
  exact z12_factor_mean K hK X hℓ _ (Vl.rdCode p) (Vl.emCode p) (R ∪ D) hRd hEm

/-- Placement coefficients that agree on the valid placements of the universe give the same Φ
(**proved**). -/
theorem phiW_congr (c c' : Hid2.Hid K X → Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (h : ∀ η R D, R ⊆ (In2 K P X Gn Vl obs).pieceSet K tt →
      D ⊆ (In2 K P X Gn Vl obs).nameSet K tt →
      PValidR2 K id id ((In2 K P X Gn Vl obs).filt p η) ((In2 K P X Gn Vl obs).obs p) R D →
      c η R D = c' η R D) :
    phiW K P X Gn Vl obs c tt ext p u z v = phiW K P X Gn Vl obs c' tt ext p u z v := by
  classical
  have key : ∀ η a, phiPolyW K P X Gn Vl obs (c η) tt p η a v =
      phiPolyW K P X Gn Vl obs (c' η) tt p η a v := by
    intro η a
    unfold phiPolyW
    refine Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun D hD => ?_
    by_cases hv : PValidR2 K id id ((In2 K P X Gn Vl obs).filt p η) ((In2 K P X Gn Vl obs).obs p) R D
    · rw [if_pos hv, if_pos hv, h η R D (Finset.mem_powerset.mp hR) (Finset.mem_powerset.mp hD) hv]
    · rw [if_neg hv, if_neg hv]
  unfold phiW
  simp only [key]

/-- **The forecast footprint** (D-8, PRED P3: "The forecast footprint is `N[v_j]`, before any slot
choice"): the closed neighbourhood, with no slot argument (by typing).  **Vocabulary** (statement
review LOW-5): no Φ v2 object reads it yet; typing `Vals.foreP` on `η` restricted to `N[v_j]` is owed
by SC-PROJECTION / SC-LEVELS. -/
def foreFootprint (P : DirectedProblem V d) (v : V) : Finset V :=
  insert v (Finset.univ.filter (P.G.Adj v))

end D10

/-- The (K4) case list is exhaustive (**proved**; by definition, every input gets one of the four
cases). -/
theorem k4case2_cases {n : ℕ} (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : Probe2Layout.PTree n)
    (J : ℕ → Fin (n + 1)) (stopped : List (Fin (n + 1)) → Prop) :
    K4.k4case2 L b Bbuf ω g T0 J stopped = .a ∨ K4.k4case2 L b Bbuf ω g T0 J stopped = .b ∨
      K4.k4case2 L b Bbuf ω g T0 J stopped = .c ∨ K4.k4case2 L b Bbuf ω g T0 J stopped = .d := by
  cases K4.k4case2 L b Bbuf ω g T0 J stopped <;> simp

end CritFPTAS.SC.Phi
