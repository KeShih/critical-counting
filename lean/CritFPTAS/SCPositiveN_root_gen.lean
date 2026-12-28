import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[ROOT-GEN]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §13–§14. Proves

`root_gen_proof (hd : 2 ≤ d) (h_ext_dom_gen : PosExtDomGenStmt d) : PosRootGenStmt d`

(the implication from the frozen statement `PosExtDomGenStmt` of `SCPositiveSplit.lean:134`, listed
in `may_assume`, to the frozen statement `PosRootGenStmt` of `SCPositiveSplit.lean:151`), with
constant `C = 1`.

Source (positive.md §2): "At a vertex query the last update has bounded derivatives, so the spin mean
changes by at most `C(b(v)+Σ_{y∼v}f(y))`"; §5: "For a remaining vertex `x` the angle change is
bounded by `a_t(x)=C(h_x+Σ_{y∼x, y∈J_t}u^{J_t}_{x→y})`".

Proof. Let `L = SCGen.kids (S − v) (ord S v)` be the ordered-deletion children of the root `(S, v)`
(any number of them; arity `Fin L.length`).
1. Both families take values in `[0, 1)` on every subproblem (`rg_recFam_range`, induction on `|T|`:
   the children have positive vacancies, so the product `R` is positive and `P = x/(1+x)`, `x ≥ 0`).
2. Vacancy form: `1/(1 − P(S,v)) = 1 + λ_v Π_k (1 − P(T_k,u_k))`, hence by `SCAng.angF_ang`
   `angY(P(S,v)) = angF λ_v (angY ∘ P ∘ children)`, and likewise for `P'` at activity `λ_v e^{θ}`.
3. Parent factor: `|angF (λe^θ) y − angF λ y| ≤ |θ|/2` (`rg_angF_act`: `|arsinh(e^s a) − arsinh a| ≤ |s|`
   for `a ≥ 0`, from `Real.exp_arsinh`).
4. Children: `SCAng.root_lip` (`angF λ` is `1`-Lipschitz from `ℓ¹` at any arity), and
   `h_ext_dom_gen` at each child `(T_k, u_k)`, arrival `v → u_k`, history `[u_k, v]`
   (`v ∉ T_k ⊆ S − v`, `u_k ∈ T_k`, `G.Adj v u_k`): the change is at most `extU [u_k, v]`, which is
   `extDart v u_k` by definition.
5. The child roots `u_k` run over the duplicate-free slot list `ord S v ⊆ N(v)`
   (`rg_kids_map_snd`), so the child sum is at most `Σ_{y∼v} extDart v y` (`extDart_nonneg`).

Reused (exact names): `CritFPTAS.SCAng.angF_ang`, `CritFPTAS.SCAng.root_lip`,
`CriticalCounting.angF`, `CriticalCounting.prod_sech_pos`, `CritFPTAS.SCGen.kids`,
`CritFPTAS.SCGen.mem_kids`, `CritFPTAS.SCGen.kids_root_mem`, `CritFPTAS.SCGen.IsSlotOrder`,
`CritFPTAS.SCPositive.extDart_nonneg`; Mathlib `Real.exp_arsinh`, `Real.arsinh_le_arsinh`,
`Real.exp_half`, `Real.sqrt_mul`, `Real.sqrt_le_iff`, `List.prod_pos`, `Fin.prod_univ_fun_getElem`,
`Fin.sum_univ_fun_getElem`, `List.sum_toFinset`, `Finset.sum_le_sum_of_subset_of_nonneg`.
New (no existing match found): `rg_arsinh_exp_mul_le`, `rg_arsinh_exp_abs`, `rg_angF_act` (the
activity-Lipschitz bound of `angF`), `rg_kids_map_snd`, `rg_recFam_range`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

/-! ## The parent factor: `angF` is `1/2`-Lipschitz in `log λ` -/

/-- `arsinh(e^s a) ≤ arsinh a + s` for `s ≥ 0`. -/
lemma rg_arsinh_exp_mul_le (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Real.arsinh (Real.exp s * a) ≤ Real.arsinh a + s := by
  rw [← Real.exp_le_exp, Real.exp_arsinh, Real.exp_add, Real.exp_arsinh]
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have he2 : 1 ≤ Real.exp s ^ 2 := by nlinarith
  have h1 : Real.sqrt (1 + (Real.exp s * a) ^ 2) ≤ Real.exp s * Real.sqrt (1 + a ^ 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_right he2 (sq_nonneg a)]
  have h2 : (a + Real.sqrt (1 + a ^ 2)) * Real.exp s =
      Real.exp s * a + Real.exp s * Real.sqrt (1 + a ^ 2) := by ring
  rw [h2]
  linarith

/-- `|arsinh(e^s a) − arsinh a| ≤ |s|` for `a ≥ 0`. -/
lemma rg_arsinh_exp_abs {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    |Real.arsinh (Real.exp s * a) - Real.arsinh a| ≤ |s| := by
  rcases le_total 0 s with hs | hs
  · have h1 := rg_arsinh_exp_mul_le a hs
    have h2 : Real.arsinh a ≤ Real.arsinh (Real.exp s * a) :=
      Real.arsinh_le_arsinh.2 (le_mul_of_one_le_left ha (Real.one_le_exp hs))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hs]
    linarith
  · have hn : 0 ≤ -s := by linarith
    have h1 := rg_arsinh_exp_mul_le (Real.exp s * a) hn
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
    have h2 : Real.arsinh (Real.exp s * a) ≤ Real.arsinh a :=
      Real.arsinh_le_arsinh.2 (mul_le_of_le_one_left ha (Real.exp_le_one_iff.2 hs))
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hs]
    linarith

/-- **Parent factor** (`∂_θ arsinh(e^{θ/2} a) ≤ 1/2`): multiplying the activity by `e^θ` moves the
angular update by at most `|θ|/2`, at any arity and for all real inputs. -/
lemma rg_angF_act {k : ℕ} {lam : ℝ} (hl : 0 ≤ lam) (θ : ℝ) (y : Fin k → ℝ) :
    |CriticalCounting.angF (lam * Real.exp θ) y - CriticalCounting.angF lam y| ≤ |θ| / 2 := by
  unfold CriticalCounting.angF
  rw [Real.sqrt_mul hl, ← Real.exp_half]
  have ha : 0 ≤ Real.sqrt lam * ∏ i, (Real.cosh (y i))⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) (CriticalCounting.prod_sech_pos y).le
  have h := rg_arsinh_exp_abs ha (θ / 2)
  rw [abs_div, abs_two] at h
  rw [show Real.sqrt lam * Real.exp (θ / 2) * ∏ i, (Real.cosh (y i))⁻¹ =
      Real.exp (θ / 2) * (Real.sqrt lam * ∏ i, (Real.cosh (y i))⁻¹) by ring]
  exact h

/-! ## Recursion families: children and range -/

section recfam

variable {V : Type*} [DecidableEq V]

/-- The child roots of `kids R l` are the slot list `l`. -/
lemma rg_kids_map_snd (R : Finset V) (l : List V) : (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

/-- The children of `(T, v)` under a slot order: inside `T − v` (so `v` is deleted), rooted at a
live neighbour of `v`. -/
lemma rg_child {G : SimpleGraph V} [DecidableRel G.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {v : V} {p : Finset V × V}
    (hp : p ∈ SCGen.kids (T.erase v) (ord T v)) :
    p.1 ⊆ T.erase v ∧ p.2 ∈ p.1 ∧ p.2 ≠ v ∧ G.Adj v p.2 := by
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
  have hsl : ∀ x ∈ ord T v, x ∈ T.erase v := fun x hx => by
    obtain ⟨hxT, hxv, -⟩ := ((hord T v).2 x).1 hx
    exact mem_erase.2 ⟨hxv, hxT⟩
  have hroot := SCGen.kids_root_mem hsl (hord T v).1 hp
  obtain ⟨-, hne, hadj⟩ := ((hord T v).2 p.2).1 h2
  exact ⟨h1, hroot, hne, hadj⟩

/-- Values of a recursion family with nonnegative activities lie in `[0, 1)` on every subproblem
(induction on `|T|`: the children have positive vacancies). -/
lemma rg_recFam_range {G : SimpleGraph V} [DecidableRel G.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {S : Finset V} {lam : V → ℝ} (hl : ∀ x, 0 ≤ lam x)
    {θ P : Finset V → V → ℝ} (hP : IsRecFam ord S lam θ P) :
    ∀ T ⊆ S, ∀ v ∈ T, 0 ≤ P T v ∧ P T v < 1 := by
  suffices H : ∀ n : ℕ, ∀ T ⊆ S, T.card ≤ n → ∀ v ∈ T, 0 ≤ P T v ∧ P T v < 1 from
    fun T hT v hv => H _ T hT le_rfl v hv
  intro n
  induction n with
  | zero =>
    intro T _ hc v hv
    have := card_pos.2 ⟨v, hv⟩
    omega
  | succ n ih =>
    intro T hTS hc v hv
    have hR : 0 < recProd ord P T v := by
      unfold recProd
      apply List.prod_pos
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨h1, hroot, -, -⟩ := rg_child hord hp
      have hcard : p.1.card ≤ n := by
        have h3 := card_le_card h1
        rw [card_erase_of_mem hv] at h3
        omega
      have := ih p.1 (h1.trans ((erase_subset v T).trans hTS)) hcard p.2 hroot
      linarith [this.2]
    rw [hP T hTS v hv]
    have hx : 0 ≤ lam v * Real.exp (θ T v) * recProd ord P T v :=
      mul_nonneg (mul_nonneg (hl v) (Real.exp_pos _).le) hR.le
    constructor
    · positivity
    · rw [div_lt_one (by linarith)]
      linarith

end recfam

/-- `1/(1 − x/(1+x)) = 1 + x` for `x ≥ 0` (occupancy to vacancy). -/
lemma rg_vac (x : ℝ) (hx : 0 ≤ x) : 1 / (1 - x / (1 + x)) = 1 + x := by
  have h : (1 + x) ≠ 0 := by linarith
  rw [show 1 - x / (1 + x) = 1 / (1 + x) by field_simp; ring, one_div_one_div]

/-- The root of a recursion family in angles: `angY(P(S,v)) = angF (λ_v e^{θ}) (angY ∘ children)`
(the vacancy form `1/z = 1 + λ_v e^θ Π_k z_k`, `SCAng.angF_ang`). -/
lemma rg_root_ang {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {S : Finset V} {lam : V → ℝ}
    (hl : ∀ x, 0 ≤ lam x) {θ P : Finset V → V → ℝ} (hP : IsRecFam ord S lam θ P) {v : V}
    (hv : v ∈ S) :
    angY (P S v) = CriticalCounting.angF (lam v * Real.exp (θ S v))
      (fun i : Fin (SCGen.kids (S.erase v) (ord S v)).length =>
        angY (P (SCGen.kids (S.erase v) (ord S v))[(i : ℕ)].1
          (SCGen.kids (S.erase v) (ord S v))[(i : ℕ)].2)) := by
  set L := SCGen.kids (S.erase v) (ord S v) with hL
  have hr := rg_recFam_range hord hl hP
  set zc : Fin L.length → ℝ := fun i => 1 - P L[(i : ℕ)].1 L[(i : ℕ)].2 with hzc
  have hz : ∀ i, 0 < zc i ∧ zc i ≤ 1 := fun i => by
    obtain ⟨h1, hroot, -, -⟩ := rg_child hord (List.getElem_mem (l := L) i.2)
    have := hr _ (h1.trans ((erase_subset v S).trans subset_rfl)) _ hroot
    simp only [hzc]
    constructor <;> linarith [this.1, this.2]
  have hprod : recProd ord P S v = ∏ i, zc i := by
    unfold recProd
    rw [← hL, hzc]
    exact (Fin.prod_univ_fun_getElem L (fun p => 1 - P p.1 p.2)).symm
  have hl' : 0 ≤ lam v * Real.exp (θ S v) := mul_nonneg (hl v) (Real.exp_pos _).le
  have hrec : 1 / (1 - P S v) = 1 + lam v * Real.exp (θ S v) * ∏ i, zc i := by
    rw [hP S subset_rfl v hv, hprod]
    exact rg_vac _ (mul_nonneg hl' (prod_nonneg fun i _ => (hz i).1.le))
  have h := SCAng.angF_ang hl' zc (fun i => (hz i).1) (fun i => (hz i).2) hrec
  exact h.symm

/-! ## The theorem -/

/-- **[ROOT-GEN]** (`PosRootGenStmt`, `SCPositiveSplit.lean:151`), from **[EXT-DOM-GEN]**
(`PosExtDomGenStmt`, `SCPositiveSplit.lean:134`), with `C = 1`. positive.md §2: "At a vertex query
the last update has bounded derivatives, so the spin mean changes by at most
`C(b(v)+Σ_{y∼v}f(y))`". -/
theorem root_gen_proof {d : ℕ} (hd : 2 ≤ d) (h_ext_dom_gen : PosExtDomGenStmt d) :
    PosRootGenStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄ hF4
  refine ⟨1, zero_le_one, ?_⟩
  intro V _ _ G _ hdeg lam hlam b hb ord hord S θ P P' hθ hP hP' v hv
  rw [one_mul]
  have hl0 : ∀ x, 0 ≤ lam x := fun x => (hlam x).1
  have hroot := rg_root_ang hord hl0 hP hv
  have hroot' := rg_root_ang hord hl0 hP' hv
  simp only [Real.exp_zero, mul_one] at hroot
  set L := SCGen.kids (S.erase v) (ord S v) with hL
  set y : Fin L.length → ℝ := fun i => angY (P L[(i : ℕ)].1 L[(i : ℕ)].2) with hy
  set y' : Fin L.length → ℝ := fun i => angY (P' L[(i : ℕ)].1 L[(i : ℕ)].2) with hy'
  rw [hroot, hroot']
  set f : V → ℝ := extDart G d q c C₄ b v with hf
  -- the child changes, by [EXT-DOM-GEN] at the arrival `v → u_k` with history `[u_k, v]`
  have hchild : ∀ i : Fin L.length, |y' i - y i| ≤ f L[(i : ℕ)].2 := fun i => by
    obtain ⟨h1, hmem, hne, hadj⟩ := rg_child hord (List.getElem_mem (l := L) i.2)
    have hvnot : v ∉ L[(i : ℕ)].1 := fun h => (notMem_erase v S) (h1 h)
    exact h_ext_dom_gen q c C₄ hq1 hq2 hc hC₄ hF4 V G hdeg lam hlam b hb ord hord S θ P P' hθ
      hP hP' L[(i : ℕ)].1 (h1.trans (erase_subset v S)) L[(i : ℕ)].2 v [] hmem hadj
      (by simpa using hvnot) (by simpa using hne)
  have hsum : ∑ i : Fin L.length, f L[(i : ℕ)].2 ≤ ∑ w ∈ G.neighborFinset v, f w := by
    rw [Fin.sum_univ_fun_getElem L (fun p => f p.2)]
    rw [show (fun p : Finset V × V => f p.2) = f ∘ Prod.snd from rfl, ← List.map_map, hL,
      rg_kids_map_snd, ← List.sum_toFinset f (hord S v).1]
    refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
      (fun w _ _ => extDart_nonneg G d q c C₄ b v w)
    rw [List.mem_toFinset] at hw
    exact (SimpleGraph.mem_neighborFinset G v w).2 ((hord S v).2 w |>.1 hw).2.2
  have hθv : |θ S v| ≤ b v := hθ S subset_rfl v hv
  have hb0 : 0 ≤ b v := (hb v).1
  calc |CriticalCounting.angF (lam v * Real.exp (θ S v)) y' - CriticalCounting.angF (lam v) y|
      ≤ |CriticalCounting.angF (lam v * Real.exp (θ S v)) y' - CriticalCounting.angF (lam v) y'| +
        |CriticalCounting.angF (lam v) y' - CriticalCounting.angF (lam v) y| := abs_sub_le _ _ _
    _ ≤ |θ S v| / 2 + ∑ i, |y' i - y i| :=
        add_le_add (rg_angF_act (hl0 v) _ y') (SCAng.root_lip (hl0 v) y' y)
    _ ≤ b v + ∑ w ∈ G.neighborFinset v, f w := by
        have h2 : ∑ i, |y' i - y i| ≤ ∑ i : Fin L.length, f L[(i : ℕ)].2 :=
          sum_le_sum fun i _ => hchild i
        linarith

end CritFPTAS.SCPositive
