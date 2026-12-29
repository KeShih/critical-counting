import CritFPTAS.SCForestDefs

/-!
# SC-FOREST (obligation `scforest`): proved generic lemmas (sorry-free)

Design report: `formalization/reports/SCFOREST-design.md` §§3–4. Everything here is proved.

* **Non-vacuity of the data predicates** (LOCAL_WORKFLOW §2 rule 5): `exists_bfsForest` (every graph
  and root set has a breadth-first forest), `exists_assignment` (every root of `N(P_t) ∖ P_t` has an
  incident pivot).
* **Charge algebra** (forest.md line 3: "We may maximize over polynomially many such charges by
  summing their exponential moments"): `isCharge_add`, `charged_add`, `charged_mono`,
  `charged_wt`, and `isCharge_of_unifRem` (a bounded cost norm gives a charge, through the formal
  Khas'minskii lemma `ordered_moments`: forest.md §2.1 "Restart gives a uniform exponential
  moment").
* **The absorption of forest.md §2.3** ("take the supremum of `W_h/h` … This finite supremum can be
  absorbed"): `absorb`, `tail_small`, `charged_absorb`.
* **Deterministic bookkeeping**: `crowdW_le_split` (every crowded chord is same-owner, short,
  middle-pivot or a remaining forecast) and `signedEL_le` (the `L`-exclusion of (F11) costs `W_L`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest

open Finset Walks SimpleGraph SCGreen

/-! ## Non-vacuity: forests and assignments exist -/

section exist

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- A rooted vertex outside `X` has a neighbour one level closer to `X`. -/
theorem exists_parent {x : V} (hx : Rooted H X x) (hxX : x ∉ X) :
    ∃ y, H.Adj x y ∧ depth H X y + 1 = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  obtain ⟨i, hi, p, hp⟩ := Nat.sInf_mem hne
  cases p with
  | nil => exact absurd hi hxX
  | @cons _ y _ hxy q =>
    refine ⟨y, hxy, ?_⟩
    have hp' : q.length + 1 = depth H X x := by
      simp only [Walk.length_cons] at hp; exact hp
    have h1 : depth H X y ≤ q.length := Nat.sInf_le ⟨i, hi, q, rfl⟩
    have hne' : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk y i, p.length = r}.Nonempty := ⟨_, i, hi, q, rfl⟩
    obtain ⟨i', hi', q', hq'⟩ := Nat.sInf_mem hne'
    have h2 : depth H X x ≤ depth H X y + 1 := by
      have : (Walk.cons hxy q').length = depth H X y + 1 := by
        simp only [Walk.length_cons]; rw [hq']; rfl
      exact Nat.sInf_le ⟨i', hi', _, this⟩
    omega

/-- **Every graph and root set has a breadth-first forest** (non-vacuity of `IsBFSForest`). -/
theorem exists_bfsForest : ∃ par : V → Option V, IsBFSForest H X par := by
  classical
  refine ⟨fun x => if h : Rooted H X x ∧ x ∉ X then some (exists_parent H X h.1 h.2).choose
    else none, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine ⟨_, dif_pos h, (exists_parent H X h.1 h.2).choose_spec⟩
  · refine dif_neg ?_
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h2 h
    · exact h h1

/-- **Every root has an incident pivot** (non-vacuity of `IsAssignment` at `X = N(P_t) ∖ P_t`). -/
theorem exists_assignment {d : ℕ} (P : DirectedProblem V d) (vs : Finset V) :
    ∃ asg : V → V, IsAssignment P.GS vs (extRoots P vs) asg := by
  classical
  refine ⟨fun i => if h : ∃ v ∈ vs, P.GS.Adj v i then h.choose else i, fun i hi => ?_⟩
  have h : ∃ v ∈ vs, P.GS.Adj v i := (Finset.mem_filter.1 hi).2.2
  simp only [dif_pos h]
  exact h.choose_spec

end exist

/-! ## Charge algebra -/

section charge

variable {d : ℕ}

/-- **Sum of two charges** (forest.md line 3): `E e^{(c/2)(Z₁+Z₂)} ≤ (E e^{cZ₁} + E e^{cZ₂})/2`. -/
theorem isCharge_add {N n : ℕ} {c₁ c₂ C₁ C₂ : ℝ} {Z₁ Z₂ : Word d N → ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (h₁ : IsCharge d N n c₁ C₁ Z₁) (h₂ : IsCharge d N n c₂ C₂ Z₂) :
    IsCharge d N n (min c₁ c₂ / 2) (max C₁ C₂) (fun w => Z₁ w + Z₂ w) := by
  obtain ⟨hZ₁, hE₁⟩ := h₁
  obtain ⟨hZ₂, hE₂⟩ := h₂
  refine ⟨fun w => by linarith [hZ₁ w, hZ₂ w], ?_⟩
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hn : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hm : ∀ w : Word d N, 0 ≤ mass d N := fun _ => by unfold mass; positivity
  have key : ∀ w, Real.exp (c / 2 * (Z₁ w + Z₂ w)) ≤
      (Real.exp (c₁ * Z₁ w) + Real.exp (c₂ * Z₂ w)) / 2 := by
    intro w
    have e : Real.exp (c / 2 * (Z₁ w + Z₂ w)) =
        Real.exp (c / 2 * Z₁ w) * Real.exp (c / 2 * Z₂ w) := by
      rw [← Real.exp_add]; ring_nf
    have a1 : Real.exp (c / 2 * Z₁ w) ^ 2 ≤ Real.exp (c₁ * Z₁ w) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have : c ≤ c₁ := min_le_left _ _
      have := hZ₁ w; push_cast; nlinarith
    have a2 : Real.exp (c / 2 * Z₂ w) ^ 2 ≤ Real.exp (c₂ * Z₂ w) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have : c ≤ c₂ := min_le_right _ _
      have := hZ₂ w; push_cast; nlinarith
    rw [e]
    nlinarith [sq_nonneg (Real.exp (c / 2 * Z₁ w) - Real.exp (c / 2 * Z₂ w))]
  calc ∑ w : Word d N, mass d N * Real.exp (c / 2 * (Z₁ w + Z₂ w))
      ≤ ∑ w : Word d N, mass d N * ((Real.exp (c₁ * Z₁ w) + Real.exp (c₂ * Z₂ w)) / 2) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (key w) (hm w)
    _ = ((∑ w : Word d N, mass d N * Real.exp (c₁ * Z₁ w)) +
          ∑ w : Word d N, mass d N * Real.exp (c₂ * Z₂ w)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ ≤ ((2 * (n : ℝ) + 2) ^ C₁ + (2 * (n : ℝ) + 2) ^ C₂) / 2 := by linarith
    _ ≤ (2 * (n : ℝ) + 2) ^ max C₁ C₂ := by
        have a1 := Real.rpow_le_rpow_of_exponent_le hn (le_max_left C₁ C₂)
        have a2 := Real.rpow_le_rpow_of_exponent_le hn (le_max_right C₁ C₂)
        linarith

/-- A charge stays a charge when it is enlarged pointwise by a factor `K ≥ 1` (rate `c/K`). -/
theorem isCharge_smul {N n : ℕ} {c C K : ℝ} {Z : Word d N → ℝ} (hK : 1 ≤ K)
    (h : IsCharge d N n c C Z) : IsCharge d N n (c / K) C (fun w => K * Z w) := by
  obtain ⟨hZ, hE⟩ := h
  refine ⟨fun w => by nlinarith [hZ w], le_trans (le_of_eq ?_) hE⟩
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 2
  field_simp

variable {α : Type → Type} {adm : Adm d α}

/-- **Sum of two charged quantities** (same weight). -/
theorem charged_add {wt : ℕ → ℝ} {Q₁ Q₂ : PQ d α} (hwt : ∀ h, 1 ≤ h → 0 ≤ wt h)
    (h₁ : Charged d adm wt Q₁) (h₂ : Charged d adm wt Q₂) :
    Charged d adm wt (fun V _ _ P l a h => Q₁ V P l a h + Q₂ V P l a h) := by
  obtain ⟨c₁, C₁, K₁, hc₁, hK₁, H₁⟩ := h₁
  obtain ⟨c₂, C₂, K₂, hc₂, hK₂, H₂⟩ := h₂
  refine ⟨min c₁ c₂ / 2, max C₁ C₂, max K₁ K₂, by positivity, le_trans hK₁ (le_max_left _ _), ?_⟩
  intro V _ _ P n hn N
  obtain ⟨Z₁, hZ₁, B₁⟩ := H₁ V P n hn N
  obtain ⟨Z₂, hZ₂, B₂⟩ := H₂ V P n hn N
  refine ⟨_, isCharge_add hc₁ hc₂ hZ₁ hZ₂, fun w t ht hl a ha h hh => ?_⟩
  have b₁ := B₁ w t ht hl a ha h hh
  have b₂ := B₂ w t ht hl a ha h hh
  have z₁ := hZ₁.1 w
  have z₂ := hZ₂.1 w
  have hw := hwt h hh
  have e₁ : K₁ * wt h * Z₁ w ≤ max K₁ K₂ * wt h * Z₁ w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hw) (by linarith)
  have e₂ : K₂ * wt h * Z₂ w ≤ max K₁ K₂ * wt h * Z₂ w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hw) (by linarith)
  have : max K₁ K₂ * wt h * (Z₁ w + Z₂ w) = max K₁ K₂ * wt h * Z₁ w + max K₁ K₂ * wt h * Z₂ w := by
    ring
  rw [this]
  linarith

/-- **Monotonicity**: a quantity dominated by a charged one is charged. -/
theorem charged_mono {wt : ℕ → ℝ} {Q₁ Q₂ : PQ d α}
    (hle : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (a : α V),
      adm V P l a → ∀ h, 1 ≤ h → Q₁ V P l a h ≤ Q₂ V P l a h)
    (h₂ : Charged d adm wt Q₂) : Charged d adm wt Q₁ := by
  obtain ⟨c, C₁, C₂, hc, hC₂, H⟩ := h₂
  refine ⟨c, C₁, C₂, hc, hC₂, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := H V P n hn N
  exact ⟨Z, hZ, fun w t ht hl a ha h hh => (hle V P _ a ha h hh).trans (B w t ht hl a ha h hh)⟩

/-- **Change of weight**: `wt₁ ≤ K wt₂` with `K ≥ 0`. -/
theorem charged_wt {wt₁ wt₂ : ℕ → ℝ} {Q : PQ d α} {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ h, 1 ≤ h → wt₁ h ≤ K * wt₂ h)
    (h₁ : Charged d adm wt₁ Q) : Charged d adm wt₂ Q := by
  obtain ⟨c, C₁, C₂, hc, hC₂, H⟩ := h₁
  refine ⟨c, C₁, C₂ * K, hc, mul_nonneg hC₂ hK, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := H V P n hn N
  refine ⟨Z, hZ, fun w t ht hl a ha h hh => (B w t ht hl a ha h hh).trans ?_⟩
  have z := hZ.1 w
  have := mul_le_mul_of_nonneg_left (hle h hh) hC₂
  have : C₂ * wt₁ h * Z w ≤ C₂ * (K * wt₂ h) * Z w :=
    mul_le_mul_of_nonneg_right this (by linarith)
  linarith

/-- **A bounded cost norm gives a charge** (forest.md §1 "both norms are at most one", §2.1
"Restart gives a uniform exponential moment"; the formal Khas'minskii lemma `ordered_moments`).
If the nonnegative per-departure charge `a` has expected remaining sum at most `M` from every
prefix of the bare walk, then `Z = 1 + Σ_{s < N, bare-live} a` is a charge at rate `1/(2M)`. -/
theorem isCharge_of_unifRem {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    (a : Fn d) (ha : ∀ t w, 0 ≤ a t w) {M : ℝ} (hM0 : 0 < M) (hM : UnifRem P.bareLiveP a M)
    (N n : ℕ) :
    IsCharge d N n (1 / (2 * M)) (1 + 1 / (2 * M * Real.log 2))
      (fun w => 1 + cumSum P.bareLiveP a N w) := by
  have hcs : ∀ t (w : Word d t), 0 ≤ cumSum P.bareLiveP a t w := by
    intro t
    induction t with
    | zero => intro w; simp [cumSum]
    | succ t ih =>
      intro w
      simp only [cumSum]
      refine add_nonneg (ih _) ?_
      split_ifs
      · exact ha _ _
      · exact le_rfl
  refine ⟨fun w => by linarith [hcs N w], ?_⟩
  have hθ : (0 : ℝ) ≤ 1 / (2 * M) := by positivity
  have hθM : 1 / (2 * M) * M < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  have hom := ordered_moments P.bareLiveP P.bareLive_closed a ha hM hθ hθM N
  have h2 : 1 / (1 - 1 / (2 * M) * M) = 2 := by field_simp; ring
  rw [h2] at hom
  unfold nomE at hom
  have hn : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : (0 : ℝ) ≤ 1 + 1 / (2 * M * Real.log 2) := by positivity
  calc ∑ w : Word d N, mass d N * Real.exp (1 / (2 * M) * (1 + cumSum P.bareLiveP a N w))
      = Real.exp (1 / (2 * M)) *
          ∑ w : Word d N, mass d N * Real.exp (1 / (2 * M) * cumSum P.bareLiveP a N w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_add, mul_one, Real.exp_add]; ring
    _ ≤ Real.exp (1 / (2 * M)) * 2 := mul_le_mul_of_nonneg_left hom (Real.exp_pos _).le
    _ = (2 : ℝ) ^ (1 + 1 / (2 * M * Real.log 2)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num)]
        have : Real.log 2 * (1 / (2 * M * Real.log 2)) = 1 / (2 * M) := by
          field_simp
        rw [this]; ring
    _ ≤ (2 * (n : ℝ) + 2) ^ (1 + 1 / (2 * M * Real.log 2)) :=
        Real.rpow_le_rpow (by norm_num) hn hc0

end charge

/-! ## The absorption of forest.md §2.3 -/

/-- **Absorption** (forest.md §2.3, last paragraph: "take the supremum of `W_h/h` on the same prefix
and forest. Its coefficient on the right is at most `Σ_{D>A} C d^{-εD}(3D+1)`, less than `1/2` …
This finite supremum can be absorbed"). Pure real analysis on a bounded nonnegative sequence. -/
theorem absorb {W : ℕ → ℝ} {a C' x ε : ℝ} {R A : ℕ} (hW0 : ∀ k, 0 ≤ W k) (hWB : ∃ B, ∀ k, W k ≤ B)
    (ha : 0 ≤ a) (hC' : 0 ≤ C') (hx : 0 ≤ x)
    (htail : C' * ∑ m ∈ (range R).filter (fun m => 2 * A < m),
      x ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hmain : ∀ h, 1 ≤ h → W h ≤ a * ((h : ℝ) + 1) +
      C' * ∑ m ∈ (range R).filter (fun m => 2 * A * h < m),
        x ^ (ε * (m : ℝ) / 2) * W ((3 * m + 1) / 2)) :
    ∀ h, 1 ≤ h → W h ≤ 4 * a * h := by
  obtain ⟨B, hB⟩ := hWB
  have hB0 : 0 ≤ B := (hW0 0).trans (hB 0)
  -- `M = sup_{k ≥ 1} W_k / k`
  set f : ℕ → ℝ := fun k => W (k + 1) / ((k : ℝ) + 1) with hf
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only [hf]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hB (k + 1), hW0 (k + 1), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set M := ⨆ k, f k with hM
  have hWM : ∀ k, 1 ≤ k → W k ≤ M * k := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : f j ≤ M := le_ciSup hbdd j
    simp only [hf] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    push_cast
    linarith
  have hM0 : 0 ≤ M := le_trans (by simp only [hf]; exact div_nonneg (hW0 1) (by positivity))
    (le_ciSup hbdd 0)
  -- each `W_h / h ≤ 2a + M/2`
  have hstep : ∀ h, 1 ≤ h → W h ≤ (2 * a + M / 2) * h := by
    intro h hh
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hsub : (range R).filter (fun m => 2 * A * h < m) ⊆ (range R).filter (fun m => 2 * A < m) :=
      Finset.monotone_filter_right _ fun m _ hm => lt_of_le_of_lt (by nlinarith) hm
    have hsum : ∑ m ∈ (range R).filter (fun m => 2 * A * h < m),
        x ^ (ε * (m : ℝ) / 2) * W ((3 * m + 1) / 2) ≤
        M * ∑ m ∈ (range R).filter (fun m => 2 * A < m),
          x ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun m hm => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun m _ _ => mul_nonneg hM0 (mul_nonneg (Real.rpow_nonneg hx _) (Nat.cast_nonneg _)))
      have hm1 : 1 ≤ (3 * m + 1) / 2 := by
        have := (Finset.mem_filter.1 hm).2; omega
      have := hWM _ hm1
      have hx' := Real.rpow_nonneg hx (ε * (m : ℝ) / 2)
      calc x ^ (ε * (m : ℝ) / 2) * W ((3 * m + 1) / 2)
          ≤ x ^ (ε * (m : ℝ) / 2) * (M * (((3 * m + 1) / 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left this hx'
        _ = M * (x ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ)) := by ring
    have h1 := hmain h hh
    have h2 : C' * ∑ m ∈ (range R).filter (fun m => 2 * A * h < m),
        x ^ (ε * (m : ℝ) / 2) * W ((3 * m + 1) / 2) ≤ M / 2 := by
      calc _ ≤ C' * (M * ∑ m ∈ (range R).filter (fun m => 2 * A < m),
            x ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum hC'
        _ = M * (C' * ∑ m ∈ (range R).filter (fun m => 2 * A < m),
            x ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ)) := by ring
        _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left htail hM0
        _ = M / 2 := by ring
    nlinarith
  -- hence `M ≤ 2a + M/2`, i.e. `M ≤ 4a`
  have hMle : M ≤ 2 * a + M / 2 := by
    refine ciSup_le fun k => ?_
    simp only [hf]
    rw [div_le_iff₀ (by positivity)]
    have := hstep (k + 1) (by omega)
    push_cast at this
    linarith
  intro h hh
  have hh' : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have := hWM h hh
  nlinarith

/-- **The tail of the absorption series is small** (forest.md §2.3: "less than `1/2` for large fixed
`A`"). For `d ≥ 2`, `ε > 0` and `C' ≥ 0` there is `A₀` such that for all `A ≥ A₀` and every cutoff
`R`, `C' Σ_{2A < m < R} d^{-εm/2} ⌈3m/2⌉ ≤ 1/2`. -/
theorem tail_small {d : ℕ} (hd : 2 ≤ d) {ε C' : ℝ} (hε : 0 < ε) (hC' : 0 ≤ C') :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∀ R : ℕ,
      C' * ∑ m ∈ (range R).filter (fun m => 2 * A < m),
        ((d : ℝ)⁻¹) ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ) ≤ 1 / 2 := by
  set x : ℝ := (d : ℝ)⁻¹ with hxdef
  have hx0 : 0 ≤ x := inv_nonneg.2 (Nat.cast_nonneg _)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d))
  set q : ℝ := x ^ (ε / 2) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hx0 _
  have hq1 : q < 1 := Real.rpow_lt_one hx0 hx1 (by positivity)
  have hpow : ∀ m : ℕ, x ^ (ε * (m : ℝ) / 2) = q ^ m := by
    intro m
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; congr 1; ring
  set f : ℕ → ℝ := fun m => q ^ m * (2 * (m : ℝ) + 2) with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => mul_nonneg (pow_nonneg hq0 m) (by positivity)
  have hsum : Summable f := by
    have h1 : Summable (fun m : ℕ => (m : ℝ) ^ 1 * q ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
    have h2 : Summable (fun m : ℕ => q ^ m) := summable_geometric_of_lt_one hq0 hq1
    have := (h1.mul_left 2).add (h2.mul_left 2)
    refine this.congr fun m => ?_
    simp only [hf, pow_one]; ring
  have htend := tendsto_sum_nat_add f
  have hev : ∀ᶠ i in Filter.atTop, ∑' k, f (k + i) < 1 / (2 * (C' + 1)) :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N₀, fun A hA R => ?_⟩
  have hterm : ∀ m ∈ (range R).filter (fun m => 2 * A < m),
      x ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ) ≤ f m := by
    intro m _
    rw [hpow m]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 m)
    have : (3 * m + 1) / 2 ≤ 2 * m + 2 := by omega
    exact_mod_cast this
  set i := 2 * A + 1
  have hshift : ∑ m ∈ (range R).filter (fun m => 2 * A < m), f m ≤ ∑' k, f (k + i) := by
    have hinj : ∀ m ∈ (range R).filter (fun m => 2 * A < m), m - i + i = m := by
      intro m hm; have := (Finset.mem_filter.1 hm).2; omega
    calc ∑ m ∈ (range R).filter (fun m => 2 * A < m), f m
        = ∑ k ∈ ((range R).filter (fun m => 2 * A < m)).image (fun m => m - i), f (k + i) := by
          rw [Finset.sum_image]
          · exact Finset.sum_congr rfl fun m hm => by rw [hinj m hm]
          · intro m₁ h₁ m₂ h₂ he
            have := hinj m₁ h₁; have := hinj m₂ h₂
            simp only at he; omega
      _ ≤ ∑' k, f (k + i) :=
          (hsum.comp_injective (add_left_injective i)).sum_le_tsum _ (fun k _ => hf0 _)
  have hi : N₀ ≤ i := by omega
  have hlt := hN₀ i hi
  have hS0 : 0 ≤ ∑ m ∈ (range R).filter (fun m => 2 * A < m),
      x ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (Real.rpow_nonneg hx0 _) (Nat.cast_nonneg _)
  have hS : ∑ m ∈ (range R).filter (fun m => 2 * A < m),
      x ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ) ≤ 1 / (2 * (C' + 1)) :=
    ((Finset.sum_le_sum hterm).trans hshift).trans hlt.le
  calc C' * _ ≤ (C' + 1) * (1 / (2 * (C' + 1))) := by
        refine mul_le_mul (by linarith) hS hS0 (by linarith)
    _ = 1 / 2 := by field_simp

/-! ## Deterministic bookkeeping -/

section book

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

lemma crowdW_nonneg (d : ℕ) (par : V → Option V) (h : ℕ) : 0 ≤ crowdW H X d par h :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- `W_h` is at most the number of chords (for `d ≥ 1`). -/
lemma crowdW_le_card {d : ℕ} (hd : 1 ≤ d) (par : V → Option V) (h : ℕ) :
    crowdW H X d par h ≤ (chords H X par).card := by
  have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  unfold crowdW
  calc _ ≤ ∑ _e ∈ chords H X par, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
        split_ifs
        · exact pow_le_one₀ (inv_nonneg.2 (Nat.cast_nonneg _)) hdi
        · norm_num
    _ = _ := by simp

open Classical in
/-- **The split of `W_h`** (forest.md §2.1–§2.3): every crowded chord is same-owner, short
(`r_e ≤ K h`), a middle-pivot ear, or one of the remaining forecasts. -/
theorem crowdW_le_split (G : SimpleGraph V) (d : ℕ) (l : List V) (par : V → Option V)
    (asg : V → V) (C₂ : ℝ) (K h : ℕ) :
    crowdW H X d par h ≤ sameW H X d par asg + shortW H X d par asg K h +
      midW H X G d l par asg C₂ h + foreW H X G d l par asg C₂ K h := by
  unfold crowdW sameW shortW midW foreW
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hw : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) := by positivity
  by_cases hc : Crowded H X par h e
  · rw [if_pos hc]
    by_cases hs : SameOwner H X par asg e
    · rw [if_pos hs]
      have h1 : 0 ≤ (if ¬ SameOwner H X par asg e ∧ edgeDepth H X e ≤ K * h then
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if ¬ SameOwner H X par asg e ∧ MidTest H X G l par asg C₂ h e then
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if Crowded H X par h e ∧ ¬ SameOwner H X par asg e ∧
          K * h < edgeDepth H X e ∧ ¬ MidTest H X G l par asg C₂ h e then
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
      linarith
    · rw [if_neg hs]
      by_cases hk : edgeDepth H X e ≤ K * h
      · rw [if_pos ⟨hs, hk⟩]
        have h2 : 0 ≤ (if ¬ SameOwner H X par asg e ∧ MidTest H X G l par asg C₂ h e then
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
        have h3 : 0 ≤ (if Crowded H X par h e ∧ ¬ SameOwner H X par asg e ∧
            K * h < edgeDepth H X e ∧ ¬ MidTest H X G l par asg C₂ h e then
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
        linarith
      · rw [if_neg (fun h' => hk h'.2)]
        by_cases hm : MidTest H X G l par asg C₂ h e
        · rw [if_pos ⟨hs, hm⟩]
          have h3 : 0 ≤ (if Crowded H X par h e ∧ ¬ SameOwner H X par asg e ∧
              K * h < edgeDepth H X e ∧ ¬ MidTest H X G l par asg C₂ h e then
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
          linarith
        · rw [if_neg (fun h' => hm h'.2), if_pos ⟨hc, hs, by omega, hm⟩]
          linarith
  · rw [if_neg hc]
    have h0 : 0 ≤ (if SameOwner H X par asg e then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by
      split_ifs <;> linarith
    have h1 : 0 ≤ (if ¬ SameOwner H X par asg e ∧ edgeDepth H X e ≤ K * h then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if ¬ SameOwner H X par asg e ∧ MidTest H X G l par asg C₂ h e then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if Crowded H X par h e ∧ ¬ SameOwner H X par asg e ∧
        K * h < edgeDepth H X e ∧ ¬ MidTest H X G l par asg C₂ h e then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by split_ifs <;> linarith
    linarith

/-- `|a^{r(x)+r(y)+1}| ≤ d^{-2 r_e}` (`d ≥ 1`). -/
lemma abs_edgeSign_le {d : ℕ} (hd : 1 ≤ d) (e : Sym2 V) :
    |edgeSign H X d e| ≤ ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) := by
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeSign, edgeDepth, Sym2.lift_mk, abs_pow, abs_neg, abs_inv, Nat.abs_cast]
    refine pow_le_pow_of_le_one hdi0 hdi ?_
    have := min_le_left (depth H X x) (depth H X y)
    have := min_le_right (depth H X x) (depth H X y)
    omega

open Classical in
/-- **The `L`-exclusion of (F11) costs `W_L`** (forest.md §4 last line: "The further exclusions at
fixed distance cost at most `C_L Z` by (F8)"; with exterior depths this is (F1) at scale `L`). -/
theorem signedEL_le {d : ℕ} (hd : 1 ≤ d) (par : V → Option V) (L : ℕ) :
    |signedEL H X d par L| ≤ |signedE H X d par| + crowdW H X d par L := by
  have hsplit : signedE H X d par = signedEL H X d par L +
      ∑ e ∈ (chords H X par).filter (fun e => DiffTree H X par e ∧ Crowded H X par L e),
        edgeSign H X d e := by
    unfold signedE signedEL
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : DiffTree H X par e <;> by_cases h2 : Crowded H X par L e <;> simp [h1, h2]
  have hb : |∑ e ∈ (chords H X par).filter (fun e => DiffTree H X par e ∧ Crowded H X par L e),
      edgeSign H X d e| ≤ crowdW H X d par L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold crowdW
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h1 : DiffTree H X par e ∧ Crowded H X par L e
    · rw [if_pos h1, if_pos h1.2]; exact abs_edgeSign_le H X hd e
    · rw [if_neg h1]; split_ifs <;> positivity
  have := abs_sub_abs_le_abs_sub (signedEL H X d par L) (signedE H X d par)
  rw [hsplit] at this ⊢
  have e2 : signedEL H X d par L - (signedEL H X d par L +
      ∑ e ∈ (chords H X par).filter (fun e => DiffTree H X par e ∧ Crowded H X par L e),
        edgeSign H X d e) = -∑ e ∈ (chords H X par).filter
          (fun e => DiffTree H X par e ∧ Crowded H X par L e), edgeSign H X d e := by ring
  rw [e2, abs_neg] at this
  linarith

end book

end SCForest
end CritFPTAS
