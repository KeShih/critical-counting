import CritFPTAS.Vacancy

/-!
# From directed vacancies to the partition function

Source: `proof/algorithm.md` §5 ("Relative error"). Along an elimination order the partition
function factorizes as `Z(S) = ∏_k (1 + λ ∏_i z_{k,i})`, where `z_{k,i}` is the vacancy of the
`i`-th neighbour of the `k`-th eliminated vertex after deleting that vertex and the earlier
neighbours. Each such query is a *directed problem*: the queried vertex has at most `Δ - 1`
neighbours left. Additive errors `τ` in the answers give error `λ Δ n τ` in `log Z`.
-/

namespace CritFPTAS

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Clip a real number to `[0,1]`. -/
noncomputable def clip01 (x : ℝ) : ℝ := max 0 (min 1 x)

variable (G) in
/-- The exact factorization along an elimination list, using fixed neighbour lists `nbl`. -/
noncomputable def zFactors (lam : ℝ) (nbl : V → List V) : Finset V → List V → ℝ
  | _, [] => 1
  | S, v :: l => (if v ∈ S then 1 + lam * seqVac G lam (S.erase v) (nbl v) else 1) *
      zFactors lam nbl (S.erase v) l

/-- The estimated `seqVac`: each vacancy of a vertex still present is replaced by a clipped oracle
answer; absent vertices contribute exactly `1` (the algorithm knows the current set). -/
noncomputable def seqEst (zhat : Finset V → V → ℝ) : Finset V → List V → ℝ
  | _, [] => 1
  | T, u :: l => (if u ∈ T then clip01 (zhat T u) else 1) * seqEst zhat (T.erase u) l

/-- The estimator of `Z(S)` computed from oracle answers. -/
noncomputable def zEst (lam : ℝ) (nbl : V → List V) (zhat : Finset V → V → ℝ) :
    Finset V → List V → ℝ
  | _, [] => 1
  | S, v :: l => (if v ∈ S then 1 + lam * seqEst zhat (S.erase v) (nbl v) else 1) *
      zEst lam nbl zhat (S.erase v) l

theorem clip01_mem (x : ℝ) : clip01 x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Clipping to `[0,1]` does not increase the distance to a point of `[0,1]`. -/
theorem abs_clip01_sub_le {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : |clip01 x - y| ≤ |x - y| := by
  obtain ⟨h0, h1⟩ := hy
  unfold clip01
  rcases le_total x 0 with hx | hx
  · rw [min_eq_right (hx.trans zero_le_one), max_eq_left hx,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right hx1, max_eq_right hx]
    · rw [min_eq_left hx1, max_eq_right zero_le_one,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- `vac = 1` at an absent vertex, for `0 ≤ lam` (local copy; cf. `vac_of_not_mem_of_nonneg`). -/
private theorem counting_vac_of_not_mem {lam : ℝ} (hl : 0 ≤ lam) {S : Finset V} {v : V}
    (hv : v ∉ S) : vac G lam S v = 1 := by
  unfold vac
  rw [Finset.erase_eq_of_notMem hv]
  exact div_self (Z_pos hl S).ne'

/-- Product of two `[0,1]`-valued pairs: errors add. -/
private theorem counting_abs_mul_sub_le {x y X Y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hX : X ∈ Set.Icc (0 : ℝ) 1) (hY : Y ∈ Set.Icc (0 : ℝ) 1) :
    |x * X - y * Y| ≤ |x - y| + |X - Y| := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hX0, hX1⟩ := hX
  obtain ⟨hY0, hY1⟩ := hY
  have hrw : x * X - y * Y = (x - y) * X + y * (X - Y) := by ring
  rw [hrw]
  calc |(x - y) * X + y * (X - Y)| ≤ |(x - y) * X| + |y * (X - Y)| := abs_add_le _ _
    _ = |x - y| * |X| + |y| * |X - Y| := by rw [abs_mul, abs_mul]
    _ ≤ |x - y| * 1 + 1 * |X - Y| := by
        gcongr
        · rw [abs_of_nonneg hX0]; exact hX1
        · rw [abs_of_nonneg hy0]; exact hy1
    _ = |x - y| + |X - Y| := by ring

/-- `log` is `1`-Lipschitz on `[1, ∞)`. -/
private theorem counting_abs_log_sub_le {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    |Real.log X - Real.log Y| ≤ |X - Y| := by
  have key : ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → Real.log A - Real.log B ≤ |A - B| := by
    intro A B hA hB
    have hA0 : 0 < A := by linarith
    have hB0 : 0 < B := by linarith
    rw [← Real.log_div hA0.ne' hB0.ne']
    calc Real.log (A / B) ≤ A / B - 1 := Real.log_le_sub_one_of_pos (div_pos hA0 hB0)
      _ = (A - B) / B := by field_simp
      _ ≤ |A - B| / B := by gcongr; exact le_abs_self _
      _ ≤ |A - B| := div_le_self (abs_nonneg _) hB
  rw [abs_sub_le_iff]
  refine ⟨key X Y hX hY, ?_⟩
  rw [abs_sub_comm]
  exact key Y X hY hX

theorem counting_seqEst_mem (zhat : Finset V → V → ℝ) (T : Finset V) (l : List V) :
    seqEst zhat T l ∈ Set.Icc (0 : ℝ) 1 := by
  induction l generalizing T with
  | nil => simp [seqEst]
  | cons u l ih =>
    simp only [seqEst]
    have hf : (if u ∈ T then clip01 (zhat T u) else 1) ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs
      · exact clip01_mem _
      · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨hf0, hf1⟩ := hf
    obtain ⟨hr0, hr1⟩ := ih (T.erase u)
    exact ⟨mul_nonneg hf0 hr0, mul_le_one₀ hf1 hr0 hr1⟩

/-- Every query `(T, u)` with `u ∈ T` made inside `seqEst` for the neighbour list of `v`, with
`v ∉ T`, is a directed problem: `u` has at most `Δ - 1` neighbours in `T`. -/
private theorem counting_query_ok (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u)
    {Δ : ℕ} (hΔ : ∀ v, (nbl v).length ≤ Δ) {T : Finset V} {u v : V} (hvT : v ∉ T)
    (hvu : G.Adj v u) : (T.filter (G.Adj u)).card + 1 ≤ Δ := by
  have hvmem : v ∈ (nbl u).toFinset := List.mem_toFinset.2 ((hnbl u v).2 hvu.symm)
  have hsub : T.filter (G.Adj u) ⊆ (nbl u).toFinset.erase v := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase, List.mem_toFinset]
    exact ⟨fun h => hvT (h ▸ hx.1), (hnbl u x).2 hx.2⟩
  calc (T.filter (G.Adj u)).card + 1 ≤ ((nbl u).toFinset.erase v).card + 1 := by
        gcongr
    _ = (nbl u).toFinset.card := Finset.card_erase_add_one hvmem
    _ ≤ (nbl u).length := List.toFinset_card_le _
    _ ≤ Δ := hΔ u

/-- Error of the estimated `seqEst` along the neighbour list of `v` (with `v` already deleted). -/
private theorem counting_seqEst_err {lam : ℝ} (hl : 0 ≤ lam) (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) {Δ : ℕ} (hΔ : ∀ v, (nbl v).length ≤ Δ)
    (zhat : Finset V → V → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (horacle : ∀ T u, u ∈ T → (T.filter (G.Adj u)).card + 1 ≤ Δ →
      |zhat T u - vac G lam T u| ≤ τ) (v : V) :
    ∀ (l : List V), (∀ u ∈ l, G.Adj v u) → ∀ T : Finset V, v ∉ T →
      |seqEst zhat T l - seqVac G lam T l| ≤ l.length * τ := by
  intro l
  induction l with
  | nil => intro _ T _; simp [seqEst, seqVac]
  | cons u l ih =>
    intro hadj T hvT
    simp only [seqEst, seqVac]
    have hfac : |(if u ∈ T then clip01 (zhat T u) else 1) - vac G lam T u| ≤ τ := by
      split_ifs with hu
      · calc |clip01 (zhat T u) - vac G lam T u| ≤ |zhat T u - vac G lam T u| :=
              abs_clip01_sub_le ⟨(vac_pos hl T u).le, vac_le_one hl T u⟩
          _ ≤ τ := horacle T u hu
              (counting_query_ok nbl hnbl hΔ hvT (hadj u List.mem_cons_self))
      · rw [counting_vac_of_not_mem hl hu]; simpa using hτ
    have hfm : (if u ∈ T then clip01 (zhat T u) else 1) ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs
      · exact clip01_mem _
      · exact ⟨zero_le_one, le_rfl⟩
    have hrest := ih (fun w hw => hadj w (List.mem_cons_of_mem u hw)) (T.erase u)
      (fun h => hvT (Finset.mem_of_mem_erase h))
    calc _ ≤ |(if u ∈ T then clip01 (zhat T u) else 1) - vac G lam T u|
          + |seqEst zhat (T.erase u) l - seqVac G lam (T.erase u) l| :=
          counting_abs_mul_sub_le hfm ⟨(vac_pos hl T u).le, vac_le_one hl T u⟩
            (counting_seqEst_mem zhat _ _)
            ⟨(seqVac_pos hl _ _).le, seqVac_le_one hl _ _⟩
      _ ≤ τ + l.length * τ := add_le_add hfac hrest
      _ = ((u :: l).length : ℝ) * τ := by simp only [List.length_cons]; push_cast; ring

/-- Exact factorization of the partition function along any list covering `S`. -/
theorem Z_eq_zFactors {lam : ℝ} (hl : 0 ≤ lam) (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (S : Finset V) (l : List V) (hcov : S ⊆ l.toFinset) :
    Z G lam S = zFactors G lam nbl S l := by
  induction l generalizing S with
  | nil =>
    have hS : S = ∅ := Finset.subset_empty.1 (by simpa using hcov)
    subst hS
    simp [zFactors, Z_empty]
  | cons v l ih =>
    have hcov' : S.erase v ⊆ l.toFinset := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have := hcov hx.2
      rw [List.toFinset_cons, Finset.mem_insert] at this
      exact this.resolve_left hx.1
    simp only [zFactors]
    rw [← ih (S.erase v) hcov']
    split_ifs with hv
    · rw [← inv_vac_eq hl hv (nbl v) (fun u _ => hnbl v u), vac, one_div_div]
      have hE := (Z_pos (G := G) hl (S.erase v)).ne'
      field_simp
    · rw [Finset.erase_eq_of_notMem hv, one_mul]

private theorem counting_zEst_pos {lam : ℝ} (hl : 0 ≤ lam) (nbl : V → List V)
    (zhat : Finset V → V → ℝ) (S : Finset V) (l : List V) : 0 < zEst lam nbl zhat S l := by
  induction l generalizing S with
  | nil => simp [zEst]
  | cons v l ih =>
    simp only [zEst]
    refine mul_pos ?_ (ih _)
    split_ifs
    · have := (counting_seqEst_mem zhat (S.erase v) (nbl v)).1
      positivity
    · exact one_pos

/-- Every oracle query made by `zEst` is a directed problem: the queried vertex `u` lies in the
current set `T` and has at most `Δ - 1` neighbours in `T`. Stated as: the error bound only needs
the oracle on such pairs. -/
theorem counting_error {lam : ℝ} (hl : 0 ≤ lam) (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) {Δ : ℕ} (hΔ : ∀ v, (nbl v).length ≤ Δ)
    (zhat : Finset V → V → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (horacle : ∀ T u, u ∈ T → (T.filter (G.Adj u)).card + 1 ≤ Δ →
      |zhat T u - vac G lam T u| ≤ τ)
    (S : Finset V) (l : List V) (hcov : S ⊆ l.toFinset) :
    |Real.log (zEst lam nbl zhat S l) - Real.log (Z G lam S)| ≤ lam * Δ * l.length * τ := by
  induction l generalizing S with
  | nil =>
    have hS : S = ∅ := Finset.subset_empty.1 (by simpa using hcov)
    subst hS
    simp [zEst, Z_empty]
  | cons v l ih =>
    have hcov' : S.erase v ⊆ l.toFinset := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have := hcov hx.2
      rw [List.toFinset_cons, Finset.mem_insert] at this
      exact this.resolve_left hx.1
    have hstep : 0 ≤ lam * Δ * τ := by positivity
    have hlen : ((v :: l).length : ℝ) = l.length + 1 := by simp
    rw [hlen]
    simp only [zEst]
    by_cases hv : v ∈ S
    · rw [if_pos hv]
      set e := seqEst zhat (S.erase v) (nbl v) with he
      set s := seqVac G lam (S.erase v) (nbl v) with hs
      have he0 : 0 ≤ e := (counting_seqEst_mem zhat _ _).1
      have hs0 : 0 < s := seqVac_pos hl _ _
      have hZS : Z G lam S = (1 + lam * s) * Z G lam (S.erase v) := by
        rw [hs, ← inv_vac_eq hl hv (nbl v) (fun u _ => hnbl v u), vac, one_div_div]
        have hE := (Z_pos (G := G) hl (S.erase v)).ne'
        field_simp
      have h1e : 0 < 1 + lam * e := by positivity
      have h1s : 0 < 1 + lam * s := by positivity
      rw [hZS, Real.log_mul h1e.ne' (counting_zEst_pos hl nbl zhat _ _).ne',
        Real.log_mul h1s.ne' (Z_pos hl _).ne']
      have hinner : |e - s| ≤ (nbl v).length * τ :=
        counting_seqEst_err hl nbl hnbl hΔ zhat hτ horacle v (nbl v)
          (fun u hu => (hnbl v u).1 hu) (S.erase v) (Finset.notMem_erase v S)
      have hfirst : |Real.log (1 + lam * e) - Real.log (1 + lam * s)| ≤ lam * Δ * τ := by
        calc _ ≤ |(1 + lam * e) - (1 + lam * s)| :=
              counting_abs_log_sub_le (by nlinarith) (by nlinarith)
          _ = lam * |e - s| := by
              rw [show (1 + lam * e) - (1 + lam * s) = lam * (e - s) by ring, abs_mul,
                abs_of_nonneg hl]
          _ ≤ lam * ((nbl v).length * τ) := by gcongr
          _ ≤ lam * (Δ * τ) := by
              gcongr
              exact_mod_cast hΔ v
          _ = lam * Δ * τ := by ring
      have hsecond := ih (S.erase v) hcov'
      calc _ = |(Real.log (1 + lam * e) - Real.log (1 + lam * s))
              + (Real.log (zEst lam nbl zhat (S.erase v) l) - Real.log (Z G lam (S.erase v)))| := by
            ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ lam * Δ * τ + lam * Δ * l.length * τ := add_le_add hfirst hsecond
        _ = lam * Δ * (l.length + 1) * τ := by ring
    · rw [if_neg hv, one_mul, Finset.erase_eq_of_notMem hv]
      have hcov'' : S ⊆ l.toFinset := by
        rwa [Finset.erase_eq_of_notMem hv] at hcov'
      calc _ ≤ lam * Δ * l.length * τ := ih S hcov''
        _ ≤ lam * Δ * (l.length + 1) * τ := by nlinarith

theorem zEst_pos {lam : ℝ} (hl : 0 ≤ lam) (nbl : V → List V) (zhat : Finset V → V → ℝ)
    (S : Finset V) (l : List V) : 0 < zEst lam nbl zhat S l :=
  counting_zEst_pos hl nbl zhat S l

/-- Converting a logarithmic error `ε/2` into relative error `ε`, for `0 < ε ≤ 1`. -/
theorem abs_div_sub_one_le_of_log {ε x y : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (h : |Real.log x - Real.log y| ≤ ε / 2) : |x / y - 1| ≤ ε := by
  set t := Real.log x - Real.log y with ht
  have hxy : x / y = Real.exp t := by
    rw [ht, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
  rw [hxy]
  obtain ⟨hlo, hhi⟩ := abs_le.1 h
  rw [abs_le]
  constructor
  · have := Real.add_one_le_exp t
    linarith
  · have h1 : Real.exp t ≤ Real.exp (ε / 2) := Real.exp_le_exp.2 hhi
    have h2 : Real.exp (ε / 2) ≤ 1 / (1 - ε / 2) :=
      Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
    have h3 : 1 / (1 - ε / 2) ≤ 1 + ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- **Counting from a directed-vacancy oracle** (`proof/algorithm.md` §5). With accuracy
`τ ≤ ε / (2 λ Δ n)` on directed problems the estimator has relative error at most `ε`. -/
theorem relative_error_of_oracle {lam : ℝ} (hl : 0 ≤ lam) (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) {Δ : ℕ} (hΔ : ∀ v, (nbl v).length ≤ Δ)
    (zhat : Finset V → V → ℝ) {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (horacle : ∀ T u, u ∈ T → (T.filter (G.Adj u)).card + 1 ≤ Δ →
      |zhat T u - vac G lam T u| ≤ τ)
    (S : Finset V) (l : List V) (hcov : S ⊆ l.toFinset)
    (hτε : lam * Δ * l.length * τ ≤ ε / 2) :
    |zEst lam nbl zhat S l / Z G lam S - 1| ≤ ε :=
  abs_div_sub_one_le_of_log hε hε1 (zEst_pos hl nbl zhat S l) (Z_pos hl S)
    ((counting_error hl nbl hnbl hΔ zhat hτ horacle S l hcov).trans hτε)

end CritFPTAS
