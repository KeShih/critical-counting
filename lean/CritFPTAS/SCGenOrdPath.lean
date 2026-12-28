import CritFPTAS.Process
import CritFPTAS.SCAngSSM

/-!
# SCGEN: ORDERED-PATH (ordered-deletion representation of exterior occupancies and covariances)

Obligation `sngen`, generic shared node **ORDERED-PATH** (`reports/simplify/SPINCORE-SIMPLIFIED.md`
§3.3 row ORDERED-PATH [SKETCH]; `phase0/CORRECTED-DAG.md` §2.5, consumers SPARSE-CORE, SC-ARMS
((A5)/(A6)), SC-OBS ((O4)), CLOCKS-ROWS (clocks §2), SC-LEVELS ((N10)); via SPARSE-CORE also
SC-CHAIN (R1)). Design log: `reports/SCGEN-design.md`.

## Sources (quoted)

* `proof/sparse.md` §4: "Fix orders at each subproblem of a descent from i, the same for all
  targets. A contribution of an ordered simple path Γ=(v_0=i,…,v_m=j) to the spin covariance is
  (−1)^m V(p_i)∏_{h=1}^m p_h^ord. Here p_h^ord is the occupation at v_h with its predecessor removed
  and additional deletions D_h of preceding vertices and earlier siblings."
* `proof/sparse.md` §2: "We prove the required uniform complex neighborhood directly in the ordered
  recursion. … the partition function is nonzero by deletion, starting from the empty graph."
  (complex labels: activities in a field, `Zf ≠ 0` on every induced subproblem).
* `proof/clocks.md` §2 (`:68`): "The ordered path formula gives each contribution at length l>0 as
  the parent variance times the signed product of the successive child occupancies, by
  differentiating the log odds in the target log activity."
* `proof/levels.md:133` (N10): "Sum over levels of the ordered deletion tree for the absolute row
  sums"; `proof/observations.md:76` (O4): "Use the ordered recursion from (C5)";
  `proof/arms.md:42` (A5): "the directed cavity expansion agrees with the regular recursion".
* `G4-sparse-arms-forest-obs-chain.md` GR-1: "Exterior occupancies via the ordered-deletion
  recursion, and the covariance path formula Cov = Σ_Γ(−1)^m V(p_i)∏p^ord_h, with complex activities
  for sparse §2. … Needs the bridge to `DeletionTree` so that `crit_ssm` and `near_fixed_point`
  apply."

## Generic form

Any finite simple graph, vertex activities `b : V → K` in any field `K` (`ℝ` or `ℂ`), induced
subgraphs `G[T]`.  `Zf`, `occf`, `occ2f`, `covf`, `vacf` are the algebraic partition function,
occupancy, joint occupancy, covariance and vacancy (no derivatives, valid at complex labels).
The ordered-deletion children of `(T, v)` along a slot list `l` are `kids (T − v) l`: the `k`-th
child is `(T − v − l₀ − … − l_{k−1}, l_k)`.  A slot order `ord` (`IsSlotOrder`) fixes the list at
every subproblem.  Targets:
* `op_rec` (exterior occupancy recursion): `1/vac_T(v) = 1 + b_v ∏_k vac_{T_k}(u_k)`;
* `op_cov` (covariance path formula): `Cov_T(σ_i,σ_j) = V(p_i) Σ_Γ (−1)^{|Γ|} ∏_h p^{T_h}(v_h)`;
* `op_isVacTree` (bridge to CRIT-SSM-GEN's `SCAng.IsVacTree`, in the root): at real activities in
  `[0, λ_c]` the ordered-deletion tree is a vacancy tree of every depth;
* `op_toTree_z` (bridge to the main-line `DeletionTree`): the vacancies of
  `DirectedProblem.toTree` are `vacf` at constant activity `λ_c`.
The only hypotheses are the source's: `Zf ≠ 0` on induced subproblems (automatic at real
`b ≥ 0`, `Zf_pos`), a valid slot order, and for the bridge the degree/activity bounds.

Reused: `CritFPTAS.indepSets`, `IsIndep`, `delN`, `Z`, `Z_delete` (pattern for `Zf_delete`), `vac`,
`DirectedProblem.toTree`, `zw`, `run` (main line); `CritFPTAS.SCAng.IsVacTree` (snang, root);
pattern of `CriticalCounting.slotAngles`/`hcZ_sdiff_eq` (previous project) for `kids`/`vacf_kids_prod`;
`CritFPTAS.SCClock.Zw` (snclock, root) is `Zf` at `K = ℝ` (bridges `Zf_eq_Zw`, `occf_eq_hcOcc`,
`covf_eq_hcCov` in `SCGenAPI.lean`, v1).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen

open Finset

section Defs

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {K : Type*} [Field K]

/-- Vertex-weighted hard-core partition function of `G[T]`, weights in a field `K`. -/
def Zf (b : V → K) (T : Finset V) : K := ∑ J ∈ indepSets G T, ∏ v ∈ J, b v

/-- Occupancy `P_T(σ_j = 1)` (zero if `j ∉ T`). -/
def occf (b : V → K) (T : Finset V) (j : V) : K :=
  (∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v) / Zf G b T

/-- Joint occupancy `P_T(σ_i = σ_j = 1)`. -/
def occ2f (b : V → K) (T : Finset V) (i j : V) : K :=
  (∑ J ∈ (indepSets G T).filter (fun J => i ∈ J ∧ j ∈ J), ∏ v ∈ J, b v) / Zf G b T

/-- Spin covariance `Cov_T(σ_i, σ_j) = P(σ_i=σ_j=1) − P(σ_i=1) P(σ_j=1)`. -/
def covf (b : V → K) (T : Finset V) (i j : V) : K :=
  occ2f G b T i j - occf G b T i * occf G b T j

/-- Spin variance `V(p_i) = p_i (1 − p_i)`. -/
def varf (b : V → K) (T : Finset V) (i : V) : K := occf G b T i * (1 - occf G b T i)

/-- Vacancy `Z(T − v)/Z(T)` (equal to `1` if `v ∉ T`). -/
def vacf (b : V → K) (T : Finset V) (v : V) : K := Zf G b (T.erase v) / Zf G b T

/-- Ordered-deletion children along a slot list: `kids R [u₀, u₁, …] =
[(R, u₀), (R − u₀, u₁), (R − u₀ − u₁, u₂), …]`. -/
def kids : Finset V → List V → List (Finset V × V)
  | _, [] => []
  | R, u :: l => (R, u) :: kids (R.erase u) l

/-- A slot order: at every subproblem `(T, v)` the list `ord T v` enumerates, without repetition,
exactly the neighbours of `v` in `T − v` ("Fix orders at each subproblem"). -/
def IsSlotOrder (ord : Finset V → V → List V) : Prop :=
  ∀ T v, (ord T v).Nodup ∧ ∀ u, u ∈ ord T v ↔ u ∈ T ∧ u ≠ v ∧ G.Adj v u

/-- The log-odds derivative `Δ_T(i,j) = [i=j] + P_{T−N[i]}(σ_j) − P_{T−i}(σ_j)`; it equals
`Cov_T(i,j)/V(p_i)` (`covf_eq_one_step`). -/
def opDelta (b : V → K) (T : Finset V) (i j : V) : K :=
  (if i = j then 1 else 0) + occf G b (delN G T i) j - occf G b (T.erase i) j

/-- Ordered paths from `(T, i)` to `j`, with fuel `n`; a path is the list of its nodes
`(T_h, v_h)`, `h = 1, …, m` (the root is not listed); a path stops at its first visit to `j`. -/
def opathsN (ord : Finset V → V → List V) : ℕ → Finset V → V → V → List (List (Finset V × V))
  | 0, _, _, _ => []
  | n + 1, T, i, j =>
      if i = j then [[]] else
        (kids (T.erase i) (ord T i)).flatMap
          (fun p => (opathsN ord n p.1 p.2 j).map (fun γ => p :: γ))

/-- Ordered paths from `(T, i)` to `j` (fuel `|T| + 1` suffices: every step deletes a vertex). -/
def opaths (ord : Finset V → V → List V) (T : Finset V) (i j : V) : List (List (Finset V × V)) :=
  opathsN ord (T.card + 1) T i j

/-- The contribution of an ordered path, `(−1)^m ∏_{h=1}^m p^{T_h}(v_h)`. -/
def opathW (b : V → K) (Γ : List (Finset V × V)) : K := (Γ.map (fun p => -occf G b p.1 p.2)).prod

/-- The node reached from `(R, v)` by the slot address `γ` (root first), `none` at a missing slot. -/
def opState (ord : Finset V → V → List V) {d : ℕ} : Finset V × V → List (Fin d) →
    Option (Finset V × V)
  | p, [] => some p
  | p, k :: γ =>
      match (kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | some p' => opState ord p' γ
      | none => none

/-- Vacancies of the ordered-deletion tree from `(T, i)`, `1` at missing slots. -/
def opZ (b : V → ℝ) (ord : Finset V → V → List V) {d : ℕ} (T : Finset V) (i : V)
    (γ : List (Fin d)) : ℝ :=
  match opState ord (T, i) γ with
  | some p => vacf G b p.1 p.2
  | none => 1

/-- Activities of the ordered-deletion tree from `(T, i)`, `0` at missing slots. -/
def opAct (b : V → ℝ) (ord : Finset V → V → List V) {d : ℕ} (T : Finset V) (i : V)
    (γ : List (Fin d)) : ℝ :=
  match opState ord (T, i) γ with
  | some p => b p.2
  | none => 0

end Defs

/-! ## Nodes -/

section Nodes

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {K : Type*} [Field K]

theorem op_mem_indepSets {S I : Finset V} : I ∈ indepSets G S ↔ I ⊆ S ∧ IsIndep G I := by
  unfold indepSets; simp

/-- **OP-SPLIT** (helper) splitting a weighted sum over configurations on `σ_v`:
`Σ_{J ⊆ T} w(J) g(J) = Σ_{J ⊆ T−v} w(J) g(J) + b_v Σ_{J ⊆ T−N[v]} w(J) g(J ∪ {v})`. -/
theorem sum_split (b : V → K) {T : Finset V} {v : V} (hv : v ∈ T) (g : Finset V → K) :
    ∑ J ∈ indepSets G T, (∏ u ∈ J, b u) * g J =
      ∑ J ∈ indepSets G (T.erase v), (∏ u ∈ J, b u) * g J +
        b v * ∑ J ∈ indepSets G (delN G T v), (∏ u ∈ J, b u) * g (insert v J) := by
  rw [← sum_filter_add_sum_filter_not (indepSets G T) (fun I => v ∈ I), add_comm]
  congr 1
  · congr 1
    ext I
    rw [mem_filter, op_mem_indepSets, op_mem_indepSets]
    constructor
    · rintro ⟨⟨hIS, hI⟩, hvI⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun h => hvI (h ▸ hx), hIS hx⟩, hI⟩
    · rintro ⟨hIS, hI⟩
      refine ⟨⟨fun x hx => (mem_erase.mp (hIS hx)).2, hI⟩, fun h => ?_⟩
      exact (mem_erase.mp (hIS h)).1 rfl
  · rw [mul_sum]
    refine sum_bij' (fun I _ => I.erase v) (fun J _ => insert v J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      rw [mem_filter, op_mem_indepSets] at hI
      obtain ⟨⟨hIS, hI⟩, hvI⟩ := hI
      rw [op_mem_indepSets]
      refine ⟨fun u hu => ?_, fun x hx y hy => hI x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
      have hu' := mem_erase.mp hu
      unfold delN
      rw [mem_filter, mem_erase]
      exact ⟨⟨hu'.1, hIS hu'.2⟩, hI v hvI u hu'.2⟩
    · intro J hJ
      rw [op_mem_indepSets] at hJ
      obtain ⟨hJS, hJ⟩ := hJ
      have hJS' : ∀ u ∈ J, u ≠ v ∧ u ∈ T ∧ ¬ G.Adj v u := by
        intro u hu
        have := hJS hu
        unfold delN at this
        rw [mem_filter, mem_erase] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      rw [mem_filter, op_mem_indepSets]
      refine ⟨⟨?_, ?_⟩, mem_insert_self v J⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact hv
        · exact (hJS' u hu).2.1
      · intro x hx y hy
        rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
        · rw [hx, hy]; exact G.irrefl
        · rw [hx]; exact (hJS' y hy).2.2
        · rw [hy]; exact fun h => (hJS' x hx).2.2 h.symm
        · exact hJ x hx y hy
    · intro I hI
      exact insert_erase (mem_filter.mp hI).2
    · intro J hJ
      apply erase_insert
      intro hvJ
      rw [op_mem_indepSets] at hJ
      have := hJ.1 hvJ
      unfold delN at this
      rw [mem_filter, mem_erase] at this
      exact this.1.1 rfl
    · intro I hI
      have hvI := (mem_filter.mp hI).2
      rw [← mul_prod_erase I (fun u => b u) hvI, insert_erase hvI]
      ring

theorem notMem_delN_self {T : Finset V} {v : V} : v ∉ delN G T v := by
  unfold delN; simp

theorem delN_subset {T : Finset V} {v : V} : delN G T v ⊆ T := by
  intro x hx; unfold delN at hx; exact (mem_erase.1 (mem_filter.1 hx).1).2

/-- The occupancy numerator as a weighted sum of indicators. -/
theorem occf_eq_sum (b : V → K) (T : Finset V) (j : V) :
    occf G b T j = (∑ J ∈ indepSets G T, (∏ u ∈ J, b u) * (if j ∈ J then 1 else 0)) / Zf G b T := by
  unfold occf; congr 1; rw [sum_filter]
  exact sum_congr rfl fun J _ => by split_ifs <;> simp

/-- Occupancy of an absent vertex is zero. -/
theorem occf_of_notMem (b : V → K) {T : Finset V} {j : V} (hj : j ∉ T) : occf G b T j = 0 := by
  unfold occf
  have : (indepSets G T).filter (fun J => j ∈ J) = ∅ := by
    ext J
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro hJ hjJ
    exact hj ((op_mem_indepSets.1 hJ).1 hjJ)
  rw [this, sum_empty, zero_div]

/-- Occupancy in closed form `p_v = b_v Z(T−N[v]) / Z(T)`. -/
theorem occf_self (b : V → K) {T : Finset V} {v : V} (hv : v ∈ T) :
    occf G b T v = b v * Zf G b (delN G T v) / Zf G b T := by
  rw [occf_eq_sum, sum_split b hv]
  have h1 : ∑ J ∈ indepSets G (T.erase v), (∏ u ∈ J, b u) * (if v ∈ J then (1 : K) else 0) = 0 :=
    sum_eq_zero fun J hJ => by
      rw [if_neg (fun h => (mem_erase.1 ((op_mem_indepSets.1 hJ).1 h)).1 rfl), mul_zero]
  rw [h1, zero_add]
  unfold Zf
  congr 2
  exact sum_congr rfl fun J _ => by rw [if_pos (mem_insert_self v J), mul_one]

/-- **OP-DEL** (`Z_delete` with vertex weights): `Z(T) = Z(T − v) + b_v Z(T − N[v])`. -/
theorem Zf_delete (b : V → K) {T : Finset V} {v : V} (hv : v ∈ T) :
    Zf G b T = Zf G b (T.erase v) + b v * Zf G b (delN G T v) := by
  have h := sum_split (G := G) b hv (fun _ => (1 : K))
  simp only [mul_one] at h
  exact h

/-- **OP-PIN** pinning an occupied site: configurations containing `v` are `{v} ∪ J′` with
`J′` independent in `T − N[v]`. -/
theorem sum_pin (b : V → K) {T : Finset V} {v : V} (hv : v ∈ T) (g : Finset V → K) :
    ∑ J ∈ (indepSets G T).filter (fun J => v ∈ J), (∏ u ∈ J, b u) * g J =
      b v * ∑ J ∈ indepSets G (delN G T v), (∏ u ∈ J, b u) * g (insert v J) := by
  have h := sum_split (G := G) b hv (fun J => if v ∈ J then g J else 0)
  have h1 : ∑ J ∈ indepSets G (T.erase v), (∏ u ∈ J, b u) * (if v ∈ J then g J else 0) = 0 :=
    sum_eq_zero fun J hJ => by
      rw [if_neg (fun h => (mem_erase.1 ((op_mem_indepSets.1 hJ).1 h)).1 rfl), mul_zero]
  rw [h1, zero_add] at h
  rw [sum_filter]
  calc ∑ J ∈ indepSets G T, (if v ∈ J then (∏ u ∈ J, b u) * g J else 0)
      = ∑ J ∈ indepSets G T, (∏ u ∈ J, b u) * (if v ∈ J then g J else 0) :=
        sum_congr rfl fun J _ => by split_ifs <;> simp
    _ = _ := by
        rw [h]
        congr 1
        exact sum_congr rfl fun J _ => by rw [if_pos (mem_insert_self v J)]

/-- **OP-TOTAL** total probability on `σ_v`: for `j ≠ v`,
`P_T(j) = p_v P_{T−N[v]}(j) + (1 − p_v) P_{T−v}(j)`. -/
theorem occf_total (b : V → K) {T : Finset V} {v j : V} (hv : v ∈ T) (hjv : j ≠ v)
    (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    occf G b T j = occf G b T v * occf G b (delN G T v) j +
      (1 - occf G b T v) * occf G b (T.erase v) j := by
  have hT := hZ T (subset_refl T)
  have hTv := hZ _ (erase_subset v T)
  have hTN : Zf G b (delN G T v) ≠ 0 := hZ _ delN_subset
  have hsplit := sum_split (G := G) b hv (fun J => if j ∈ J then (1 : K) else 0)
  have hins : ∀ J : Finset V, (if j ∈ insert v J then (1 : K) else 0) = if j ∈ J then 1 else 0 :=
    fun J => by simp only [mem_insert, hjv, false_or]
  simp only [hins] at hsplit
  rw [occf_self b hv, occf_eq_sum b T j, occf_eq_sum b (delN G T v) j,
    occf_eq_sum b (T.erase v) j, hsplit]
  have hdel := Zf_delete (G := G) b hv
  rw [hdel] at hT ⊢
  field_simp
  ring

/-- **OP-COV1** one step of the covariance: `Cov_T(i,j) = V(p_i) Δ_T(i,j)`. -/
theorem covf_eq_one_step (b : V → K) {T : Finset V} {i : V} (hi : i ∈ T) (j : V)
    (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    covf G b T i j = varf G b T i * opDelta G b T i j := by
  have hT := hZ T (subset_refl T)
  by_cases hij : i = j
  · subst hij
    have h2 : occ2f G b T i i = occf G b T i := by
      unfold occ2f occf; simp only [and_self]
    have hd : opDelta G b T i i = 1 := by
      unfold opDelta
      rw [occf_of_notMem b notMem_delN_self, occf_of_notMem b (notMem_erase i T)]
      simp
    unfold covf varf; rw [h2, hd]; ring
  · have h2 : occ2f G b T i j = occf G b T i * occf G b (delN G T i) j := by
      have hTN : Zf G b (delN G T i) ≠ 0 := hZ _ delN_subset
      have hp := sum_pin (G := G) b hi (fun J => if j ∈ J then (1 : K) else 0)
      have hins : ∀ J : Finset V, (if j ∈ insert i J then (1 : K) else 0) = if j ∈ J then 1 else 0 :=
        fun J => by simp only [mem_insert, Ne.symm hij, false_or]
      simp only [hins] at hp
      have e1 : occ2f G b T i j = (∑ J ∈ (indepSets G T).filter (fun J => i ∈ J),
          (∏ u ∈ J, b u) * (if j ∈ J then (1 : K) else 0)) / Zf G b T := by
        unfold occ2f; congr 1
        rw [sum_filter, sum_filter]
        exact sum_congr rfl fun J _ => by by_cases h1 : i ∈ J <;> by_cases h2 : j ∈ J <;> simp [h1, h2]
      rw [e1, hp, occf_self b hi, occf_eq_sum b (delN G T i) j]
      field_simp
    have ht := occf_total b hi (Ne.symm hij) hZ
    unfold covf varf opDelta
    rw [h2, ht, if_neg hij]
    ring

/-- **OP-STEP** deleting one vertex: `P_T(j) − P_{T−u}(j) = p_u Δ_T(u,j)` for `u ∈ T`. -/
theorem occf_sub_erase (b : V → K) {T : Finset V} {u : V} (hu : u ∈ T) (j : V)
    (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    occf G b T j - occf G b (T.erase u) j = occf G b T u * opDelta G b T u j := by
  by_cases huj : u = j
  · subst huj
    rw [occf_of_notMem b (notMem_erase u T)]
    unfold opDelta
    rw [occf_of_notMem b notMem_delN_self, occf_of_notMem b (notMem_erase u T)]
    simp
  · rw [occf_total b hu (Ne.symm huj) hZ]
    unfold opDelta
    rw [if_neg huj]
    ring

/-- Children lie in the parent set and come from the slot list. -/
theorem mem_kids {R : Finset V} {l : List V} {p : Finset V × V} (hp : p ∈ kids R l) :
    p.1 ⊆ R ∧ p.2 ∈ l := by
  induction l generalizing R with
  | nil => simp [kids] at hp
  | cons u l ih =>
    simp only [kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨subset_refl _, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hp
      exact ⟨h1.trans (erase_subset u R), List.mem_cons_of_mem u h2⟩

/-- With a duplicate-free slot list inside the parent set, every child root is alive. -/
theorem kids_root_mem {R : Finset V} {l : List V} (hl : ∀ x ∈ l, x ∈ R) (hnd : l.Nodup)
    {p : Finset V × V} (hp : p ∈ kids R l) : p.2 ∈ p.1 := by
  induction l generalizing R with
  | nil => simp [kids] at hp
  | cons u l ih =>
    simp only [kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hl u List.mem_cons_self
    · refine ih (fun x hx => mem_erase.2 ⟨fun h => ?_, hl x (List.mem_cons_of_mem u hx)⟩)
        (List.nodup_cons.1 hnd).2 hp
      subst h; exact (List.nodup_cons.1 hnd).1 hx

theorem length_kids (R : Finset V) (l : List V) : (kids R l).length = l.length := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [kids, ih]

/-- A slot order removes exactly the closed neighbourhood. -/
theorem sdiff_ord_eq_delN {ord : Finset V → V → List V} (hord : IsSlotOrder G ord)
    (T : Finset V) (v : V) : (T.erase v) \ (ord T v).toFinset = delN G T v := by
  ext x
  have h := (hord T v).2 x
  simp only [mem_sdiff, mem_erase, List.mem_toFinset, h, delN, mem_filter]
  tauto

/-- Telescoping occupancies along the slot list. -/
theorem occf_tele (b : V → K) (j : V) (l : List V) (R : Finset V) :
    occf G b R j - occf G b (R \ l.toFinset) j =
      ((kids R l).map (fun p => occf G b p.1 j - occf G b (p.1.erase p.2) j)).sum := by
  induction l generalizing R with
  | nil => simp [kids]
  | cons u l ih =>
    have e : R \ (u :: l).toFinset = (R.erase u) \ l.toFinset := by
      ext x; simp only [mem_sdiff, List.toFinset_cons, mem_insert, List.mem_toFinset, mem_erase,
        not_or]; tauto
    rw [e]
    simp only [kids, List.map_cons, List.sum_cons]
    rw [← ih (R.erase u)]
    ring

/-- `occf_sub_erase` for an arbitrary vertex (both sides vanish off `R`). -/
theorem occf_sub_erase' (b : V → K) {T R : Finset V} (hRT : R ⊆ T) (u j : V)
    (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    occf G b R j - occf G b (R.erase u) j = occf G b R u * opDelta G b R u j := by
  by_cases hu : u ∈ R
  · exact occf_sub_erase b hu j (fun R' hR' => hZ R' (hR'.trans hRT))
  · rw [erase_eq_of_notMem hu, occf_of_notMem b hu]; ring

/-- Sum over a `flatMap`. -/
theorem sum_map_flatMap {α β : Type*} (L : List α) (f : α → List β) (W : β → K) :
    ((L.flatMap f).map W).sum = (L.map fun a => ((f a).map W).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **OP-TELE** differentiating the ordered recursion: for `i ≠ j`,
`Δ_T(i,j) = −Σ_k p^{T_k}(u_k) Δ_{T_k}(u_k, j)` over the children of `(T, i)`. -/
theorem opDelta_rec (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord)
    {T : Finset V} {i j : V} (hi : i ∈ T) (hij : i ≠ j) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    opDelta G b T i j =
      -((kids (T.erase i) (ord T i)).map
          (fun p => occf G b p.1 p.2 * opDelta G b p.1 p.2 j)).sum := by
  have ht := occf_tele (G := G) b j (ord T i) (T.erase i)
  rw [sdiff_ord_eq_delN hord] at ht
  have hL : opDelta G b T i j = occf G b (delN G T i) j - occf G b (T.erase i) j := by
    unfold opDelta; rw [if_neg hij]; ring
  rw [hL]
  have hmap : (kids (T.erase i) (ord T i)).map
      (fun p => occf G b p.1 j - occf G b (p.1.erase p.2) j) =
      (kids (T.erase i) (ord T i)).map (fun p => occf G b p.1 p.2 * opDelta G b p.1 p.2 j) := by
    refine List.map_congr_left fun p hp => ?_
    exact occf_sub_erase' b ((mem_kids hp).1.trans (erase_subset i T)) p.2 j hZ
  rw [hmap] at ht
  linear_combination -ht

/-- **OP-UNROLL** unrolling the recursion into ordered paths: `Δ_T(i,j) = Σ_Γ (−1)^m ∏ p_h^ord`. -/
theorem opDelta_eq_paths (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord)
    {T : Finset V} {i : V} (hi : i ∈ T) (j : V) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    opDelta G b T i j = ((opaths ord T i j).map (opathW G b)).sum := by
  have key : ∀ n (T : Finset V) (i : V), i ∈ T → T.card < n → (∀ R ⊆ T, Zf G b R ≠ 0) →
      opDelta G b T i j = ((opathsN ord n T i j).map (opathW G b)).sum := by
    intro n
    induction n with
    | zero => intro T i _ h; omega
    | succ n ih =>
      intro T i hi hcard hZ
      unfold opathsN
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        unfold opDelta
        rw [occf_of_notMem b notMem_delN_self, occf_of_notMem b (notMem_erase i T)]
        simp [opathW]
      · rw [if_neg hij, sum_map_flatMap, opDelta_rec b hord hi hij hZ]
        have hcong : (kids (T.erase i) (ord T i)).map
            (fun p => (((opathsN ord n p.1 p.2 j).map (fun γ => p :: γ)).map (opathW G b)).sum) =
            (kids (T.erase i) (ord T i)).map
              (fun p => (-1 : K) * (occf G b p.1 p.2 * opDelta G b p.1 p.2 j)) := by
          refine List.map_congr_left fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_kids hp
          have hroot : p.2 ∈ p.1 := kids_root_mem (fun x hx => by
              have := ((hord T i).2 x).1 hx
              exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hp
          have hc : p.1.card < n := by
            have := card_le_card hp1
            have hT1 := card_pos.2 ⟨i, hi⟩
            rw [card_erase_of_mem hi] at this
            omega
          rw [ih p.1 p.2 hroot hc (fun R hR => hZ R (hR.trans (hp1.trans (erase_subset i T)))),
            List.map_map]
          have : (opathW G b ∘ fun γ => p :: γ) = fun γ => -occf G b p.1 p.2 * opathW G b γ := by
            funext γ; simp [opathW]
          rw [this, List.sum_map_mul_left]
          ring
        rw [hcong, List.sum_map_mul_left]
        ring
  exact key (T.card + 1) T i hi (Nat.lt_succ_self _) hZ

/-- **OP-VACPROD** slot telescoping (pattern `CriticalCounting.hcZ_sdiff_eq`): if the slot list
`l` covers the alive neighbours of `v` (`(T − v) ∖ l = T − N[v]`), then
`Z(T − N[v]) = Z(T − v) ∏_k vac_{T_k}(u_k)`. -/
theorem vacf_kids_prod (b : V → K) {T : Finset V} {v : V} (l : List V)
    (hl : (T.erase v) \ l.toFinset = delN G T v) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    Zf G b (delN G T v) = Zf G b (T.erase v) * ((kids (T.erase v) l).map
      (fun p => vacf G b p.1 p.2)).prod := by
  have key : ∀ (l : List V) (R : Finset V), R ⊆ T →
      Zf G b (R \ l.toFinset) = Zf G b R * ((kids R l).map (fun p => vacf G b p.1 p.2)).prod := by
    intro l
    induction l with
    | nil => intro R _; simp [kids]
    | cons u l ih =>
      intro R hR
      have hRu : R.erase u ⊆ T := (erase_subset u R).trans hR
      have e : R \ (u :: l).toFinset = (R.erase u) \ l.toFinset := by
        ext x; simp only [mem_sdiff, List.toFinset_cons, mem_insert, List.mem_toFinset, mem_erase,
          not_or]; tauto
      rw [e, ih (R.erase u) hRu]
      simp only [kids, List.map_cons, List.prod_cons]
      unfold vacf
      have hR0 := hZ R hR
      field_simp
  rw [← hl, key l (T.erase v) (erase_subset v T)]

/-- **OP-POS** at real nonnegative activities every partition function is `≥ 1`
(nonvanishing hypothesis discharged; non-vacuity witness for `hZ`). -/
theorem one_le_Zf {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) : 1 ≤ Zf G b T := by
  unfold Zf
  have hmem : (∅ : Finset V) ∈ indepSets G T := op_mem_indepSets.2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
  have := single_le_sum (f := fun J : Finset V => ∏ v ∈ J, b v)
    (fun J _ => prod_nonneg fun v _ => hb v) hmem
  simpa using this

/-- **OP-VACBD** at real activities in `[0, λ]`: `1/(1+λ) ≤ vac_T(v) ≤ 1`. -/
theorem vacf_bounds {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    (T : Finset V) (v : V) : 1 / (1 + lam) ≤ vacf G b T v ∧ vacf G b T v ≤ 1 := by
  have hlam : 0 ≤ lam := (hb v).trans (hbl v)
  have hmono : ∀ S T : Finset V, S ⊆ T → Zf G b S ≤ Zf G b T := by
    intro S T hST
    unfold Zf
    refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) (fun J _ _ => prod_nonneg fun v _ => hb v)
    rw [op_mem_indepSets] at hJ ⊢
    exact ⟨hJ.1.trans hST, hJ.2⟩
  have hpos : ∀ S, 0 < Zf G b S := fun S => lt_of_lt_of_le one_pos (one_le_Zf hb S)
  unfold vacf
  by_cases hv : v ∈ T
  · have hdel := Zf_delete (G := G) b hv
    have h1 : Zf G b (delN G T v) ≤ Zf G b (T.erase v) :=
      hmono _ _ (fun x hx => by unfold delN at hx; exact (mem_filter.1 hx).1)
    have h2 : 0 ≤ b v * Zf G b (delN G T v) := mul_nonneg (hb v) (hpos _).le
    have h3 : b v * Zf G b (delN G T v) ≤ lam * Zf G b (T.erase v) :=
      mul_le_mul (hbl v) h1 (hpos _).le hlam
    have hT := hpos T
    have hTv := hpos (T.erase v)
    constructor
    · rw [div_le_div_iff₀ (by linarith) hT]; nlinarith
    · rw [div_le_one hT]; linarith
  · rw [erase_eq_of_notMem hv, div_self (hpos T).ne']
    constructor
    · rw [div_le_one (by linarith)]; linarith
    · exact le_rfl

/-- Walking one more slot from a node. -/
theorem opState_append (ord : Finset V → V → List V) {d : ℕ} (γ : List (Fin d)) (k : Fin d) :
    ∀ p : Finset V × V, opState ord p (γ ++ [k]) =
      (opState ord p γ).bind (fun q => (kids (q.1.erase q.2) (ord q.1 q.2))[(k : ℕ)]?) := by
  induction γ with
  | nil =>
    intro p
    simp only [List.nil_append, opState, Option.bind_some]
    cases h : (kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? <;> simp [opState]
  | cons k' γ ih =>
    intro p
    simp only [List.cons_append, opState]
    cases h : (kids (p.1.erase p.2) (ord p.1 p.2))[(k' : ℕ)]? with
    | none => simp
    | some p' => simp [ih p']

/-- Reached nodes have their root alive and their set inside the start set. -/
theorem opState_inv {ord : Finset V → V → List V} (hord : IsSlotOrder G ord) {d : ℕ}
    (γ : List (Fin d)) : ∀ p q : Finset V × V, p.2 ∈ p.1 → opState ord p γ = some q →
      q.2 ∈ q.1 ∧ q.1 ⊆ p.1 := by
  induction γ with
  | nil => intro p q hp h; simp only [opState, Option.some.injEq] at h; subst h; exact ⟨hp, le_rfl⟩
  | cons k γ ih =>
    intro p q hp h
    simp only [opState] at h
    cases hk : (kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hroot : p'.2 ∈ p'.1 := kids_root_mem (fun x hx => by
          have := ((hord p.1 p.2).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hmem
      obtain ⟨h1, h2⟩ := ih p' q hroot h
      exact ⟨h1, h2.trans ((mem_kids hmem).1.trans (erase_subset _ _))⟩

/-- Every node at a nonempty address is a child of some node. -/
theorem opState_parent (ord : Finset V → V → List V) {d : ℕ} (γ : List (Fin d)) :
    ∀ (p q : Finset V × V) (k : Fin d), opState ord p (k :: γ) = some q →
      ∃ r : Finset V × V, q ∈ kids (r.1.erase r.2) (ord r.1 r.2) := by
  induction γ with
  | nil =>
    intro p q k h
    simp only [opState] at h
    cases hk : (kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      simp only [opState, Option.some.injEq] at h
      subst h
      exact ⟨p, List.mem_of_getElem? hk⟩
  | cons k' γ ih =>
    intro p q k h
    simp only [opState] at h
    cases hk : (kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      exact ih p' q k' h

/-- Padding a short list by ones (pattern `CriticalCounting.prod_fin_sech_getD`). -/
theorem prod_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
    ∏ i : Fin k, ((L[(i : ℕ)]?).map g).getD 1 = (L.map g).prod := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.prod_cons]
    rw [ih (by simp at hk; omega)]
    rfl

/-- **OP-TREE** the ordered-deletion tree satisfies the vacancy recursion at every live node with
at most `d` slots (padding slots have vacancy `1`), and is consistent at missing slots. -/
theorem opZ_recur (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) {ord : Finset V → V → List V}
    (hord : IsSlotOrder G ord) {d : ℕ} (T : Finset V) {i : V} (hi : i ∈ T) (γ : List (Fin d))
    (hlen : ∀ p, opState ord (T, i) γ = some p → (ord p.1 p.2).length ≤ d) :
    1 / opZ G b ord T i γ = 1 + opAct b ord T i γ * ∏ k : Fin d, opZ G b ord T i (γ ++ [k]) := by
  cases hst : opState ord (T, i) γ with
  | none =>
    have hz : opZ G b ord T i γ = 1 := by unfold opZ; rw [hst]
    have ha : opAct b ord T i γ = 0 := by unfold opAct; rw [hst]
    rw [hz, ha]; simp
  | some q =>
    obtain ⟨hq, -⟩ := opState_inv hord γ (T, i) q hi hst
    have hz : opZ G b ord T i γ = vacf G b q.1 q.2 := by unfold opZ; rw [hst]
    have ha : opAct b ord T i γ = b q.2 := by unfold opAct; rw [hst]
    have hchild : ∀ k : Fin d, opZ G b ord T i (γ ++ [k]) =
        (((kids (q.1.erase q.2) (ord q.1 q.2))[(k : ℕ)]?).map
          (fun p : Finset V × V => vacf G b p.1 p.2)).getD 1 := by
      intro k
      unfold opZ
      rw [opState_append, hst, Option.bind_some]
      cases (kids (q.1.erase q.2) (ord q.1 q.2))[(k : ℕ)]? <;> rfl
    rw [hz, ha]
    simp_rw [hchild]
    rw [prod_fin_pad (g := fun p : Finset V × V => vacf G b p.1 p.2)
      (L := kids (q.1.erase q.2) (ord q.1 q.2)) (hk := by rw [length_kids]; exact hlen q hst)]
    have hZq : ∀ R ⊆ q.1, Zf G b R ≠ 0 := fun R _ => (lt_of_lt_of_le one_pos (one_le_Zf hb R)).ne'
    have hT : Zf G b q.1 ≠ 0 := hZq _ (subset_refl _)
    have hTv : Zf G b (q.1.erase q.2) ≠ 0 := hZq _ (erase_subset _ _)
    rw [vacf, one_div, inv_div, Zf_delete b hq,
      vacf_kids_prod b (ord q.1 q.2) (sdiff_ord_eq_delN hord q.1 q.2) hZq]
    field_simp

/-- **OP-DEG** below the root every live node has at most `d` alive neighbours (the predecessor is
deleted), on graphs of maximum degree `≤ d+1`; at the root this is the hypothesis `hroot`. -/
theorem opState_len_le {ord : Finset V → V → List V} (hord : IsSlotOrder G ord) {d : ℕ}
    [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (i : V)
    (hroot : (ord T i).length ≤ d) (γ : List (Fin d)) (p : Finset V × V)
    (hp : opState ord (T, i) γ = some p) : (ord p.1 p.2).length ≤ d := by
  cases γ with
  | nil =>
    simp only [opState, Option.some.injEq] at hp
    subst hp; exact hroot
  | cons k γ =>
    obtain ⟨r, hmem⟩ := opState_parent ord γ (T, i) p k hp
    obtain ⟨hsub, hpr⟩ := mem_kids hmem
    have hadj : G.Adj r.2 p.2 := (((hord r.1 r.2).2 p.2).1 hpr).2.2
    have hrp : r.2 ∉ p.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
    rw [← List.toFinset_card_of_nodup (hord p.1 p.2).1]
    have hs : (ord p.1 p.2).toFinset ⊆ (G.neighborFinset p.2).erase r.2 := by
      intro x hx
      rw [List.mem_toFinset, (hord p.1 p.2).2 x] at hx
      refine mem_erase.2 ⟨fun h => hrp (h ▸ hx.1), (G.mem_neighborFinset _ _).2 hx.2.2⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj.symm),
      G.card_neighborFinset_eq_degree] at hc
    have := hdeg p.2
    omega

/-- **OP-CANON** non-vacuity witness for `IsSlotOrder`: the canonical order (any fixed
enumeration of the alive neighbours) is a slot order. -/
theorem isSlotOrder_canon [Fintype V] :
    IsSlotOrder G (fun T v => ((T.erase v).filter (G.Adj v)).toList) := by
  intro T v
  refine ⟨Finset.nodup_toList _, fun u => ?_⟩
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_erase]
  tauto

/-- **OP-ZF-CONST** bridge to the main-line uniform-activity `Z`. -/
theorem Zf_const (lam : ℝ) (T : Finset V) : Zf G (fun _ => lam) T = Z G lam T := by
  unfold Zf Z
  exact sum_congr rfl fun J _ => prod_const lam

end Nodes

/-! ## Targets -/

section Targets

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {K : Type*} [Field K]

/-- **ORDERED-PATH, exterior occupancy recursion** (`sparse.md` §2 "ordered recursion";
`arms.md:42`; `observations.md:76`): for `v ∈ T`, any slot list `l` covering the alive neighbours
of `v` (`(T − v) ∖ l = T − N[v]`), and `Zf ≠ 0` on the induced subproblems of `T`,
`1 / vac_T(v) = 1 + b_v ∏_k vac_{T_k}(u_k)`. -/
theorem op_rec (b : V → K) {T : Finset V} {v : V} (hv : v ∈ T) (l : List V)
    (hl : (T.erase v) \ l.toFinset = delN G T v) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    1 / vacf G b T v =
      1 + b v * ((kids (T.erase v) l).map (fun p => vacf G b p.1 p.2)).prod := by
  have hT : Zf G b T ≠ 0 := hZ T (subset_refl T)
  have hTv : Zf G b (T.erase v) ≠ 0 := hZ _ (erase_subset v T)
  rw [vacf, one_div, inv_div, Zf_delete b hv, vacf_kids_prod b l hl hZ]
  field_simp

/-- **ORDERED-PATH, covariance path formula** (`sparse.md` §4, quoted in the module docstring):
for a slot order `ord`, `i ∈ T` and `Zf ≠ 0` on the induced subproblems of `T`,
`Cov_T(σ_i, σ_j) = V(p_i) Σ_{Γ ordered path i → j} (−1)^{|Γ|} ∏_{h} p^{T_h}(v_h)`. -/
theorem op_cov (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord)
    {T : Finset V} {i : V} (hi : i ∈ T) (j : V) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    covf G b T i j = varf G b T i * ((opaths ord T i j).map (opathW G b)).sum := by
  rw [covf_eq_one_step b hi j hZ, opDelta_eq_paths b hord hi j hZ]

/-- **ORDERED-PATH, bridge to CRIT-SSM-GEN** (G4 GR-1 "the bridge … so that `crit_ssm` and
`near_fixed_point` apply"; G4-check §1.3 fix: activities `≤ λ_c`): on a graph of maximum degree
`≤ d+1`, at real activities in `[0, λ_c]`, for a slot order and a root `i ∈ T` with at most `d`
slots, the ordered-deletion tree from `(T, i)` is an `SCAng.IsVacTree` of every depth `R`. -/
theorem op_isVacTree [Fintype V] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (b : V → ℝ)
    (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d) {ord : Finset V → V → List V}
    (hord : IsSlotOrder G ord) (T : Finset V) {i : V} (hi : i ∈ T) (hroot : (ord T i).length ≤ d)
    (R : ℕ) : SCAng.IsVacTree d R (opAct b ord T i) (opZ G b ord T i) where
  act_nonneg γ _ := by
    unfold opAct; split
    · exact hb0 _
    · exact le_rfl
  act_le γ _ := by
    unfold opAct; split
    · exact hb1 _
    · exact (lamc_pos hd).le
  recur γ _ := by
    rw [opZ_recur b hb0 hord T hi γ (opState_len_le hord hdeg T i hroot γ)]
  leaf_ge γ _ := by
    unfold opZ; split
    · exact (vacf_bounds hb0 hb1 _ _).1
    · rw [div_le_one (by have := lamc_pos hd; linarith)]; linarith [lamc_pos hd]
  leaf_le γ _ := by
    unfold opZ; split
    · exact (vacf_bounds hb0 hb1 _ _).2
    · exact le_rfl

/-- **ORDERED-PATH, bridge to the main-line `DeletionTree`**: the vacancies of the concrete walk
tree `DirectedProblem.toTree` are the ordered-deletion vacancies `vacf` at constant activity
`λ_c`, so `op_rec` and `op_cov` apply at its nodes. -/
theorem op_toTree_z {d : ℕ} (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (st : WalkState V) (hst : P.run w = some st) :
    (P.toTree hd).z w = vacf P.G (fun _ => lamc d) st.R st.cur := by
  show P.zw (lamc d) w = _
  unfold DirectedProblem.zw
  rw [hst]
  unfold vacf vac
  rw [Zf_const, Zf_const]

end Targets

end CritFPTAS.SCGen
