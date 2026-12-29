import CritFPTAS.WalksPaths

/-!
# Non-good vertices (green.tex Lemma `lem:goodrows`, first part)

Source: `paper/parts/green.tex` lines 88–89 (proof of Lemma `lem:goodrows`, first assertion):
"The vertices with some expected actual departure entry less than `h(v)/(2(d+1))` cost at most
`C_d` in the first sum, by the deviation from the port mean in (portnorms). … At any other vertex
outside this exceptional set, conditional on a visit, the outgoing port distribution dominates half
the fresh uniform law. Any fresh failure by step `8r` also gives a failure by then when earlier
restrictions are retained. Therefore on the nonexceptional part of `S_R`,
`Σ_v h(v) b_{8r}(v) ≤ 16r`, by counting launch times within `8r` of `T`. The contribution to the
first sum from this part is at most `16 e^{1-R} r⁵`, summable over `R`."

* `firstPort`, `survPort N v p`: the fresh stopped walk from `v` departing through port `p`
  survives `N` steps (`Σ_p survPort = survLen (N+1)`, `(d+1) survPort ≤ 1`);
* `coupling_tau` (**coupling**): a display `τ` with head `v`, continued through an allowed port `p`,
  survives `N` more steps only along fresh surviving paths from `v` through `p`, with the same
  conditional weights;
* `sum_launch_le`: `Σ_τ (π(τ) - Σ_{l ⊒ τ, |l| = |τ|+N} π(l)) ≤ N + 1` (launch times within `N`
  of the stopping time);
* `sum_visit_fail_le`: `Σ_{v nonexceptional} h(v) b_N(v) ≤ 2(N+1)`;
* `exc_sum_le`: the exceptional vertices cost at most `(2(d+1)/d)² ‖(I - UUᵀ)g‖²`;
* `sum_pow5_exp_le`: `Σ_k 2^{5k} e^{1-2^k} ≤ 1440 e`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d)

/-! ### Fresh walks through a prescribed first port -/

/-- The first departure port of a fresh display `λ` from `v` (stored newest first). -/
def firstPort (v : V) (lam : List V) : Option (Fin (d + 1)) :=
  lam.dropLast.getLast?.map (σ.slot v)

/-- `Pr(fresh walk from v departs through p and survives N steps)`. -/
noncomputable def survPort (N : ℕ) (v : V) (p : Fin (d + 1)) : ℝ :=
  ∑ lam ∈ (liveSet G v).filter (fun lam => lam.length = N + 1 ∧ firstPort σ v lam = some p),
    liveWt d lam

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma suffix_of_dropLast_getLast {v u : V} {lam : List V} (hlast : lam.getLast? = some v)
    (hu : lam.dropLast.getLast? = some u) : [u, v] <:+ lam := by
  have hne : lam ≠ [] := by rintro rfl; simp at hlast
  have h1 := List.dropLast_append_getLast hne
  have hv : lam.getLast hne = v := by
    rw [List.getLast?_eq_some_getLast hne] at hlast; simpa using hlast
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hu
  refine ⟨ys, ?_⟩
  rw [← h1, hys, hv]; simp

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma firstPort_isSome {v : V} {lam : List V} (h : 2 ≤ lam.length) :
    ∃ p, firstPort σ v lam = some p := by
  have hne : lam.dropLast ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  obtain ⟨u, hu⟩ : ∃ u, lam.dropLast.getLast? = some u :=
    ⟨_, List.getLast?_eq_some_getLast hne⟩
  exact ⟨σ.slot v u, by simp [firstPort, hu]⟩

lemma sum_survPort {N : ℕ} (hN : 1 ≤ N) (v : V) :
    ∑ p, survPort σ N v p = survLen G d v (N + 1) := by
  unfold survPort survLen
  have h1 : ∀ p : Fin (d + 1), ∑ lam ∈ (liveSet G v).filter
      (fun lam => lam.length = N + 1 ∧ firstPort σ v lam = some p), liveWt d lam =
      ∑ lam ∈ (liveSet G v).filter (fun lam => lam.length = N + 1),
        if firstPort σ v lam = some p then liveWt d lam else 0 := by
    intro p
    rw [← Finset.sum_filter, Finset.filter_filter]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  have hlen : lam.length = N + 1 := (Finset.mem_filter.1 hlam).2
  obtain ⟨p₀, hp₀⟩ := firstPort_isSome σ (v := v) (lam := lam) (by omega)
  rw [hp₀]
  simp

lemma survPort_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (N : ℕ) (v : V)
    (p : Fin (d + 1)) : ((d : ℝ) + 1) * survPort σ N v p ≤ 1 := by
  unfold survPort
  set F := (liveSet G v).filter (fun lam => lam.length = N + 1 ∧ firstPort σ v lam = some p)
  rcases F.eq_empty_or_nonempty with h | ⟨l₀, hl₀⟩
  · rw [h, Finset.sum_empty, mul_zero]; norm_num
  · have hext : ∀ lam ∈ F, ∃ u, lam.dropLast.getLast? = some u ∧ σ.slot v u = p ∧
        IsLive G v lam := by
      intro lam hlam
      simp only [F, Finset.mem_filter, mem_liveSet, firstPort, Option.map_eq_some_iff] at hlam
      obtain ⟨hl, -, u, hu, hs⟩ := hlam
      exact ⟨u, hu, hs, hl⟩
    obtain ⟨u, hu, hs, hl₀'⟩ := hext l₀ hl₀
    have hsuf := suffix_of_dropLast_getLast hl₀'.1 hu
    have huv : IsLive G v [u, v] := live_of_suffix hl₀' hsuf (by simp)
    have hadj : G.Adj u v := (List.isChain_cons_cons.1 huv.2.2).1
    have hsub : F ⊆ (liveSet G v).filter (fun lam => [u, v] <:+ lam ∧ lam.length = N + 1) := by
      intro lam hlam
      obtain ⟨u', hu', hs', hl⟩ := hext lam hlam
      have hsuf' := suffix_of_dropLast_getLast hl.1 hu'
      have hadj' : G.Adj u' v :=
        (List.isChain_cons_cons.1 (live_of_suffix hl hsuf' (by simp)).2.2).1
      have : u' = u := σ.inj hadj'.symm hadj.symm (hs'.trans hs.symm)
      subst this
      simp only [F, Finset.mem_filter] at hlam ⊢
      exact ⟨hlam.1, hsuf', hlam.2.1⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => liveWt_nonneg d _)).trans (sum_ext_len_le hd hdeg v (N + 1) [u, v] huv)
    have hw : liveWt d [u, v] = ((d : ℝ) + 1)⁻¹ := by simp [liveWt]
    rw [hw] at h1
    calc ((d : ℝ) + 1) * ∑ lam ∈ F, liveWt d lam ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp

/-! ### The coupling -/

omit [Fintype V] [DecidableEq V] in
lemma liveWt_couple {d : ℕ} {τ l lam : List V} {N : ℕ} (hN : 1 ≤ N) (hτ : 1 ≤ τ.length)
    (hl : l.length = τ.length + N) (hlam : lam.length = N + 1) :
    liveWt d l = ((d : ℝ) + 1) * (liveWt d τ / (if τ.length ≤ 1 then (d : ℝ) + 1 else d)) *
      liveWt d lam := by
  rcases Nat.lt_or_ge τ.length 2 with h1 | h2
  · have h1' : τ.length = 1 := by omega
    have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    rw [if_pos (by omega)]
    have : liveWt d τ = 1 := by unfold liveWt; rw [if_pos (by omega)]
    rw [this]
    have hll : l.length = lam.length := by omega
    have : liveWt d l = liveWt d lam := by unfold liveWt; rw [hll]
    rw [this]; field_simp
  · rw [if_neg (by omega)]
    unfold liveWt
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, τ.length = m + 2 := ⟨τ.length - 2, by omega⟩
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [hl, hlam, hm, hM, show m + 2 + (M + 1) - 2 = m + M + 1 by omega,
      show m + 2 - 2 = m by omega, show M + 1 + 1 - 2 = M by omega, pow_add, pow_add, pow_one]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp
    · have : (d : ℝ) ≠ 0 := by positivity
      field_simp

/-- **Coupling** (green.tex: "any fresh failure by step `8r` also gives a failure by then when
earlier restrictions are retained"): for a display `τ` with head `v`,
`Σ_{p allowed at τ} Pr(depart τ via p)·Pr^{fresh}_{v,p}(fail within N) ≤
Pr(τ ⊑ P, P stops within N steps after τ)`. -/
lemma coupling_tau (hd : 1 ≤ d) {a v : V} {τ : List V} (hτ : IsLive G a τ)
    (hh : τ.head? = some v) {N : ℕ} (hN : 1 ≤ N) :
    ∑ p : Fin (d + 1), liveWt d τ * (if allowedPort σ τ p then 1 else 0) /
        (if τ.length ≤ 1 then (d : ℝ) + 1 else d) * (1 - ((d : ℝ) + 1) * survPort σ N v p) ≤
      liveWt d τ - ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l ∧ l.length = τ.length + N),
        liveWt d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hτne := live_ne_nil hτ
  have hτ1 : 1 ≤ τ.length := List.length_pos_iff.2 hτne
  set den : ℝ := if τ.length ≤ 1 then (d : ℝ) + 1 else d with hden
  have hden0 : 0 < den := by rw [hden]; split_ifs <;> positivity
  have hcount : ∑ p : Fin (d + 1), (if allowedPort σ τ p then (1 : ℝ) else 0) = den :=
    allowed_count σ hτne
  set m : ℝ := liveWt d τ / den with hm
  set X := (liveSet G a).filter (fun l => τ <:+ l ∧ l.length = τ.length + N) with hX
  set φ : List V → List V := fun l => l.take N ++ [v] with hφ
  -- structure of the extensions
  have hstruct : ∀ l ∈ X, l = l.take N ++ τ ∧ (l.take N) ≠ [] ∧ IsLive G a l := by
    intro l hl
    simp only [hX, Finset.mem_filter, mem_liveSet] at hl
    obtain ⟨hll, hs, hlen⟩ := hl
    have hdrop : l.drop N = τ := by
      rw [List.suffix_iff_eq_drop] at hs
      rw [hs]; congr 1; omega
    refine ⟨by have := List.take_append_drop N l; rw [hdrop] at this; exact this.symm, ?_, hll⟩
    intro h0
    have := congrArg List.length h0
    simp only [List.length_take, List.length_nil] at this
    omega
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ = v :: τ' := by
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hτne
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact ⟨t, by rw [hh]⟩
  have hφlive : ∀ l ∈ X, IsLive G v (φ l) ∧ (φ l).length = N + 1 ∧
      ∃ p, allowedPort σ τ p ∧ firstPort σ v (φ l) = some p := by
    intro l hl
    obtain ⟨hdec, hμ, hll⟩ := hstruct l hl
    have hlen : l.length = τ.length + N := (Finset.mem_filter.1 hl).2.2
    obtain ⟨μ, hμdef⟩ : ∃ μ, μ = l.take N := ⟨_, rfl⟩
    rw [← hμdef] at hdec hμ
    have hφl : φ l = μ ++ [v] := by simp only [hφ, hμdef]
    rw [hφl]
    have hl' : l = μ ++ v :: τ' := by rw [hdec, hτ']
    have hpre : (μ ++ [v]) <+: l := ⟨τ', by rw [hl']; simp⟩
    obtain ⟨u, hu⟩ : ∃ u, μ.getLast? = some u := ⟨_, List.getLast?_eq_some_getLast hμ⟩
    have hμlen : μ.length = N := by
      rw [hμdef, List.length_take]; omega
    refine ⟨⟨by simp, hll.2.1.sublist hpre.sublist, hll.2.2.infix hpre.isInfix⟩,
      by simp [hμlen], σ.slot v u, ?_, by simp [firstPort, hu]⟩
    -- the first new vertex is a fresh neighbour of `v`, so its port is allowed
    have hch := hll.2.2
    rw [hl', List.isChain_append] at hch
    have huv : G.Adj u v := hch.2.2 u hu v rfl
    have hnd := hll.2.1
    rw [hl', List.nodup_append] at hnd
    have huμ : u ∈ μ := List.mem_of_getLast? hu
    cases τ' with
    | nil => subst hτ'; trivial
    | cons w τ'' =>
      subst hτ'
      show σ.slot v u ≠ σ.slot v w
      intro he
      have hvw : G.Adj v w := (List.isChain_cons_cons.1 hτ.2.2).1
      have := σ.inj huv.symm hvw he
      subst this
      exact hnd.2.2 u huμ u (by simp) rfl
  have hinj : Set.InjOn φ (X : Set (List V)) := by
    intro l hl l' hl' he
    have h1 := (hstruct l hl).1
    have h2 := (hstruct l' hl').1
    have : l.take N = l'.take N := List.append_cancel_right he
    rw [h1, h2, this]
  have hwt : ∀ l ∈ X, liveWt d l = ((d : ℝ) + 1) * m * liveWt d (φ l) := by
    intro l hl
    exact liveWt_couple hN hτ1 (Finset.mem_filter.1 hl).2.2 (hφlive l hl).2.1
  have hext : ∑ l ∈ X, liveWt d l ≤
      ((d : ℝ) + 1) * m * ∑ p : Fin (d + 1), (if allowedPort σ τ p then 1 else 0) *
        survPort σ N v p := by
    rw [Finset.sum_congr rfl hwt, ← Finset.mul_sum, ← Finset.sum_image hinj]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by positivity) (div_nonneg (liveWt_nonneg d τ) hden0.le))
    have hsub : X.image φ ⊆ (Finset.univ.filter (fun p => allowedPort σ τ p)).biUnion
        (fun p => (liveSet G v).filter
          (fun lam => lam.length = N + 1 ∧ firstPort σ v lam = some p)) := by
      intro lam hlam
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hlam
      obtain ⟨hlive, hlen, p, hp, hfp⟩ := hφlive l hl
      exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩,
        Finset.mem_filter.2 ⟨(mem_liveSet G).2 hlive, hlen, hfp⟩⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => liveWt_nonneg d _).trans ?_
    refine (sum_biUnion_le_of_nonneg _ _ _ fun _ => liveWt_nonneg d _).trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by unfold survPort; split_ifs <;> simp
  have hL : ∑ p : Fin (d + 1), liveWt d τ * (if allowedPort σ τ p then 1 else 0) / den *
      (1 - ((d : ℝ) + 1) * survPort σ N v p) =
      liveWt d τ - ((d : ℝ) + 1) * m * ∑ p : Fin (d + 1),
        (if allowedPort σ τ p then 1 else 0) * survPort σ N v p := by
    have e1 : ∀ p : Fin (d + 1), liveWt d τ * (if allowedPort σ τ p then 1 else 0) / den *
        (1 - ((d : ℝ) + 1) * survPort σ N v p) =
        m * (if allowedPort σ τ p then 1 else 0) - ((d : ℝ) + 1) * m *
          ((if allowedPort σ τ p then 1 else 0) * survPort σ N v p) := by
      intro p; rw [hm]; ring
    rw [Finset.sum_congr rfl fun p _ => e1 p, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hcount, hm, div_mul_cancel₀ _ hden0.ne']
  rw [hL]
  linarith

/-! ### Launch times within `N` of the stopping time -/

/-- `Σ_{live τ} (π(τ) - Σ_{l ⊒ τ, |l| = |τ| + N} π(l)) ≤ N + 1`. -/
lemma sum_launch_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (N : ℕ) :
    ∑ τ ∈ liveSet G a, (liveWt d τ - ∑ l ∈ (liveSet G a).filter
      (fun l => τ <:+ l ∧ l.length = τ.length + N), liveWt d l) ≤ N + 1 := by
  have hswap : ∑ τ ∈ liveSet G a, ∑ l ∈ (liveSet G a).filter
      (fun l => τ <:+ l ∧ l.length = τ.length + N), liveWt d l =
      ∑ l ∈ liveSet G a, if N + 1 ≤ l.length then liveWt d l else 0 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hll := (mem_liveSet G).1 hl
    by_cases hN : N + 1 ≤ l.length
    · rw [if_pos hN]
      have hpt : ∀ τ ∈ liveSet G a, (if τ <:+ l ∧ l.length = τ.length + N then liveWt d l else 0)
          = if τ = l.drop N then liveWt d l else 0 := by
        intro τ _
        by_cases h : τ = l.drop N
        · subst h
          rw [if_pos ⟨List.drop_suffix _ _, by simp; omega⟩, if_pos rfl]
        · rw [if_neg h, if_neg]
          rintro ⟨hs, hlen⟩
          apply h
          rw [List.suffix_iff_eq_drop] at hs
          rw [hs]; congr 1; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
      have hdl : l.drop N ∈ liveSet G a := by
        rw [mem_liveSet]
        refine live_of_suffix hll (List.drop_suffix _ _) ?_
        intro h0; have := congrArg List.length h0; simp at this; omega
      rw [if_pos hdl]
    · rw [if_neg hN]
      refine Finset.sum_eq_zero fun τ hτ => if_neg ?_
      rintro ⟨-, hlen⟩
      have := List.length_pos_iff.2 (live_ne_nil ((mem_liveSet G).1 hτ))
      omega
  rw [Finset.sum_sub_distrib, hswap, ← Finset.sum_sub_distrib]
  have hpt : ∀ l ∈ liveSet G a, liveWt d l - (if N + 1 ≤ l.length then liveWt d l else 0) =
      if l.length ≤ N then liveWt d l else 0 := by
    intro l _
    by_cases h : l.length ≤ N
    · rw [if_neg (by omega), if_pos h, sub_zero]
    · rw [if_pos (by omega), if_neg h, sub_self]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.range (N + 1))
      (fun l hl => Finset.mem_range.2 (by have := (Finset.mem_filter.1 hl).2; omega))]
  calc ∑ n ∈ Finset.range (N + 1), ∑ l ∈ ((liveSet G a).filter (fun l => l.length ≤ N)).filter
        (fun l => l.length = n), liveWt d l
      ≤ ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) := Finset.sum_le_sum fun n _ => by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => liveWt_nonneg d _) (survLen_le_one hd hdeg a n)
        intro l hl; simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1.1, hl.2⟩
    _ = N + 1 := by simp

/-! ### Nonexceptional vertices -/

variable (a : V)

/-- Per vertex: if every port of `v` carries departures at least `h(v)/(2(d+1))`, then
`h(v) b_N(v) ≤ 2 Σ_{τ with head v} (π(τ) - Σ_{l ⊒ τ, |l| = |τ|+N} π(l))`. -/
lemma visit_fail_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {N : ℕ} (hN : 1 ≤ N) {v : V}
    (hv : ∀ p, visit G d a v / (2 * ((d : ℝ) + 1)) ≤ dvec σ a (v, p)) :
    visit G d a v * failProb G d N v ≤
      2 * ∑ τ ∈ (liveSet G a).filter (fun l => l.head? = some v),
        (liveWt d τ - ∑ l ∈ (liveSet G a).filter
          (fun l => τ <:+ l ∧ l.length = τ.length + N), liveWt d l) := by
  have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set f : Fin (d + 1) → ℝ := fun p => 1 - ((d : ℝ) + 1) * survPort σ N v p with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => by simp only [hf]; linarith [survPort_le σ hd hdeg N v p]
  have hsumf : ∑ p, f p = ((d : ℝ) + 1) * failProb G d N v := by
    simp only [hf, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_survPort σ hN, failProb_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h1 : visit G d a v * failProb G d N v =
      2 * ∑ p, visit G d a v / (2 * ((d : ℝ) + 1)) * f p := by
    rw [← Finset.mul_sum, hsumf]; field_simp
  have h2 : ∑ p, visit G d a v / (2 * ((d : ℝ) + 1)) * f p ≤ ∑ p, dvec σ a (v, p) * f p :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hv p) (hf0 p)
  have h3 : ∑ p, dvec σ a (v, p) * f p ≤ ∑ τ ∈ (liveSet G a).filter (fun l => l.head? = some v),
      (liveWt d τ - ∑ l ∈ (liveSet G a).filter
        (fun l => τ <:+ l ∧ l.length = τ.length + N), liveWt d l) := by
    simp only [dvec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun τ hτ => ?_
    simp only [Finset.mem_filter, mem_liveSet] at hτ
    exact coupling_tau σ hd hτ.1 hτ.2 hN
  rw [h1]
  linarith

/-- **Nonexceptional vertices** (green.tex: `Σ_v h(v) b_{8r}(v) ≤ 16r` "by counting launch times
within `8r` of `T`"): `Σ_{v nonexceptional} h(v) b_N(v) ≤ 2(N+1)`. -/
lemma sum_visit_fail_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {N : ℕ} (hN : 1 ≤ N)
    (P : V → Prop) [DecidablePred P]
    (hP : ∀ v, P v → ∀ p, visit G d a v / (2 * ((d : ℝ) + 1)) ≤ dvec σ a (v, p)) :
    ∑ v, (if P v then visit G d a v * failProb G d N v else 0) ≤ 2 * ((N : ℝ) + 1) := by
  set D : List V → ℝ := fun τ => liveWt d τ - ∑ l ∈ (liveSet G a).filter
    (fun l => τ <:+ l ∧ l.length = τ.length + N), liveWt d l with hD
  have hD0 : ∀ τ ∈ liveSet G a, 0 ≤ D τ := by
    intro τ hτ
    simp only [hD, sub_nonneg]
    exact sum_ext_len_le hd hdeg a _ τ ((mem_liveSet G).1 hτ)
  have hpt : ∀ v, (if P v then visit G d a v * failProb G d N v else 0) ≤
      2 * ∑ τ ∈ (liveSet G a).filter (fun l => l.head? = some v), D τ := by
    intro v
    split_ifs with h
    · exact visit_fail_le σ a hd hdeg hN (hP v h)
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun τ hτ =>
        hD0 τ (Finset.mem_filter.1 hτ).1)
  refine (Finset.sum_le_sum fun v _ => hpt v).trans ?_
  rw [← Finset.mul_sum, sum_head_fiber _ (fun l hl => live_ne_nil ((mem_liveSet G).1 hl))]
  exact mul_le_mul_of_nonneg_left (sum_launch_le hd hdeg a N) (by norm_num)

/-! ### Exceptional vertices -/

omit [DecidableRel G.Adj] in
lemma UUt_mulVec (f : V × Fin (d + 1) → ℝ) (q : V × Fin (d + 1)) :
    ((portU V d * (portU V d)ᵀ) *ᵥ f) q = (1 / ((d : ℝ) + 1)) * ∑ p', f (q.1, p') := by
  have hs : Real.sqrt ((d : ℝ) + 1) ^ 2 = d + 1 := Real.sq_sqrt (by positivity)
  have hUU : ∀ p : V × Fin (d + 1), (portU V d * (portU V d)ᵀ) q p =
      if q.1 = p.1 then 1 / ((d : ℝ) + 1) else 0 := by
    intro p
    simp only [Matrix.mul_apply, Matrix.transpose_apply, portU]
    rw [Finset.sum_eq_single q.1]
    · by_cases h : q.1 = p.1
      · simp only [h, if_true]; field_simp; rw [hs]
      · have h' : ¬ p.1 = q.1 := fun e => h e.symm
        simp [h, h']
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  simp only [Matrix.mulVec, dotProduct, hUU, ite_mul, zero_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · simp

/-- An exceptional port forces a large deviation from the port mean:
`h(v)² ≤ (2(d+1)/d)² Σ_p ((I - UUᵀ)g)(v,p)²`. -/
lemma exc_pointwise (hd : 1 ≤ d) {v : V} (hva : v ≠ a) {p : Fin (d + 1)}
    (hp : dvec σ a (v, p) < visit G d a v / (2 * ((d : ℝ) + 1))) :
    visit G d a v ^ 2 ≤ (2 * ((d : ℝ) + 1) / d) ^ 2 *
      ∑ p' : Fin (d + 1), ((gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) (v, p')) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hg : gvec σ a (v, p) = d * dvec σ a (v, p) := by
    rw [gvec_eq_dvec σ a hd]; simp [svec, hva]
  have hmean := gvec_port_sum_ge σ a hd v
  have hh0 := visit_nonneg G d a v
  set x := (gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) (v, p) with hx
  have hx' : x = gvec σ a (v, p) - (1 / ((d : ℝ) + 1)) * ∑ p', gvec σ a (v, p') := by
    rw [hx, Pi.sub_apply, UUt_mulVec]
  have hbound : (d : ℝ) * visit G d a v / (2 * ((d : ℝ) + 1)) ≤ -x := by
    rw [hx', hg]
    have h1 : (d : ℝ) * visit G d a v / ((d : ℝ) + 1) ≤
        (1 / ((d : ℝ) + 1)) * ∑ p', gvec σ a (v, p') := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left hmean (by positivity)
    have h2 : (d : ℝ) * dvec σ a (v, p) ≤ (d : ℝ) * (visit G d a v / (2 * ((d : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hp.le hd0.le
    have e : (d : ℝ) * visit G d a v / ((d : ℝ) + 1) =
        2 * ((d : ℝ) * visit G d a v / (2 * ((d : ℝ) + 1))) := by field_simp
    have e2 : (d : ℝ) * (visit G d a v / (2 * ((d : ℝ) + 1))) =
        (d : ℝ) * visit G d a v / (2 * ((d : ℝ) + 1)) := by ring
    linarith
  have hb0 : 0 ≤ (d : ℝ) * visit G d a v / (2 * ((d : ℝ) + 1)) := by positivity
  have hsq : visit G d a v ^ 2 ≤ (2 * ((d : ℝ) + 1) / d) ^ 2 * x ^ 2 := by
    have e : visit G d a v = (2 * ((d : ℝ) + 1) / d) *
        ((d : ℝ) * visit G d a v / (2 * ((d : ℝ) + 1))) := by field_simp
    rw [e, mul_pow, ← neg_sq x]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbound 2) (by positivity)
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.single_le_sum (f := fun p' : Fin (d + 1) =>
    ((gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) (v, p')) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

/-- **Exceptional vertices** (green.tex: "cost at most `C_d` … by the deviation from the port
mean in (portnorms)"). -/
lemma exc_sum_le (hd : 1 ≤ d) (P : V → Prop) [DecidablePred P]
    (hP : ∀ v, P v → v ≠ a ∧ ∃ p, dvec σ a (v, p) < visit G d a v / (2 * ((d : ℝ) + 1))) :
    ∑ v, (if P v then visit G d a v ^ 2 else 0) ≤ (2 * ((d : ℝ) + 1) / d) ^ 2 *
      ((gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) ⬝ᵥ
        (gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a)) := by
  have hpt : ∀ v, (if P v then visit G d a v ^ 2 else 0) ≤ (2 * ((d : ℝ) + 1) / d) ^ 2 *
      ∑ p' : Fin (d + 1), ((gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) (v, p')) ^ 2 := by
    intro v
    split_ifs with h
    · obtain ⟨hva, p, hp⟩ := hP v h
      exact exc_pointwise σ a hd hva hp
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (Finset.sum_le_sum fun v _ => hpt v).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, dotProduct, Fintype.sum_prod_type]
  simp only [sq]

/-! ### The class sum -/

lemma pow5_exp_le (k : ℕ) :
    ((2 : ℝ) ^ k) ^ 5 * Real.exp (1 - 2 ^ k) ≤ 720 * Real.exp 1 * (1 / 2 : ℝ) ^ k := by
  set x : ℝ := (2 : ℝ) ^ k with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hx0 : 0 < x := by linarith
  have h6 := Real.pow_div_factorial_le_exp x hx0.le 6
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at h6
  have hex : Real.exp (1 - x) = Real.exp 1 / Real.exp x := by
    rw [Real.exp_sub]
  have hpos := Real.exp_pos x
  have hhalf : (1 / 2 : ℝ) ^ k = 1 / x := by rw [hx, _root_.one_div_pow]
  rw [hex, hhalf]
  have he1 := Real.exp_pos 1
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 720)] at h6
  -- x^5 * (e / e^x) ≤ 720 e / x  ⟸  x^6 ≤ 720 e^x
  rw [mul_div_assoc', div_le_iff₀ hpos]
  have : 720 * Real.exp 1 * (1 / x) * Real.exp x = Real.exp 1 * (720 * Real.exp x) / x := by
    field_simp
  rw [this, le_div_iff₀ hx0]
  calc x ^ 5 * Real.exp 1 * x = Real.exp 1 * x ^ 6 := by ring
    _ ≤ Real.exp 1 * (720 * Real.exp x) := mul_le_mul_of_nonneg_left (by linarith) he1.le

lemma sum_pow5_exp_le (S : Finset ℕ) :
    ∑ k ∈ S, ((2 : ℝ) ^ k) ^ 5 * Real.exp (1 - 2 ^ k) ≤ 1440 * Real.exp 1 := by
  refine (Finset.sum_le_sum fun k _ => pow5_exp_le k).trans ?_
  rw [← Finset.mul_sum]
  have h := sum_pow_le_of_ge (x := 1 / 2) (by norm_num) (by norm_num) S 0
    (fun _ _ => Nat.zero_le _)
  have he := Real.exp_pos 1
  calc 720 * Real.exp 1 * ∑ k ∈ S, (1 / 2 : ℝ) ^ k ≤ 720 * Real.exp 1 * 2 := by
        refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity)
        norm_num
    _ = 1440 * Real.exp 1 := by ring

/-! ### Assembly -/

/-- **Lemma `lem:goodrows`, first part**, for a fixed slot labelling:
`Σ_{v not good} h(v)² ≤ 1 + (2(d+1)/d)² ‖(I - UUᵀ)g‖² + 18·1440 e D₀⁵`. -/
theorem bad_sum_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (D₀ : ℕ) (hD₀ : 1 ≤ D₀)
    (good : V → Prop) [DecidablePred good]
    (hgood : ∀ v, good v ↔ isGood G d D₀ (scaleIdx (visit G d a v)) v) :
    ∑ v, (if good v then 0 else visit G d a v ^ 2) ≤
      1 + (2 * ((d : ℝ) + 1) / d) ^ 2 *
        ((gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) ⬝ᵥ
          (gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a)) +
      18 * (D₀ : ℝ) ^ 5 * (1440 * Real.exp 1) := by
  classical
  have hd1 : 1 ≤ d := by omega
  set h := visit G d a with hh
  set kf : V → ℕ := fun v => scaleIdx (h v) with hkf
  set E : V → Prop := fun v => v ≠ a ∧ ∃ p, dvec σ a (v, p) < h v / (2 * ((d : ℝ) + 1)) with hE
  set OK : V → Prop := fun v => ∀ p, h v / (2 * ((d : ℝ) + 1)) ≤ dvec σ a (v, p) with hOK
  set F : V → ℝ := fun v => if OK v then Real.exp (1 - 2 ^ kf v) * ((rr D₀ (kf v) : ℕ) : ℝ) ^ 4 *
    (h v * failProb G d (8 * rr D₀ (kf v)) v) else 0 with hF
  have hpt : ∀ v, (if good v then 0 else h v ^ 2) ≤
      (if v = a then 1 else 0) + (if E v then h v ^ 2 else 0) + F v := by
    intro v
    have hF0 : 0 ≤ F v := by
      simp only [hF]; split_ifs
      · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
          (mul_nonneg (visit_nonneg G d a v) (failProb_nonneg hd1 hdeg _ v))
      · exact le_rfl
    have hE0 : 0 ≤ (if E v then h v ^ 2 else 0) := by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    by_cases hva : v = a
    · subst hva
      rw [if_pos rfl]
      have : (if good v then 0 else h v ^ 2) ≤ 1 := by
        split_ifs
        · norm_num
        · simp [hh, visit_self]
      linarith
    · rw [if_neg hva, zero_add]
      by_cases hEv : E v
      · rw [if_pos hEv]
        have : (if good v then 0 else h v ^ 2) ≤ h v ^ 2 := by
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl
        linarith
      · have hOKv : OK v := by
          intro p
          by_contra hlt
          exact hEv ⟨hva, p, lt_of_not_ge hlt⟩
        rw [if_neg hEv, zero_add]
        by_cases hg : good v
        · rw [if_pos hg]; exact hF0
        · rw [if_neg hg]
          simp only [hF, if_pos hOKv]
          have hng := (not_congr (hgood v)).1 hg
          unfold isGood at hng
          push Not at hng
          set r : ℝ := ((rr D₀ (kf v) : ℕ) : ℝ) with hr
          have hr1 : (1 : ℝ) ≤ r := by
            simp only [hr, rr]; push_cast
            exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD₀)
              (one_le_pow₀ (by norm_num))
          have hr0 : 0 < r := by linarith
          have hb : 1 ≤ r ^ 4 * failProb G d (8 * rr D₀ (kf v)) v := by
            have := mul_lt_mul_of_pos_left hng (pow_pos hr0 4)
            rw [← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow] at this
            exact this.le
          have hcls := (visit_class_bounds a hd1 hdeg v).2
          have hv0 := visit_nonneg G d a v
          calc h v ^ 2 = h v * h v := sq _
            _ ≤ Real.exp (1 - 2 ^ kf v) * h v := mul_le_mul_of_nonneg_right hcls hv0
            _ ≤ Real.exp (1 - 2 ^ kf v) * h v * (r ^ 4 * failProb G d (8 * rr D₀ (kf v)) v) :=
                le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le hv0) hb
            _ = _ := by ring
  have hsum1 : ∑ v, (if v = a then (1 : ℝ) else 0) = 1 := by simp
  have hsum2 := exc_sum_le σ a hd1 E (fun v hv => hv)
  have hsum3 : ∑ v, F v ≤ 18 * (D₀ : ℝ) ^ 5 * (1440 * Real.exp 1) := by
    set S := (Finset.univ : Finset V).image kf
    rw [← Finset.sum_fiberwise_of_maps_to (g := kf) (t := S)
      (fun v _ => Finset.mem_image_of_mem kf (Finset.mem_univ v))]
    have hfib : ∀ k ∈ S, ∑ v ∈ Finset.univ.filter (fun v => kf v = k), F v ≤
        18 * (D₀ : ℝ) ^ 5 * (((2 : ℝ) ^ k) ^ 5 * Real.exp (1 - 2 ^ k)) := by
      intro k _
      set r : ℝ := ((rr D₀ k : ℕ) : ℝ) with hr
      have hr1 : (1 : ℝ) ≤ r := by
        simp only [hr, rr]; push_cast
        exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD₀) (one_le_pow₀ (by norm_num))
      have hrk : r = (D₀ : ℝ) * 2 ^ k := by simp only [hr, rr]; push_cast; ring
      have hN : 1 ≤ 8 * rr D₀ k := by
        have : 1 ≤ rr D₀ k := by simp only [rr]; exact Nat.mul_le_mul hD₀ Nat.one_le_two_pow
        omega
      have hcoup := sum_visit_fail_le σ a hd1 hdeg hN OK (fun v hv => hv)
      have e : ∀ v ∈ Finset.univ.filter (fun v => kf v = k), F v =
          Real.exp (1 - 2 ^ k) * r ^ 4 *
            (if OK v then h v * failProb G d (8 * rr D₀ k) v else 0) := by
        intro v hv
        have hkv : kf v = k := (Finset.mem_filter.1 hv).2
        simp only [hF, hkv, hr]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have hsub : ∑ v ∈ Finset.univ.filter (fun v => kf v = k),
          (if OK v then h v * failProb G d (8 * rr D₀ k) v else 0) ≤
          ∑ v, (if OK v then h v * failProb G d (8 * rr D₀ k) v else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => by
          split_ifs
          · exact mul_nonneg (visit_nonneg G d a v) (failProb_nonneg hd1 hdeg _ v)
          · exact le_rfl
      have hcoup' : ∑ v, (if OK v then h v * failProb G d (8 * rr D₀ k) v else 0) ≤ 18 * r := by
        refine hcoup.trans ?_
        push_cast
        rw [← hr]; linarith
      have hA : 0 ≤ Real.exp (1 - 2 ^ k) * r ^ 4 := by positivity
      calc Real.exp (1 - 2 ^ k) * r ^ 4 * ∑ v ∈ Finset.univ.filter (fun v => kf v = k),
            (if OK v then h v * failProb G d (8 * rr D₀ k) v else 0)
          ≤ Real.exp (1 - 2 ^ k) * r ^ 4 * (18 * r) :=
            mul_le_mul_of_nonneg_left (hsub.trans hcoup') hA
        _ = 18 * (D₀ : ℝ) ^ 5 * (((2 : ℝ) ^ k) ^ 5 * Real.exp (1 - 2 ^ k)) := by
            rw [hrk]; ring
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pow5_exp_le S) (by positivity)
  calc ∑ v, (if good v then 0 else h v ^ 2)
      ≤ ∑ v, ((if v = a then 1 else 0) + (if E v then h v ^ 2 else 0) + F v) :=
        Finset.sum_le_sum fun v _ => hpt v
    _ = ∑ v, (if v = a then (1 : ℝ) else 0) + ∑ v, (if E v then h v ^ 2 else 0) + ∑ v, F v := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := by rw [hsum1]; linarith

end Walks
end CritFPTAS
