import CriticalCounting.Walks.Prop31.Away.ProbeGreen

/-!
# Away/ProbeBound: the probe bound (B4.3.2, eq:markers)

Lane L14 (paper §9.3, blueprint B4.3.2, review R-B4b). Paper (§9.3):

> Otherwise probe the two real recursions from `y` for `R_0` steps. No operator estimate is needed
> along a probe. On the diagonal event `Π = 1`, failure has combined mass at least `4λ_0` by
> (eq:neutral). Probes reaching `v` at or before first failure cost at most `τ_0` per recursion by
> the stopping rule. On either recursion the remaining first failures have mass at most a constant
> times `K(y,D) + K(y,A_χ) + Σ_z K(y,z) J_z + r_s(γ) + q_p(y)`.                   (eq:markers)

## Main result
**`probe_le`**: for the true descent from a directed probe root `⟨S, y, ι⟩` (predecessor `pr ∉ S`)
in the current vertex set `S_* ⊇ S`, with continuation state `y :: pr :: r ∈ SP(G[S_*])` whose
entries after `y` are deleted, and every deleted vertex of `S_*` equal to `v`, a plain deletion,
an outer pivot (`Pp ⊆ S_*`, deleted, `v ∉ Pp`) or a neighbour of one, or a continuation pivot or a
neighbour of one (`hDel`), and every `T ⊇ S ∪ {v}`:
`fail ⟨S,y,ι⟩ R ≤ G_{T,≤R}(y,v) + (d+1) r(y::pr::r, R+1) + (d+1) q_p(y) + Σ_{z∈Plain} G_{≤R}(y,z)`
(`Kle`, `Geom.hz`, `qp` with window `R + 1`). This is (eq:markers) with `C_d = d + 1`; the first term
is the source-test term (`< τ_0` at a node that is not source-stopped, `T = V_s`).

`erUp_cover`: the erasures of a word are its pivots and their neighbours (used to verify `hDel`
for the outer prefix `E_p` and the continuation `C_{<s}`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

lemma sum_shift1_le (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (R : ℕ) :
    ∑ t ∈ range R, f (t + 1) ≤ ∑ j ∈ range (R + 1), f j := by
  rw [sum_range_succ']; linarith [hf 0]

lemma sum_shift2_le (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (R : ℕ) :
    ∑ t ∈ range R, f (t + 2) ≤ ∑ j ∈ range (R + 2), f j := by
  rw [sum_range_succ', sum_range_succ']; linarith [hf 0, hf 1]

variable (P : PortNumbering G d)

/-- The erasures of a word are its pivots and their neighbours. -/
lemma erUp_cover {β : Option (Dart V d)} {ℓ : ℕ} {w : Word d ℓ} {s : ℕ} {z : V}
    (hz : z ∈ erUp P β w s) :
    ∃ i < s, ∃ b : Dart V d, drt P β w i = some b ∧ (z = b.1 ∨ G.Adj b.1 z) := by
  obtain ⟨i, his, hi⟩ := (mem_erUp P).1 hz
  unfold stepEr at hi
  split_ifs at hi with hil
  · rcases hb : drt P β w i with _ | b
    · rw [hb] at hi; simp [erO] at hi
    · rw [hb] at hi
      refine ⟨i, his, b, hb, ?_⟩
      rcases (mem_er P).1 hi with h | ⟨k', -, hk'⟩
      · exact Or.inl h
      · exact Or.inr ((P.adj_iff _ _).2 ⟨_, hk'⟩)
  · simp at hi

section Main

variable {S Sst : Finset V} {y pr : V} {ι : Fin (d + 1)} {r : List V} {Plain Pp : Finset V}
  {v : V}

/-- The first-failure indicator is dominated by the class indicators. -/
lemma dead_ind_le (hinj : PortInj P) (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S)
    (hDel : ∀ z ∈ Sst, z ∉ S → z = v ∨ z ∈ Plain ∨ z ∈ Pp ∨ (∃ c ∈ Pp, G.Adj z c) ∨
      z ∈ pr :: r ∨ ∃ c ∈ pr :: r, G.Adj z c)
    {t : ℕ} (w : Word d t) (k : Fin d) {x : ℝ} (hx : 0 ≤ x) :
    (if Dead P ⟨S, y, ι⟩ t w k then x else 0) ≤
      (if C1 P S Sst y pr ι (y :: pr :: r) t w k then x else 0) +
      (if C2 P S Sst y pr ι (y :: pr :: r) t w k then x else 0) +
      (if C3 P S y ι v t w k then x else 0) +
      ∑ z ∈ Plain, (if C4 P S Sst y pr ι (y :: pr :: r) z t w k then x else 0) +
      (if C5 P S y ι Pp t w k then x else 0) +
      (if C6 P S Sst y pr ι (y :: pr :: r) Pp v t w k then x else 0) := by
  have h0 : ∀ (p : Prop) [Decidable p], 0 ≤ (if p then x else 0) := fun p _ => by
    split_ifs <;> [exact hx; exact le_rfl]
  have h4 : 0 ≤ ∑ z ∈ Plain, (if C4 P S Sst y pr ι (y :: pr :: r) z t w k then x else 0) :=
    sum_nonneg fun z _ => h0 _
  by_cases hD : Dead P ⟨S, y, ι⟩ t w k
  · rw [if_pos hD]
    have := h0 (C1 P S Sst y pr ι (y :: pr :: r) t w k)
    have := h0 (C2 P S Sst y pr ι (y :: pr :: r) t w k)
    have := h0 (C3 P S y ι v t w k)
    have := h0 (C5 P S y ι Pp t w k)
    have := h0 (C6 P S Sst y pr ι (y :: pr :: r) Pp v t w k)
    rcases dead_cases P hinj hy hpr hprS hDel hD with h | h | h | ⟨z, hz, h⟩ | h | h
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · have : x ≤ ∑ z ∈ Plain, (if C4 P S Sst y pr ι (y :: pr :: r) z t w k then x else 0) := by
        refine le_trans (le_of_eq (if_pos h).symm) (single_le_sum (f := fun z =>
          if C4 P S Sst y pr ι (y :: pr :: r) z t w k then x else 0) (fun z _ => h0 _) hz)
      linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
  · rw [if_neg hD]
    have := h0 (C1 P S Sst y pr ι (y :: pr :: r) t w k)
    have := h0 (C2 P S Sst y pr ι (y :: pr :: r) t w k)
    have := h0 (C3 P S y ι v t w k)
    have := h0 (C5 P S y ι Pp t w k)
    have := h0 (C6 P S Sst y pr ι (y :: pr :: r) Pp v t w k)
    linarith

/-- **The probe bound when `v` is deleted from the probe** (B4.3.2). -/
theorem probe_le_of_not_mem (hd : 1 ≤ d) (hdeg : ∀ x, G.degree x ≤ d + 1) (hinj : PortInj P)
    (hSS : S ⊆ Sst) (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S)
    (hg : y :: pr :: r ∈ SP (Geom.onSet G Sst)) (hgS : ∀ z ∈ pr :: r, z ∉ S)
    (hDel : ∀ z ∈ Sst, z ∉ S → z = v ∨ z ∈ Plain ∨ z ∈ Pp ∨ (∃ c ∈ Pp, G.Adj z c) ∨
      z ∈ pr :: r ∨ ∃ c ∈ pr :: r, G.Adj z c)
    (hPp : Pp ⊆ Sst) (hPpS : ∀ z ∈ Pp, z ∉ S) (hvPp : v ∉ Pp) (hvS : v ∉ S)
    {T : Finset V} (hST : S ⊆ T) (hvT : v ∈ T) (R : ℕ) :
    fail P ⟨S, y, ι⟩ R ≤ Kle (Geom.onSet G T) d R y v +
      (d + 1) * hz (Geom.onSet G Sst) d (y :: pr :: r) (R + 1) +
      (d + 1) * qp (Geom.onSet G Sst) d Pp v (R + 1) y +
      ∑ z ∈ Plain, Kle (Geom.onSet G Sst) d R y z := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdegH := Geom.onSet_degree (G := G) hdeg Sst
  set g := y :: pr :: r
  set x : ℕ → ℝ := fun t => ((d : ℝ)⁻¹) ^ (t + 1)
  rw [fail_eq P hd0]
  -- per depth
  have hstep : ∀ t ∈ range R, ∑ w : Word d t, ∑ k : Fin d,
      (if Dead P ⟨S, y, ι⟩ t w k then x t else 0) ≤
      (∑ w : Word d t, ∑ k : Fin d, (if C1 P S Sst y pr ι g t w k then x t else 0)) +
      (∑ w : Word d t, ∑ k : Fin d, (if C2 P S Sst y pr ι g t w k then x t else 0)) +
      greenJ (Geom.onSet G T) d (t + 1) y v +
      ∑ z ∈ Plain, greenJ (Geom.onSet G Sst) d (t + 1) y z +
      qpJ (Geom.onSet G Sst) d Pp v (t + 1) y +
      d * qpJ (Geom.onSet G Sst) d Pp v (t + 2) y := by
    intro t _
    have hx : 0 ≤ x t := by positivity
    have h1 := sum_le_sum fun w (_ : w ∈ (univ : Finset (Word d t))) => sum_le_sum
      fun k (_ : k ∈ (univ : Finset (Fin d))) =>
        dead_ind_le (r := r) (Sst := Sst) (Plain := Plain) (Pp := Pp) (v := v) P hinj hy hpr
          hprS hDel w k hx
    simp only [sum_add_distrib] at h1
    have h3 := sum_C3_le P hinj hy hpr hprS hST hvT hvS t
    have h4 : ∑ w : Word d t, ∑ k : Fin d, ∑ z ∈ Plain,
        (if C4 P S Sst y pr ι g z t w k then x t else 0) ≤
        ∑ z ∈ Plain, greenJ (Geom.onSet G Sst) d (t + 1) y z := by
      rw [sum_congr rfl fun w _ => sum_comm, sum_comm]
      exact sum_le_sum fun z _ => sum_C4_le (r := r) P hinj hSS hy hpr hprS z t
    have h5 := sum_C5_le P hinj hSS hy hpr hprS hPp hPpS hvPp hvS t
    have h6 := sum_C6_le (r := r) P hinj hSS hy hpr hprS hPp hPpS hvPp hvS hd t
    linarith
  refine (sum_le_sum hstep).trans ?_
  simp only [sum_add_distrib]
  have hC1 := (sum_C1_le P hd hdeg hinj hSS hy hpr hprS hg hgS R).trans
    (hz_le_succ hd hdegH hg (by simp [g]) R)
  have hC2 := sum_C2_le P hd hdeg hinj hSS hy hpr hprS hg hgS R
  have hC3 : ∑ t ∈ range R, greenJ (Geom.onSet G T) d (t + 1) y v ≤
      Kle (Geom.onSet G T) d R y v :=
    sum_shift1_le (fun j => greenJ (Geom.onSet G T) d j y v) (fun j => greenJ_nonneg _ _ _) R
  have hC4 : ∑ t ∈ range R, ∑ z ∈ Plain, greenJ (Geom.onSet G Sst) d (t + 1) y z ≤
      ∑ z ∈ Plain, Kle (Geom.onSet G Sst) d R y z := by
    rw [sum_comm]
    exact sum_le_sum fun z _ => sum_shift1_le (fun j => greenJ (Geom.onSet G Sst) d j y z)
      (fun j => greenJ_nonneg _ _ _) R
  have hC5 : ∑ t ∈ range R, qpJ (Geom.onSet G Sst) d Pp v (t + 1) y ≤
      qp (Geom.onSet G Sst) d Pp v (R + 1) y :=
    (sum_shift1_le (fun j => qpJ (Geom.onSet G Sst) d Pp v j y)
      (fun j => qpJ_nonneg _ _ _ _ _) R).trans
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
        fun j _ _ => qpJ_nonneg _ _ _ _ _)
  have hC6 : ∑ t ∈ range R, (d : ℝ) * qpJ (Geom.onSet G Sst) d Pp v (t + 2) y ≤
      d * qp (Geom.onSet G Sst) d Pp v (R + 1) y := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_shift2_le (fun j => qpJ (Geom.onSet G Sst) d Pp v j y)
      (fun j => qpJ_nonneg _ _ _ _ _) R) hdR.le
  have hq := qp_nonneg (d := d) (Geom.onSet G Sst) Pp v (R + 1) y
  have hh := hz_nonneg hd hdegH hg (R + 1)
  nlinarith

/-- **The probe bound** (B4.3.2, eq:markers), for either recursion: `T ⊇ S ∪ {v}`. -/
theorem probe_le (hd : 1 ≤ d) (hdeg : ∀ x, G.degree x ≤ d + 1) (hinj : PortInj P)
    (hSS : S ⊆ Sst) (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S)
    (hg : y :: pr :: r ∈ SP (Geom.onSet G Sst)) (hgS : ∀ z ∈ pr :: r, z ∉ S)
    (hDel : ∀ z ∈ Sst, z ∉ S → z = v ∨ z ∈ Plain ∨ z ∈ Pp ∨ (∃ c ∈ Pp, G.Adj z c) ∨
      z ∈ pr :: r ∨ ∃ c ∈ pr :: r, G.Adj z c)
    (hPp : Pp ⊆ Sst) (hPpS : ∀ z ∈ Pp, z ∉ S) (hvPp : v ∉ Pp)
    {T : Finset V} (hST : S ⊆ T) (hvT : v ∈ T) (R : ℕ) :
    fail P ⟨S, y, ι⟩ R ≤ Kle (Geom.onSet G T) d R y v +
      (d + 1) * hz (Geom.onSet G Sst) d (y :: pr :: r) (R + 1) +
      (d + 1) * qp (Geom.onSet G Sst) d Pp v (R + 1) y +
      ∑ z ∈ Plain, Kle (Geom.onSet G Sst) d R y z := by
  have hdegH := Geom.onSet_degree (G := G) hdeg Sst
  have hrest : 0 ≤ (d + 1 : ℝ) * hz (Geom.onSet G Sst) d (y :: pr :: r) (R + 1) +
      (d + 1) * qp (Geom.onSet G Sst) d Pp v (R + 1) y +
      ∑ z ∈ Plain, Kle (Geom.onSet G Sst) d R y z := by
    have := hz_nonneg hd hdegH hg (R + 1)
    have := qp_nonneg (d := d) (Geom.onSet G Sst) Pp v (R + 1) y
    have := sum_nonneg fun z (_ : z ∈ Plain) => Kle_nonneg (d := d) (Geom.onSet G Sst) R y z
    positivity
  by_cases hyv : y = v
  · subst hyv
    have h1 := fail_le_one P ⟨S, y, ι⟩ R
    have h2 := one_le_Kle (d := d) (Geom.onSet G T) R y
    linarith
  have hS' : S.erase v ⊆ S := erase_subset v S
  refine (fail_anti P hS' y ι R).trans ?_
  refine probe_le_of_not_mem P hd hdeg hinj (hS'.trans hSS) (mem_erase.2 ⟨hyv, hy⟩) hpr
    (fun h => hprS (mem_of_mem_erase h)) hg (fun z hz h => hgS z hz (mem_of_mem_erase h))
    (fun z hz hzS => ?_) hPp (fun z hz h => hPpS z hz (mem_of_mem_erase h)) hvPp
    (fun h => (mem_erase.1 h).1 rfl) ((hS'.trans hST)) hvT R
  by_cases hzv : z = v
  · exact Or.inl hzv
  · exact hDel z hz (fun h => hzS (mem_erase.2 ⟨hzv, h⟩))

end Main

end CriticalCounting.Walks.Prop31.Away
