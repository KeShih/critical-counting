import CritFPTAS.SCSparseDefsPlan

/-!
# SPARSE-CORE node [FW-COND] `fw_cond` (PROVED)

`FwCondStmt d` (frozen, `SCSparseDefs.lean:517`; sparse.md:15–17 "Given the spins `ω` on `D`, denote the
remaining graph by `J`, deleting zero activities and all forced sites. … Define
`F_ω(y)=π[∏_{i∈Y}ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i) | ω]`."): for every `ω ⊆ D`,
`Σ_{I indep., I∩D=ω} ∏_{v∈I} act_v ∏_{i∈Y'} ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i) = F_ω(y) · Σ_{I indep., I∩D=ω} ∏_{v∈I} act_v`.

Proof (pattern of SC-ARMS [PIN-J], `SCArms.pin_J_proof`, `SCArmsN_pin_J.lean`: `sum_subset` + `sum_image`):
* `fw_cond_key` — the pinning decomposition: if `ω ⊆ D` is independent, the independent sets `I` of `H` with
  `I ∩ D = ω` and nonzero weight are exactly `ω ∪ K'` with `K'` independent in `J = jSet H act D ω`, so
  `Σ_{I∩D=ω} w(I) f(I) = w(ω) Σ_{K'⊆J} w(K') f(K')` whenever `f(ω ∪ K') = f(K')`;
* the test factor `∏_{i∈Y'} ℓ_{y_i}/ℓ_{u_i}` does not see `ω` because `Y'` avoids `D` (`FarFromD`, first half);
* `fNum(u) = Z_J ≥ 1` since `ℓ_{u_i}(σ) ≠ 0` at both spins for `u_i ∈ [0,1)`, `d ≥ 2` (adapted from
  `fw_cl_one`, `SCSparseN_fw_aff.lean`);
* if `ω` is not independent, no independent `I` has `I ∩ D = ω` and both sides vanish (if `ω` carries a zero
  activity, the decomposition gives `0 = F_ω(y) · 0` directly).
Imports only the statement module `SCSparseDefsPlan` (it has no open proofs).
-/

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SCArms SCClock

section

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The pinning decomposition** (adapted from the `key` step of `SCArms.pin_J_proof`, with `I ∩ D`
replaced by an arbitrary independent `ω ⊆ D` and complex test functions). -/
theorem fw_cond_key (act : V → ℝ) (D ω : Finset V) (hωi : IsIndep H ω) (hωD : ω ⊆ D)
    (f : Finset V → ℂ) (hf : ∀ K' ∈ indepSets H (jSet H act D ω), f (ω ∪ K') = f K') :
    ∑ K ∈ indepSets H univ, (if K ∩ D = ω then ((∏ x ∈ K, act x : ℝ) : ℂ) * f K else 0) =
      ((∏ x ∈ ω, act x : ℝ) : ℂ) *
        ∑ K' ∈ indepSets H (jSet H act D ω), ((∏ x ∈ K', act x : ℝ) : ℂ) * f K' := by
  rw [← sum_filter]
  have hJD : ∀ y ∈ jSet H act D ω, y ∉ D := fun y hy => (mem_filter.1 hy).2.1
  have hJadj : ∀ y ∈ jSet H act D ω, ∀ z ∈ D, z ∈ ω → ¬ H.Adj y z :=
    fun y hy => (mem_filter.1 hy).2.2.2
  have hdisj : ∀ K' ∈ indepSets H (jSet H act D ω), Disjoint ω K' := by
    intro K' hK'
    rw [disjoint_left]
    intro x hx hxK
    exact hJD x ((mem_indepSets.1 hK').1 hxK) (hωD hx)
  have hsub : (indepSets H (jSet H act D ω)).image (fun K' => ω ∪ K') ⊆
      (indepSets H univ).filter (fun K => K ∩ D = ω) := by
    intro K hK
    obtain ⟨K', hK', rfl⟩ := mem_image.1 hK
    have hK'J := (mem_indepSets.1 hK').1
    have hK'i := (mem_indepSets.1 hK').2
    refine mem_filter.2 ⟨mem_indepSets.2 ⟨subset_univ _, ?_⟩, ?_⟩
    · intro x hx y hy
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hωi x hx y hy
      · exact fun h => hJadj y (hK'J hy) x (hωD hx) hx h.symm
      · exact hJadj x (hK'J hx) y (hωD hy) hy
      · exact hK'i x hx y hy
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxD⟩
        · exact hx
        · exact absurd hxD (hJD x (hK'J hx))
      · intro hx
        exact ⟨Or.inl hx, hωD hx⟩
  have hzero : ∀ K ∈ (indepSets H univ).filter (fun K => K ∩ D = ω),
      K ∉ (indepSets H (jSet H act D ω)).image (fun K' => ω ∪ K') →
        ((∏ x ∈ K, act x : ℝ) : ℂ) * f K = 0 := by
    intro K hK hKn
    obtain ⟨hKi, hKD⟩ := mem_filter.1 hK
    have hKind := (mem_indepSets.1 hKi).2
    by_contra hne
    have hprod : ∏ x ∈ K, act x ≠ 0 := fun h => hne (by rw [h, Complex.ofReal_zero, zero_mul])
    apply hKn
    refine mem_image.2 ⟨K \ D, mem_indepSets.2 ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨hyK, hyD⟩ := mem_sdiff.1 hy
      refine mem_filter.2 ⟨mem_univ _, hyD, fun h0 => hprod (prod_eq_zero hyK h0), ?_⟩
      intro z hzD hzω hadj
      have hzK : z ∈ K := by
        rw [← hKD] at hzω
        exact (mem_inter.1 hzω).1
      exact hKind y hyK z hzK hadj
    · intro x hx y hy
      exact hKind x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1
    · show ω ∪ K \ D = K
      rw [← hKD, union_comm]
      exact sdiff_union_inter K D
  rw [← sum_subset hsub hzero, sum_image]
  · rw [mul_sum]
    refine sum_congr rfl fun K' hK' => ?_
    rw [prod_union (hdisj K' hK'), hf K' hK']
    push_cast
    ring
  · intro K₁ h₁ K₂ h₂ heq
    have e₁ := union_sdiff_cancel_left (hdisj K₁ h₁)
    have e₂ := union_sdiff_cancel_left (hdisj K₂ h₂)
    simp only at heq
    rw [← e₁, ← e₂, heq]

/-- `ℓ_{u}(σ) ≠ 0` at both spins for `u ∈ [0,1)`, `d ≥ 2` (adapted from the `hne` step of `fw_cl_one`,
`SCSparseN_fw_aff.lean`). -/
theorem fw_cond_ell_ne {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (b : Bool) :
    ellC d (x : ℂ) b ≠ 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold ellC xSpin
  cases b
  · -- vacant: `1 + x/(d−1) ≥ 1`
    have hpos : (0 : ℝ) < 1 + x * (1 / ((d : ℝ) - 1)) := by
      have : 0 ≤ x * (1 / ((d : ℝ) - 1)) := mul_nonneg hx0 (by positivity)
      linarith
    intro h
    have h' : ((1 + x * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢; simpa using h
    exact hpos.ne' (Complex.ofReal_eq_zero.1 h')
  · -- occupied: `1 − x ≠ 0`
    have hpos : (0 : ℝ) < 1 - x := by linarith
    intro h
    have h' : ((1 - x : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢; simpa [sub_eq_add_neg] using h
    exact hpos.ne' (Complex.ofReal_eq_zero.1 h')

end

/-- **[FW-COND] proved** (the frozen type `FwCondStmt d`; sparse.md:15–17). -/
theorem fw_cond_proof {d : ℕ} (hd : 2 ≤ d) : FwCondStmt d := by
  intro V _ _ H _ X u Y' D hact _ hu hfar ω hωD y
  by_cases hωi : IsIndep H ω
  · have hY'D : ∀ i ∈ Y', i ∉ D := fun i hi hiD => (hfar i hi i hiD).1 rfl
    -- the left side: pinning decomposition with the test factor
    have hL := fw_cond_key H (extAct d X u) D ω hωi hωD
      (fun K => ∏ i ∈ Y', ellC d (y i) (decide (i ∈ K)) / ellC d (u i : ℂ) (decide (i ∈ K)))
      (by
        intro K' _
        refine prod_congr rfl fun i hi => ?_
        have hiff : (i ∈ ω ∪ K') ↔ i ∈ K' := by
          simp only [mem_union]
          exact ⟨fun h => h.resolve_left (fun h' => hY'D i hi (hωD h')), Or.inr⟩
        simp only [hiff])
    -- the right side: pinning decomposition with `f = 1`
    have hR := fw_cond_key H (extAct d X u) D ω hωi hωD (fun _ => 1) (fun _ _ => rfl)
    have hcast : ((∑ I ∈ indepSets H univ,
        (if I ∩ D = ω then ∏ v ∈ I, extAct d X u v else 0) : ℝ) : ℂ) =
        ∑ I ∈ indepSets H univ,
          (if I ∩ D = ω then ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) * (fun _ => (1 : ℂ)) I else 0) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun I _ => ?_
      split_ifs <;> simp
    rw [hL, hcast, hR]
    -- `fNum(u) = Z_J ≠ 0`
    have hnum : fNum H X d u Y' D ω (cl u) =
        ((∑ K' ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ x ∈ K', extAct d X u x : ℝ) : ℂ) := by
      unfold fNum
      push_cast
      refine sum_congr rfl fun I _ => ?_
      have h1 : ∏ k ∈ Y', ellC d (cl u k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)) = 1 :=
        prod_eq_one fun k hk => by
          simpa [cl] using div_self (fw_cond_ell_ne hd (hu k hk).1 (hu k hk).2 (decide (k ∈ I)))
      rw [h1, mul_one]
    have hZr : (1 : ℝ) ≤ ∑ K' ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ x ∈ K', extAct d X u x := by
      have := single_le_sum (f := fun I => ∏ v ∈ I, extAct d X u v)
        (s := indepSets H (jSet H (extAct d X u) D ω))
        (fun I _ => prod_nonneg fun v _ => hact v)
        (empty_mem_indepSets (G := H) (jSet H (extAct d X u) D ω))
      simpa using this
    have hZ : ((∑ K' ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ x ∈ K', extAct d X u x : ℝ) : ℂ) ≠ 0 :=
      by exact_mod_cast (show (∑ K' ∈ indepSets H (jSet H (extAct d X u) D ω),
        ∏ x ∈ K', extAct d X u x) ≠ 0 by linarith)
    have hZ1 : ∑ K' ∈ indepSets H (jSet H (extAct d X u) D ω),
        ((∏ x ∈ K', extAct d X u x : ℝ) : ℂ) * (fun _ => (1 : ℂ)) K' =
        ((∑ K' ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ x ∈ K', extAct d X u x : ℝ) : ℂ) := by
      push_cast
      simp
    rw [hZ1]
    unfold Fw
    rw [hnum]
    unfold fNum
    field_simp
  · -- `ω` not independent: no independent `I` has `I ∩ D = ω`
    have h0 : ∀ I ∈ indepSets H univ, ¬ I ∩ D = ω := by
      intro I hI hID
      apply hωi
      intro x hx z hz
      have hIi := (mem_indepSets.1 hI).2
      rw [← hID] at hx hz
      exact hIi x (mem_inter.1 hx).1 z (mem_inter.1 hz).1
    rw [sum_eq_zero (fun I hI => if_neg (h0 I hI)), sum_eq_zero (fun I hI => if_neg (h0 I hI))]
    simp

namespace N

/-- **[FW-COND]** under the node-file convention (§12.2; `PlanSigs.lean:49` verbatim). -/
theorem fw_cond {d : ℕ} (hd : 2 ≤ d) :
    FwCondStmt d :=
  fw_cond_proof hd

end N

end SCSparse
end CritFPTAS
