import CritFPTAS.InterWalk

/-!
# Prefix potentials for the nonbacktracking walk

A general form of the supermartingale bound of `InterWalk` (`sum_prodG_le`, `walkMass_le_pot`)
for potentials depending on the whole prefix of the walk, as needed for the "Markov
decomposition" of `few_changes` (the walk mass of a prescribed comparison sequence bounded by the
product of the kernels `C R_±`, `intersection.md` (11)) and for any argument by conditional
expectations along the walk.

Walks are stored **reversed** (the current vertex first), so that one step of the walk is a
`cons`: `w :: v :: u :: R` extends the prefix `v :: u :: R` (current dart `(u, v)`) by `w`.

* `sum_potr_le`: if `Σ_{w ∈ nbr u v} Ψ (w :: v :: u :: R) ≤ d Ψ (v :: u :: R)` for every reversed
  nonbacktracking prefix, then the `Ψ`-weight of the reversed nonbacktracking walks of length
  `m + 1` ending with the dart `(u₀, u₁)` is at most `d^m Ψ [u₁, u₀]`;
* `walkMass_le_potr`: hence `walkMass(E) ≤ Ψ [u₁, u₀]` whenever `Ψ (Q.reverse) ≥ 1` on `E`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.IntersectionBound

open CritFPTAS.Intersection Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sum_potr_le {d : ℝ} (hd : 0 ≤ d) (Ψ : List V → ℝ) (hΨ0 : ∀ R, 0 ≤ Ψ R)
    (hstep : ∀ (u v : V) (R : List V), IsNBW G (v :: u :: R) →
      ∑ w ∈ nbr G u v, Ψ (w :: v :: u :: R) ≤ d * Ψ (v :: u :: R)) :
    ∀ (m : ℕ) (u₀ u₁ : V) (S : Finset (List V)),
      (∀ Q ∈ S, IsNBW G Q ∧ Q.length = m + 2 ∧ Q.drop m = [u₁, u₀]) →
      ∑ Q ∈ S, Ψ Q ≤ d ^ m * Ψ [u₁, u₀] := by
  intro m
  induction m with
  | zero =>
    intro u₀ u₁ S hS
    have hsub : S ⊆ {[u₁, u₀]} := by
      intro Q hQ
      obtain ⟨-, hl, ht⟩ := hS Q hQ
      rw [List.drop_zero] at ht
      simp [ht]
    calc ∑ Q ∈ S, Ψ Q ≤ ∑ Q ∈ ({[u₁, u₀]} : Finset (List V)), Ψ Q :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hΨ0 _)
      _ = d ^ 0 * Ψ [u₁, u₀] := by simp
  | succ m ih =>
    intro u₀ u₁ S hS
    -- every element is `w :: T` with `T` a reversed walk of length `m + 2`
    have hshape : ∀ Q ∈ S, ∃ w v u R, Q = w :: v :: u :: R := by
      intro Q hQ
      obtain ⟨-, hl, -⟩ := hS Q hQ
      match Q, hl with
      | w :: v :: u :: R, _ => exact ⟨w, v, u, R, rfl⟩
    set T := S.image List.tail with hT
    have hTS : ∀ T₀ ∈ T, IsNBW G T₀ ∧ T₀.length = m + 2 ∧ T₀.drop m = [u₁, u₀] := by
      intro T₀ hT₀
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hT₀
      obtain ⟨w, v, u, R, rfl⟩ := hshape Q hQ
      obtain ⟨hnb, hl, hd'⟩ := hS _ hQ
      refine ⟨isNBW_tail hnb, by simp at hl ⊢; omega, ?_⟩
      simpa [List.drop_succ_cons] using hd'
    rw [← sum_fiberwise_of_maps_to (g := List.tail) (t := T)
      (fun Q hQ => mem_image_of_mem _ hQ)]
    calc ∑ T₀ ∈ T, ∑ Q ∈ S.filter (fun Q => Q.tail = T₀), Ψ Q
        ≤ ∑ T₀ ∈ T, d * Ψ T₀ := by
          refine sum_le_sum fun T₀ hT₀ => ?_
          obtain ⟨hnbT, hlT, -⟩ := hTS T₀ hT₀
          obtain ⟨v, u, R, rfl⟩ : ∃ v u R, T₀ = v :: u :: R := by
            match T₀, hlT with
            | v :: u :: R, _ => exact ⟨v, u, R, rfl⟩
          refine le_trans ?_ (hstep u v R hnbT)
          calc ∑ Q ∈ S.filter (fun Q => Q.tail = v :: u :: R), Ψ Q
              = ∑ w ∈ (S.filter (fun Q => Q.tail = v :: u :: R)).image
                  (fun Q => Q.headD v), Ψ (w :: v :: u :: R) := by
                rw [sum_image]
                · refine sum_congr rfl fun Q hQ => ?_
                  obtain ⟨w, v', u', R', rfl⟩ := hshape Q (mem_filter.1 hQ).1
                  have h1 := (mem_filter.1 hQ).2
                  simp only [List.tail_cons] at h1
                  rw [h1]; rfl
                · intro Q hQ Q' hQ' he
                  obtain ⟨w, v', u', R', rfl⟩ := hshape Q (mem_filter.1 hQ).1
                  obtain ⟨w', v'', u'', R'', rfl⟩ := hshape Q' (mem_filter.1 hQ').1
                  have h1 := (mem_filter.1 hQ).2
                  have h2 := (mem_filter.1 hQ').2
                  simp only [List.tail_cons] at h1 h2
                  simp only [List.headD_cons] at he
                  rw [he, h1, h2]
            _ ≤ ∑ w ∈ nbr G u v, Ψ (w :: v :: u :: R) := by
                apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hΨ0 _)
                intro w hw
                obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hw
                obtain ⟨w', v', u', R', rfl⟩ := hshape Q (mem_filter.1 hQ).1
                have h1 := (mem_filter.1 hQ).2
                simp only [List.tail_cons, List.cons.injEq] at h1
                obtain ⟨rfl, rfl, rfl⟩ := h1
                have hnb := (hS _ (mem_filter.1 hQ).1).1
                exact mem_nbr.2 ⟨(isNBW_adj hnb).symm, fun h => hnb.2.1 h⟩
      _ = d * ∑ T₀ ∈ T, Ψ T₀ := by rw [mul_sum]
      _ ≤ d * (d ^ m * Ψ [u₁, u₀]) := mul_le_mul_of_nonneg_left (ih u₀ u₁ T hTS) hd
      _ = d ^ (m + 1) * Ψ [u₁, u₀] := by ring

theorem isSPath_reverse {Q : List V} (h : IsSPath G Q) : IsSPath G Q.reverse := by
  obtain ⟨hne, hnd, hch⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.2 hnd, ?_⟩
  rw [List.isChain_reverse]
  exact hch.imp (fun a b h => h.symm)

/-- **Walk mass from a prefix potential**: if `Ψ` satisfies the one-step inequality on reversed
nonbacktracking prefixes and `Ψ (Q.reverse) ≥ 1` for the paths of the event, then the walk mass
of the event is at most `Ψ [u₁, u₀]`. -/
theorem walkMass_le_potr {d : ℕ} (hd : 1 ≤ d) (Ψ : List V → ℝ) (hΨ0 : ∀ R, 0 ≤ Ψ R)
    (hstep : ∀ (u v : V) (R : List V), IsNBW G (v :: u :: R) →
      ∑ w ∈ nbr G u v, Ψ (w :: v :: u :: R) ≤ d * Ψ (v :: u :: R))
    (u₀ u₁ : V) {l : ℕ} (hl : 1 ≤ l) (E : List V → Prop) [DecidablePred E]
    (hE : ∀ Q ∈ wbase G u₀ u₁ l, E Q → 1 ≤ Ψ Q.reverse) :
    walkMass G d u₀ u₁ l E ≤ Ψ [u₁, u₀] := by
  set F := (wbase G u₀ u₁ l).filter E with hF
  have hW : walkMass G d u₀ u₁ l E = F.card * ((d : ℝ)⁻¹) ^ (l - 1) := by
    rw [walkMass_eq, ← sum_filter, sum_const, nsmul_eq_mul]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hrev : ∀ Q ∈ F.image List.reverse, IsNBW G Q ∧ Q.length = (l - 1) + 2 ∧
      Q.drop (l - 1) = [u₁, u₀] := by
    intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := mem_image.1 hQ
    obtain ⟨hs, ht, hp⟩ := mem_wbase.1 (mem_filter.1 hQ').1
    unfold plen at hp
    refine ⟨isNBW_of_spath (isSPath_reverse hs), by simp; omega, ?_⟩
    obtain ⟨a, b, r, rfl⟩ : ∃ a b r, Q' = a :: b :: r := by
      match Q', hp with
      | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht
    obtain ⟨rfl, rfl⟩ := ht
    have hlen : r.length = l - 1 := by simp at hp; omega
    simp [hlen]
  have h1 : (F.card : ℝ) ≤ ∑ Q ∈ F.image List.reverse, Ψ Q := by
    rw [sum_image (fun _ _ _ _ h => List.reverse_injective h)]
    calc (F.card : ℝ) = ∑ Q ∈ F, (1 : ℝ) := by simp
      _ ≤ ∑ Q ∈ F, Ψ Q.reverse :=
          sum_le_sum fun Q hQ => hE Q (mem_filter.1 hQ).1 (mem_filter.1 hQ).2
  have h2 := sum_potr_le (G := G) (d := (d : ℝ)) hdpos.le Ψ hΨ0 hstep (l - 1) u₀ u₁ _ hrev
  rw [hW]
  calc (F.card : ℝ) * ((d : ℝ)⁻¹) ^ (l - 1) ≤ ((d : ℝ) ^ (l - 1) * Ψ [u₁, u₀]) *
        ((d : ℝ)⁻¹) ^ (l - 1) := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = Ψ [u₁, u₀] := by
        rw [inv_pow, mul_comm ((d : ℝ) ^ (l - 1)), mul_assoc, mul_inv_cancel₀ (by positivity),
          mul_one]

end CritFPTAS.IntersectionBound
