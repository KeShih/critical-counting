import CritFPTAS.SCShortDefs

/-!
# Proof of `z2_col` (`SCShortN_z2_col`, sorry-free)

Source: `proof/shortening.md:15–22`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

private lemma mapM_id_eq_some {α : Type*} :
    ∀ (L : List (Option α)) (vs : List α), L.mapM id = some vs → L = vs.map some
  | [], vs, h => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h; rfl
  | none :: xs, vs, h => by
      simp [List.mapM_cons] at h
  | some x :: xs, vs, h => by
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some] at h
      cases hxs : xs.mapM id with
      | none => simp [hxs] at h
      | some ys =>
          simp only [hxs, Option.bind_some, Option.some.injEq] at h
          subst h
          rw [List.map_cons, mapM_id_eq_some xs ys hxs]

private lemma armOf_spec {V : Type*} {n : ℕ} {u : V} {lab : Pos n → Option V}
    {p : Pos n} {A : List V} (h : armOf u lab p = some A) :
    A.length = p.length + 2 ∧ ∀ k ≤ p.length, lab (p.take k) = A[k + 1]? := by
  unfold armOf at h
  dsimp only at h
  cases hmap : ((List.range (p.length + 1)).map (fun k => lab (p.take k))).mapM id with
  | none => simp [hmap] at h
  | some vs =>
      simp only [hmap, Option.some.injEq] at h
      subst h
      have hL := mapM_id_eq_some _ vs hmap
      have hlen : vs.length = p.length + 1 := by
        have := congrArg List.length hL
        simp only [List.length_map, List.length_range] at this
        omega
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      have hk1 : k < p.length + 1 := by omega
      have hget := congrArg (fun l => l[k]?) hL
      rw [List.getElem?_map, List.getElem?_range hk1, Option.map_some] at hget
      rw [List.getElem?_map] at hget
      have hkvs : k < vs.length := by omega
      rw [List.getElem?_eq_getElem hkvs, Option.map_some] at hget
      have : (u :: vs)[k + 1]? = some vs[k] := by
        simp [List.getElem?_eq_getElem hkvs]
      rw [this]
      exact Option.some.inj hget

private lemma take_mem_nodes_of_mem_allPos {n : ℕ} :
    ∀ (T : PTree n) {w : Pos n} {k : ℕ}, w ∈ allPos T → k < w.length → w.take k ∈ nodes T
  | .leaf, w, k, hw, hk => by
      simp [allPos, nodes, leaves] at hw
      subst hw; simp at hk
  | .node c, [], k, _, hk => by simp at hk
  | .node c, a :: ws, 0, _, _ => by simp [nodes]
  | .node c, a :: ws, k + 1, hw, hk => by
      have hws : ws ∈ allPos (c a) := by
        simp only [allPos, nodes, leaves, Finset.mem_union, Finset.mem_insert,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          List.cons.injEq, reduceCtorEq, false_or] at hw ⊢
        rcases hw with ⟨i, p, hp, rfl, rfl⟩ | ⟨i, p, hp, rfl, rfl⟩
        · exact Or.inl hp
        · exact Or.inr hp
      have hrec := take_mem_nodes_of_mem_allPos (c a) hws (by simpa using hk)
      simp only [List.take_succ_cons, nodes, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image]
      exact Or.inr ⟨a, ws.take k, hrec, rfl⟩

private lemma armOf_inj_on_allPos {V : Type} {n : ℕ} {G : SimpleGraph V} {u : V}
    {T : PTree n} {R : Realize G u T} (hInj : RealizeInj G u R)
    {p₁ p₂ : Pos n} {A : List V} (hp₁ : p₁ ∈ allPos T) (hp₂ : p₂ ∈ allPos T)
    (h1 : armOf u R.lab p₁ = some A) (h2 : armOf u R.lab p₂ = some A) :
    p₁ = p₂ := by
  obtain ⟨hlen₁, hget₁⟩ := armOf_spec h1
  obtain ⟨hlen₂, hget₂⟩ := armOf_spec h2
  have hlen : p₁.length = p₂.length := by omega
  have htake : ∀ k ≤ p₁.length, p₁.take k = p₂.take k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hprev : p₁.take k = p₂.take k := ih (by omega)
        have hnode : p₁.take k ∈ nodes T := take_mem_nodes_of_mem_allPos T hp₁ (by omega)
        have hk1 : k < p₁.length := by omega
        have hk2 : k < p₂.length := by omega
        have hkA : k + 2 < A.length := by omega
        have ht1 : p₁.take (k + 1) = p₁.take k ++ [p₁[k]] := List.take_succ_eq_append_getElem hk1
        have ht2 : p₂.take (k + 1) = p₂.take k ++ [p₂[k]] := List.take_succ_eq_append_getElem hk2
        have hl1 : R.lab (p₁.take k ++ [p₁[k]]) = some A[k + 2] := by
          rw [← ht1, hget₁ (k + 1) hk, List.getElem?_eq_getElem hkA]
        have hl2 : R.lab (p₁.take k ++ [p₂[k]]) = some A[k + 2] := by
          rw [hprev, ← ht2, hget₂ (k + 1) (by omega), List.getElem?_eq_getElem hkA]
        have hstep : p₁[k] = p₂[k] := hInj (p₁.take k) hnode p₁[k] p₂[k] A[k + 2] hl1 hl2
        rw [ht1, ht2, hprev, hstep]
  have hfin := htake p₁.length le_rfl
  rwa [List.take_length, hlen, List.take_length] at hfin

private lemma mem_witArms_of_isNonNatArm {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ → V} {geo : V → V → List V}
    {δ : ℝ} {C0 i o r : ℕ} {A : List V}
    (hlen : A.length = r + 1) (hnn : IsNonNatArm G v geo δ C0 i o A) :
    A ∈ witArms G v geo δ C0 i o r := by
  classical
  have ⟨_, hwalk, hnodup, hhead, _, _, u, _, hlast, _⟩ := hnn
  unfold witArms
  refine Finset.mem_union_right _ ?_
  refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ?_⟩
  exact ⟨Walks.mem_pl.mpr ⟨hhead, hlast, hnodup, hwalk.2⟩, hlen, hnn⟩

private lemma witMassK_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (N d Cm Cdisp C0 : ℕ)
    (geo : V → V → List V) (δ : ℝ) (i o r : ℕ) :
    0 ≤ witMassK G v N d Cm Cdisp C0 geo δ i o r := by
  unfold witMassK
  split_ifs <;> positivity

/-- Proof of node `z2_col` (`proof/shortening.md:15`). -/
theorem z2_col_proof (n Cm Cp Cdisp Blast : ℕ) : Z2ColStmt n Cm Cp Cdisp Blast := by
  classical
  intro hn hCm hCp hG2 hW
  obtain ⟨δ₀_G2, hδ₀_G2_pos, hG2_spec⟩ := hG2
  refine ⟨min δ₀_G2 1, lt_min hδ₀_G2_pos zero_lt_one, fun δ hδ_pos hδ_le => ?_⟩
  have hδ_G2 : δ ≤ δ₀_G2 := hδ_le.trans (min_le_left _ _)
  have hδ_1 : δ ≤ 1 := hδ_le.trans (min_le_right _ _)
  obtain ⟨κ, C_G2, _, hC_G2_nn, hG2_all⟩ := hG2_spec δ hδ_pos hδ_G2
  intro lam a hlam_pos hlam_lt1 ha_pos hgap_lt
  set d : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd_ge2 : (2 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hn
  have hd_pos : 0 < d := by linarith
  have hd_ge1 : (1 : ℝ) ≤ d := by linarith
  set β : ℝ := lam * Real.log d + 2 * a * (Cp : ℝ)
  set gap : ℝ := (SCGeom.gammaG1 Cm - δ) * Real.log d - β
  have hgap_pos : 0 < gap := by dsimp [gap, β]; linarith
  set q : ℝ := Real.exp (-gap)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    dsimp [q]
    calc Real.exp (-gap) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have h1mq_pos : 0 < 1 - q := by linarith
  set K0 : ℝ := 2 * d ^ (3 * Blast + 4) * Real.exp (a * (1 + 2 * (Cp : ℝ)))
  have hK0_nn : 0 ≤ K0 := by positivity
  refine ⟨K0 * C_G2 / (1 - q), by positivity, ?_⟩
  intro V _ _ G _ hdeg v N hbb geo hgeo Ostar mult hOs hmult T0 Rlab rho hinj hFi hHi hrho
  have hG2_col := (hG2_all V G hdeg v N hbb geo hgeo).2.1
  set Rmax : ℕ := Fintype.card V
  -- Step 1: Bound each row `i` term-by-term by a sum over `o ∈ Ostar` and `r ∈ Icc 1 Rmax`.
  have hrow_bound : ∀ i ∈ range (N + 1),
      Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
        z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
      K0 * ∑ o ∈ Ostar, ∑ r ∈ Icc 1 Rmax,
        Real.exp (β * (r : ℝ)) * witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r := by
    intro i hi_mem
    have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    have hsub_eq : subPos (T0 i) [] = allPos (T0 i) := by
      ext w; simp [subPos]
    have hlhs_rw :
        Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
          z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] =
        d ^ (3 * Blast + 3) * ∑ o ∈ Ostar, ∑ w ∈ allPos (T0 i),
          if IsWitness G v geo δ i (Rlab i) w o then
            Real.exp (a * ((1 + rho i : ℕ) : ℝ)) * (mult o : ℝ) *
              d ^ (-(1 - lam) * (w.length : ℝ))
          else 0 := by
      unfold z1W
      rw [hsub_eq, ← mul_assoc, mul_comm (Real.exp _) (d ^ (3 * Blast + 3)), mul_assoc]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [List.length_nil, Nat.sub_zero]
      split_ifs
      · ring
      · simp
    rw [hlhs_rw]
    have hK0_eq : K0 = d ^ (3 * Blast + 3) * (2 * d * Real.exp (a * (1 + 2 * (Cp : ℝ)))) := by
      dsimp [K0]; rw [pow_succ]; ring
    rw [hK0_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun o ho => ?_
    have ho_le : o ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hOs ho))
    have hmult_le : (mult o : ℝ) ≤ 2 := by exact_mod_cast (hmult o ho).2
    set Wset := (allPos (T0 i)).filter (fun w => IsWitness G v geo δ i (Rlab i) w o)
    -- Step 1a: Bound each witness position `w` using `WitnessCapStmt`.
    have hw_term :
        ∑ w ∈ allPos (T0 i),
          (if IsWitness G v geo δ i (Rlab i) w o then
            Real.exp (a * ((1 + rho i : ℕ) : ℝ)) * (mult o : ℝ) *
              d ^ (-(1 - lam) * (w.length : ℝ))
          else 0) ≤
        (2 * d * Real.exp (a * (1 + 2 * (Cp : ℝ)))) *
          ∑ w ∈ Wset, Real.exp (β * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_le_sum fun w hw => ?_
      have hw_pos : w ∈ allPos (T0 i) := (Finset.mem_filter.mp hw).1
      have hwit : IsWitness G v geo δ i (Rlab i) w o := (Finset.mem_filter.mp hw).2
      obtain ⟨_, A, harm, hnn⟩ := hwit
      set r := w.length + 1
      have hAlen : A.length = r + 1 := (armOf_spec harm).1
      have hcap := (hW G v N hbb geo hgeo δ 0 i o r A hδ_pos hδ_1 hi ho_le
        (Nat.succ_pos _) hAlen hnn).2 Cp hCp
      have hrho_le_enat : (rho i : ℕ∞) ≤ ((Cp * (2 * r + 0 + 2) : ℕ) : ℕ∞) :=
        (hFi i hi).trans hcap
      have hrho_le : rho i ≤ Cp * (2 * r + 2) := by exact_mod_cast hrho_le_enat
      have h1rho_le : ((1 + rho i : ℕ) : ℝ) ≤ (1 + 2 * (Cp : ℝ)) + 2 * (Cp : ℝ) * (r : ℝ) := by
        have hnat : 1 + rho i ≤ 1 + 2 * Cp + 2 * Cp * r := by nlinarith
        have hcast : ((1 + rho i : ℕ) : ℝ) ≤ ((1 + 2 * Cp + 2 * Cp * r : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
      have hexp_rho : Real.exp (a * ((1 + rho i : ℕ) : ℝ)) ≤
          Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left h1rho_le (le_of_lt ha_pos)
        linarith
      have hd_pow : d ^ (-(1 - lam) * (w.length : ℝ)) ≤
          d * Real.exp (lam * Real.log d * (r : ℝ)) * (d⁻¹) ^ r := by
        have hw_r : (w.length : ℝ) = (r : ℝ) - 1 := by
          dsimp [r]; push_cast; ring
        have hexp_eq : -(1 - lam) * (w.length : ℝ) =
            (1 - lam) + (-(r : ℝ)) + lam * (r : ℝ) := by
          rw [hw_r]; ring
        rw [hexp_eq, Real.rpow_add hd_pos, Real.rpow_add hd_pos]
        have h1 : d ^ (1 - lam) ≤ d := by
          calc d ^ (1 - lam) ≤ d ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
            _ = d := Real.rpow_one d
        have h2 : d ^ (-(r : ℝ)) = (d⁻¹) ^ r := by
          rw [Real.rpow_neg (le_of_lt hd_pos), Real.rpow_natCast, inv_pow]
        have h3 : d ^ (lam * (r : ℝ)) = Real.exp (lam * Real.log d * (r : ℝ)) := by
          rw [Real.rpow_def_of_pos hd_pos]
          congr 1; ring
        rw [h2, h3]
        have hnn23 : 0 ≤ (d⁻¹) ^ r * Real.exp (lam * Real.log d * (r : ℝ)) := by positivity
        calc d ^ (1 - lam) * (d⁻¹) ^ r * Real.exp (lam * Real.log d * (r : ℝ))
            = d ^ (1 - lam) * ((d⁻¹) ^ r * Real.exp (lam * Real.log d * (r : ℝ))) := by ring
          _ ≤ d * ((d⁻¹) ^ r * Real.exp (lam * Real.log d * (r : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 hnn23
          _ = d * Real.exp (lam * Real.log d * (r : ℝ)) * (d⁻¹) ^ r := by ring
      have hcombine :
          Real.exp (a * ((1 + rho i : ℕ) : ℝ)) * (mult o : ℝ) *
            d ^ (-(1 - lam) * (w.length : ℝ)) ≤
          (Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ))) * 2 *
            (d * Real.exp (lam * Real.log d * (r : ℝ)) * (d⁻¹) ^ r) := by
        have h12 : Real.exp (a * ((1 + rho i : ℕ) : ℝ)) * (mult o : ℝ) ≤
            (Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ))) * 2 :=
          mul_le_mul hexp_rho hmult_le (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul h12 hd_pow (by positivity) (by positivity)
      calc Real.exp (a * ((1 + rho i : ℕ) : ℝ)) * (mult o : ℝ) *
            d ^ (-(1 - lam) * (w.length : ℝ))
          ≤ (Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ))) * 2 *
              (d * Real.exp (lam * Real.log d * (r : ℝ)) * (d⁻¹) ^ r) := hcombine
        _ = 2 * d * Real.exp (a * (1 + 2 * (Cp : ℝ))) *
              (Real.exp (lam * Real.log d * (r : ℝ)) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ))) *
              (d⁻¹) ^ r := by ring
        _ = 2 * d * Real.exp (a * (1 + 2 * (Cp : ℝ))) *
              (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) := by
            rw [← Real.exp_add]
            have hadd : lam * Real.log d * (r : ℝ) + 2 * a * (Cp : ℝ) * (r : ℝ) = β * (r : ℝ) := by
              dsimp [β]; ring
            rw [hadd]; ring
    refine hw_term.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- Step 1b: Group witness positions by arm length `r = w.length + 1 ∈ Icc 1 Rmax`.
    have hmaps : ∀ w ∈ Wset, w.length + 1 ∈ Icc 1 Rmax := by
      intro w hw
      obtain ⟨_, A, harm, hnn⟩ := (Finset.mem_filter.mp hw).2
      have hAlen : A.length = w.length + 2 := (armOf_spec harm).1
      have hle_card : A.length ≤ Fintype.card V := hnn.2.2.1.length_le_card
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    set Fr := Wset.filter (fun w => w.length + 1 = r)
    have hconst : ∑ w ∈ Fr, Real.exp (β * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1) =
        (Fr.card : ℝ) * (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) := by
      calc ∑ w ∈ Fr, Real.exp (β * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1)
          = ∑ _w ∈ Fr, (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) :=
            Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        _ = (Fr.card : ℝ) * (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    rcases Fr.eq_empty_or_nonempty with hempty | ⟨w0, hw0⟩
    · rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Real.exp_nonneg _) (witMassK_nonneg G v N (n + 1) Cm Cdisp 0 geo δ i o r)
    · have hw0_all : w0 ∈ allPos (T0 i) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hw0).1).1
      have hw0_len : w0.length + 1 = r := (Finset.mem_filter.mp hw0).2
      have hcapHi : ((r - Cdisp : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i := by
        rw [← hw0_len]
        exact hHi i hi w0 hw0_all
      have hmass_eq : witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r =
          (d⁻¹) ^ r * ((witArms G v geo δ 0 i o r).card : ℝ) := by
        unfold witMassK
        rw [if_pos ⟨hi, ho_le, hr1, hcapHi⟩]
      rw [hmass_eq]
      -- Injectivity of `armOf` on `Fr` into `witArms`.
      have hcard_le : Fr.card ≤ (witArms G v geo δ 0 i o r).card := by
        refine Finset.card_le_card_of_injOn
          (fun w => (armOf (v i) (Rlab i).lab w).getD []) ?_ ?_
        · intro w hw
          have hw_len : w.length + 1 = r := (Finset.mem_filter.mp hw).2
          have hwit : IsWitness G v geo δ i (Rlab i) w o :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
          obtain ⟨_, A, harm, hnn⟩ := hwit
          dsimp only
          rw [harm, Option.getD_some]
          exact Finset.mem_coe.mpr
            (mem_witArms_of_isNonNatArm (by rw [(armOf_spec harm).1]; omega) hnn)
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw₁_all : w₁ ∈ allPos (T0 i) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1
          have hw₂_all : w₂ ∈ allPos (T0 i) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1
          obtain ⟨_, A₁, harm₁, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2
          obtain ⟨_, A₂, harm₂, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2
          dsimp only at heq
          rw [harm₁, harm₂, Option.getD_some, Option.getD_some] at heq
          subst heq
          exact armOf_inj_on_allPos (hinj i hi) hw₁_all hw₂_all harm₁ harm₂
      have hcard_leR : (Fr.card : ℝ) ≤ ((witArms G v geo δ 0 i o r).card : ℝ) := by
        exact_mod_cast hcard_le
      calc (Fr.card : ℝ) * (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r)
          ≤ ((witArms G v geo δ 0 i o r).card : ℝ) *
              (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) :=
            mul_le_mul_of_nonneg_right hcard_leR (by positivity)
        _ = Real.exp (β * (r : ℝ)) *
              ((d⁻¹) ^ r * ((witArms G v geo δ 0 i o r).card : ℝ)) := by ring
  -- Step 2: Sum over `i`, swap sums, apply `G2Iface` column bound, and sum geometric series.
  have hgeom : ∑ r ∈ Icc 1 Rmax, q ^ r ≤ 1 / (1 - q) := by
    calc ∑ r ∈ Icc 1 Rmax, q ^ r
        ≤ ∑ r ∈ range (Rmax + 1), q ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2))
            (fun r _ _ => by positivity)
      _ = (q ^ (Rmax + 1) - 1) / (q - 1) := geom_sum_eq (ne_of_lt hq_lt1) (Rmax + 1)
      _ = (1 - q ^ (Rmax + 1)) / (1 - q) := by
          have h1 : q ^ (Rmax + 1) - 1 = -(1 - q ^ (Rmax + 1)) := by ring
          have h2 : q - 1 = -(1 - q) := by ring
          rw [h1, h2, neg_div_neg_eq]
      _ ≤ 1 / (1 - q) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt h1mq_pos)
          have : 0 ≤ q ^ (Rmax + 1) := by positivity
          linarith
  calc ∑ i ∈ range (N + 1), Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
        z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) []
      ≤ ∑ i ∈ range (N + 1), K0 * ∑ o ∈ Ostar, ∑ r ∈ Icc 1 Rmax,
          Real.exp (β * (r : ℝ)) * witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r :=
        Finset.sum_le_sum hrow_bound
    _ = K0 * ∑ o ∈ Ostar, ∑ r ∈ Icc 1 Rmax,
          Real.exp (β * (r : ℝ)) *
            ∑ i ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
    _ ≤ K0 * ∑ o ∈ Ostar, ∑ r ∈ Icc 1 Rmax, C_G2 * q ^ r := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o ho => ?_) hK0_nn
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hcol := hG2_col r hr1 o (hOs ho)
        calc Real.exp (β * (r : ℝ)) *
              ∑ i ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r
            ≤ Real.exp (β * (r : ℝ)) *
                (C_G2 * d ^ (-((SCGeom.gammaG1 Cm - δ) * (r : ℝ)))) :=
              mul_le_mul_of_nonneg_left hcol (Real.exp_nonneg _)
          _ = C_G2 * (Real.exp (β * (r : ℝ)) *
                Real.exp (Real.log d * -((SCGeom.gammaG1 Cm - δ) * (r : ℝ)))) := by
              rw [Real.rpow_def_of_pos hd_pos]; ring
          _ = C_G2 * q ^ r := by
              rw [← Real.exp_add]
              dsimp [q]
              rw [← Real.exp_nat_mul]
              congr 2
              dsimp [gap]
              ring
    _ ≤ K0 * ∑ _o ∈ Ostar, (C_G2 * (1 / (1 - q))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => ?_) hK0_nn
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgeom hC_G2_nn
    _ = K0 * C_G2 / (1 - q) * (Ostar.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end CritFPTAS.SCShort
