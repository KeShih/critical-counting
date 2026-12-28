import CritFPTAS.SCShortDefs

/-!
# Proof of `z2_row` (`SCShortN_z2_row`, sorry-free)

Source: `proof/shortening.md:15–22`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

private lemma mapM_id_eq_some_iff {α : Type*} :
    ∀ (l : List (Option α)) (vs : List α), l.mapM id = some vs ↔ l = vs.map some
  | [], vs => by
      cases vs with
      | nil => simp
      | cons a as => simp
  | x :: xs, vs => by
      cases x with
      | none =>
          cases vs <;> simp
      | some a =>
          simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind,
            Option.bind_some]
          cases h : xs.mapM id with
          | none =>
              simp only [Option.bind_none, reduceCtorEq, false_iff]
              intro heq
              cases vs with
              | nil => simp at heq
              | cons b bs =>
                  simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at heq
                  have h' := (mapM_id_eq_some_iff xs bs).mpr heq.2
                  rw [h] at h'
                  simp at h'
          | some as =>
              simp only [Option.bind_some, Option.some.injEq]
              have hxs : xs = as.map some := (mapM_id_eq_some_iff xs as).mp h
              constructor
              · rintro rfl
                simp [hxs]
              · intro heq
                cases vs with
                | nil => simp at heq
                | cons b bs =>
                    simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at heq
                    obtain ⟨rfl, hbs⟩ := heq
                    rw [hxs] at hbs
                    have : as = bs :=
                      List.map_injective_iff.mpr (fun _ _ h => Option.some.inj h) hbs
                    rw [this]

private lemma armOf_eq_some {n : ℕ} {V : Type*} {u : V} {lab : Pos n → Option V}
    {p : Pos n} {A : List V} (h : armOf u lab p = some A) :
    A.length = p.length + 2 ∧
    ∃ vs : List V, A = u :: vs ∧
      (List.range (p.length + 1)).map (fun k => lab (p.take k)) = vs.map some := by
  unfold armOf at h
  dsimp only at h
  split at h
  · rename_i vs hvs
    have hA : u :: vs = A := Option.some.inj h
    have hmap := (mapM_id_eq_some_iff _ vs).mp hvs
    have hlen : vs.length = p.length + 1 := by
      have := congrArg List.length hmap
      simpa using this.symm
    exact ⟨by rw [← hA]; simp [hlen], vs, hA.symm, hmap⟩
  · simp at h

private lemma prefix_mem_nodes_of_mem_allPos {n : ℕ} :
    ∀ (T : PTree n) {p q : Pos n}, q ∈ allPos T → p <+: q → p.length < q.length → p ∈ nodes T
  | .leaf, p, q, hq, _, hlt => by
      simp only [allPos, nodes, leaves, Finset.empty_union, Finset.mem_singleton] at hq
      subst hq
      simp at hlt
  | .node c, p, q, hq, hpre, hlt => by
      cases q with
      | nil => simp at hlt
      | cons j q' =>
          have hq' : q' ∈ allPos (c j) := by
            simp only [allPos, nodes, leaves, Finset.mem_union, Finset.mem_insert,
              reduceCtorEq, false_or, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image, List.cons.injEq] at hq ⊢
            rcases hq with ⟨k, r, hr, rfl, rfl⟩ | ⟨k, r, hr, rfl, rfl⟩
            · exact Or.inl hr
            · exact Or.inr hr
          cases p with
          | nil => simp [nodes]
          | cons j' p' =>
              have hj : j' = j ∧ p' <+: q' := by
                rcases hpre with ⟨t, ht⟩
                simp only [List.cons_append, List.cons.injEq] at ht
                exact ⟨ht.1, t, ht.2⟩
              obtain ⟨hjj', hp'⟩ := hj
              subst j'
              have hlen' : p'.length < q'.length := by simp at hlt; omega
              have ih := prefix_mem_nodes_of_mem_allPos (c j) hq' hp' hlen'
              simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
                true_and, Finset.mem_image]
              exact Or.inr ⟨j, p', ih, rfl⟩

private lemma armOf_inj_on_allPos {n : ℕ} {V : Type} {G : SimpleGraph V} {u : V} {T : PTree n}
    {R : Realize G u T} (hinj : RealizeInj G u R)
    {p q : Pos n} (hp : p ∈ allPos T) (hq : q ∈ allPos T) {A : List V}
    (hpA : armOf u R.lab p = some A) (hqA : armOf u R.lab q = some A) : p = q := by
  obtain ⟨hlen_p, vs₁, hA₁, hmap₁⟩ := armOf_eq_some hpA
  obtain ⟨hlen_q, vs₂, hA₂, hmap₂⟩ := armOf_eq_some hqA
  have hlen : p.length = q.length := by omega
  have hvs : vs₁ = vs₂ := by
    have : u :: vs₁ = u :: vs₂ := hA₁.symm.trans hA₂
    exact (List.cons.inj this).2
  subst hvs
  have htake : ∀ k ≤ p.length, p.take k = q.take k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hklt : k < p.length := by omega
        have hklt_q : k < q.length := by omega
        have hprev : p.take k = q.take k := ih (by omega)
        have hγ_node : p.take k ∈ nodes T :=
          prefix_mem_nodes_of_mem_allPos T hp (List.take_prefix k p)
            (by simp [List.length_take]; omega)
        have hpk : p.take (k + 1) = p.take k ++ [p[k]] := List.take_succ_eq_append_getElem hklt
        have hqk : q.take (k + 1) = q.take k ++ [q[k]] := List.take_succ_eq_append_getElem hklt_q
        have hvs_len : k + 1 < vs₁.length := by
          have := congrArg List.length hmap₁
          simp at this
          omega
        have hlab_p : R.lab (p.take (k + 1)) = some (vs₁[k + 1]) := by
          have h1 := congrArg (fun l => l[k + 1]?) hmap₁
          simp [List.getElem?_map, List.getElem?_range (show k + 1 < p.length + 1 by omega),
            List.getElem?_eq_getElem hvs_len] at h1
          exact h1
        have hlab_q : R.lab (q.take (k + 1)) = some (vs₁[k + 1]) := by
          have h2 := congrArg (fun l => l[k + 1]?) hmap₂
          simp [List.getElem?_map, List.getElem?_range (show k + 1 < q.length + 1 by omega),
            List.getElem?_eq_getElem hvs_len] at h2
          exact h2
        rw [hpk] at hlab_p
        rw [hqk, ← hprev] at hlab_q
        have helem : p[k] = q[k] :=
          hinj (p.take k) hγ_node (p[k]) (q[k]) (vs₁[k + 1]) hlab_p hlab_q
        rw [hpk, hqk, hprev, helem]
  have hfinal := htake p.length le_rfl
  rw [List.take_length, hlen, List.take_length] at hfinal
  exact hfinal

private lemma mem_witArms_of_isNonNatArm {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ → V} {geo : V → V → List V}
    {δ : ℝ} {C0 i o r : ℕ} {A : List V}
    (hlen : A.length = r + 1) (hnn : IsNonNatArm G v geo δ C0 i o A) :
    A ∈ witArms G v geo δ C0 i o r := by
  have ⟨_, hwalk, hnodup, hhead, _, _, u, _, hlast, _, _, _⟩ := hnn
  unfold witArms
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  right
  refine ⟨u, ?_, hlen, hnn⟩
  rw [Walks.mem_pl]
  exact ⟨hhead, hlast, hnodup, hwalk.2⟩

private lemma witMassK_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (N d Cm Cdisp C0 : ℕ)
    (geo : V → V → List V) (δ : ℝ) (i o r : ℕ) :
    0 ≤ witMassK G v N d Cm Cdisp C0 geo δ i o r := by
  unfold witMassK
  split_ifs
  · positivity
  · exact le_rfl

/-- Proof of node `z2_row` (`proof/shortening.md:15`). -/
theorem z2_row_proof (n Cm Cp Cdisp Blast : ℕ) : Z2RowStmt n Cm Cp Cdisp Blast := by
  classical
  intro hn hCm hCp hG2 hW
  obtain ⟨δ₀_G2, hδ₀_pos, hG2'⟩ := hG2
  refine ⟨min δ₀_G2 1, lt_min hδ₀_pos zero_lt_one, fun δ hδ_pos hδ_le => ?_⟩
  have hδ_G2 : δ ≤ δ₀_G2 := hδ_le.trans (min_le_left _ _)
  have hδ_1 : δ ≤ 1 := hδ_le.trans (min_le_right _ _)
  obtain ⟨κ, C_G2, hκ_pos, hC_G2_nn, hG2_body⟩ := hG2' δ hδ_pos hδ_G2
  refine ⟨κ, hκ_pos, fun lam a hlam hlam1 ha hcond => ?_⟩
  set d : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < n + 1 by omega)
  set M0 : ℝ :=
    2 * d ^ (3 * Blast + 3) * d ^ (1 - lam) * Real.exp (a * (1 + 2 * (Cp : ℝ)))
  have hM0_nn : 0 ≤ M0 := by dsimp [M0]; positivity
  refine ⟨M0 ^ 2 * C_G2, by positivity, ?_⟩
  intro V _ _ G _ hdeg v N hbb geo hgeo
  have hG2_sq := (hG2_body V G hdeg v N hbb geo hgeo).2.2 (Fintype.card V)
  set Rmax : ℕ := Fintype.card V
  set bstar : ℕ → ℝ := fun i =>
    M0 * ∑ r ∈ Icc 1 Rmax, Real.exp (κ * (r : ℝ)) *
      ∑ o ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r
  refine ⟨bstar, ?_, ?_, ?_⟩
  · intro i
    dsimp [bstar]
    refine mul_nonneg hM0_nn (Finset.sum_nonneg fun r _ => mul_nonneg (Real.exp_nonneg _)
      (Finset.sum_nonneg fun o _ => witMassK_nonneg G v N (n + 1) Cm Cdisp 0 geo δ i o r))
  · calc ∑ i ∈ range (N + 1), bstar i ^ 2
        = M0 ^ 2 * ∑ i ∈ range (N + 1),
            (∑ r ∈ Icc 1 Rmax, Real.exp (κ * (r : ℝ)) *
              ∑ o ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [bstar]
          ring
      _ ≤ M0 ^ 2 * (C_G2 * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) :=
          mul_le_mul_of_nonneg_left hG2_sq (sq_nonneg M0)
      _ = M0 ^ 2 * C_G2 * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N) := by ring
  · intro Ostar mult hOs hmult T0 Rlab rho hinj hFi hHi hrho i hi
    have hsub_nil : subPos (T0 i) [] = allPos (T0 i) := by
      ext q
      simp [subPos]
    set bound : Pos n → ℕ → ℝ := fun w o =>
      if IsWitness G v geo δ i (Rlab i) w o then
        M0 * Real.exp (κ * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1)
      else 0
    have hbound_nn : ∀ w o, 0 ≤ bound w o := fun w o => by
      dsimp [bound]
      split_ifs <;> positivity
    have hterm_le : ∀ w ∈ allPos (T0 i), ∀ o ∈ Ostar,
        Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
          (d ^ (3 * Blast + 3) *
            if IsWitness G v geo δ i (Rlab i) w o then
              (mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))
            else 0) ≤ bound w o := by
      intro w hw o ho
      dsimp [bound]
      split_ifs with hwit
      · obtain ⟨_, A, hA, hnn⟩ := hwit
        set r : ℕ := w.length + 1
        have hAlen : A.length = r + 1 := (armOf_eq_some hA).1
        have ho_le : o ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hOs ho))
        have hcapFi : SC.Phi.Geo3.capFi G v Cp N i ≤ ((Cp * (2 * r + 0 + 2) : ℕ) : ℕ∞) :=
          (hW G v N hbb geo hgeo δ 0 i o r A hδ_pos hδ_1 hi ho_le (by omega) hAlen hnn).2 Cp hCp
        have hrho_le : rho i ≤ Cp * (2 * r + 2) := by
          have h1 : (rho i : ℕ∞) ≤ ((Cp * (2 * r + 2) : ℕ) : ℕ∞) :=
            (hFi i hi).trans (by simpa using hcapFi)
          exact Nat.cast_le.mp h1
        have hexp_rho : Real.exp (a * ((1 + rho i : ℕ) : ℝ)) ≤
            Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : ((1 + rho i : ℕ) : ℝ) ≤ 1 + (Cp : ℝ) * (2 * (r : ℝ) + 2) := by
            have hnat : 1 + rho i ≤ 1 + Cp * (2 * r + 2) := by omega
            exact_mod_cast hnat
          nlinarith
        have hmult_le : (mult o : ℝ) ≤ 2 := by exact_mod_cast (hmult o ho).2
        have hd_pow : d ^ (-(1 - lam) * (w.length : ℝ)) =
            d ^ (1 - lam) * Real.exp (lam * Real.log d * (r : ℝ)) * (d⁻¹) ^ r := by
          have h1 : (d⁻¹) ^ r = d ^ (-(r : ℝ)) := by
            rw [inv_pow, ← Real.rpow_natCast d r, ← Real.rpow_neg (le_of_lt hd_pos)]
          have h2 : Real.exp (lam * Real.log d * (r : ℝ)) = d ^ (lam * (r : ℝ)) := by
            rw [Real.rpow_def_of_pos hd_pos]
            congr 1
            ring
          rw [h1, h2, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          congr 1
          have hr_cast : (r : ℝ) = (w.length : ℝ) + 1 := by dsimp [r]; push_cast; ring
          rw [hr_cast]
          ring
        have hexp_comb : Real.exp (2 * a * (Cp : ℝ) * (r : ℝ)) *
            Real.exp (lam * Real.log d * (r : ℝ)) ≤ Real.exp (κ * (r : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsum : 2 * a * (Cp : ℝ) * (r : ℝ) + lam * Real.log d * (r : ℝ) =
              (lam * Real.log d + 2 * a * (Cp : ℝ)) * (r : ℝ) := by ring
          rw [hsum]
          exact mul_le_mul_of_nonneg_right (le_of_lt hcond) (Nat.cast_nonneg r)
        have hstep1 : Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
            (d ^ (3 * Blast + 3) * ((mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ)))) ≤
            (Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ))) *
            (d ^ (3 * Blast + 3) * (2 * d ^ (-(1 - lam) * (w.length : ℝ)))) := by
          refine mul_le_mul hexp_rho
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hmult_le (by positivity)) (by positivity))
            (by positivity) (by positivity)
        calc Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
              (d ^ (3 * Blast + 3) * ((mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))))
            ≤ (Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ))) *
              (d ^ (3 * Blast + 3) * (2 * d ^ (-(1 - lam) * (w.length : ℝ)))) := hstep1
          _ = M0 * (Real.exp (2 * a * (Cp : ℝ) * (r : ℝ)) *
              Real.exp (lam * Real.log d * (r : ℝ))) * (d⁻¹) ^ r := by
              rw [hd_pow]
              dsimp [M0]
              ring
          _ ≤ M0 * Real.exp (κ * (r : ℝ)) * (d⁻¹) ^ r :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_comb hM0_nn) (by positivity)
      · simp
    have h1 : Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
        z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
        ∑ o ∈ range (N + 1), ∑ w ∈ allPos (T0 i), bound w o := by
      unfold z1W
      rw [hsub_nil]
      simp only [List.length_nil, Nat.sub_zero]
      have hpush : Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
          (d ^ (3 * Blast + 3) *
            ∑ w ∈ allPos (T0 i), ∑ o ∈ Ostar,
              if IsWitness G v geo δ i (Rlab i) w o then
                (mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))
              else 0) =
          ∑ w ∈ allPos (T0 i), ∑ o ∈ Ostar,
            Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
              (d ^ (3 * Blast + 3) *
                if IsWitness G v geo δ i (Rlab i) w o then
                  (mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))
                else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      calc Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
            (d ^ (3 * Blast + 3) *
              ∑ w ∈ allPos (T0 i), ∑ o ∈ Ostar,
                if IsWitness G v geo δ i (Rlab i) w o then
                  (mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))
                else 0)
          = ∑ w ∈ allPos (T0 i), ∑ o ∈ Ostar,
              Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
                (d ^ (3 * Blast + 3) *
                  if IsWitness G v geo δ i (Rlab i) w o then
                    (mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))
                  else 0) := hpush
        _ ≤ ∑ w ∈ allPos (T0 i), ∑ o ∈ Ostar, bound w o :=
            Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun o ho => hterm_le w hw o ho
        _ = ∑ o ∈ Ostar, ∑ w ∈ allPos (T0 i), bound w o := Finset.sum_comm
        _ ≤ ∑ o ∈ range (N + 1), ∑ w ∈ allPos (T0 i), bound w o :=
            Finset.sum_le_sum_of_subset_of_nonneg hOs
              fun o _ _ => Finset.sum_nonneg fun w _ => hbound_nn w o
    have h2 : ∀ o ∈ range (N + 1),
        ∑ w ∈ allPos (T0 i), bound w o ≤
        ∑ r ∈ Icc 1 Rmax, M0 * Real.exp (κ * (r : ℝ)) *
          witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r := by
      intro o ho
      have ho_le : o ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ho)
      set Wo : Finset (Pos n) :=
        (allPos (T0 i)).filter (fun w => IsWitness G v geo δ i (Rlab i) w o)
      have hfilt : ∑ w ∈ allPos (T0 i), bound w o =
          ∑ w ∈ Wo, M0 * Real.exp (κ * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1) := by
        dsimp [bound, Wo]
        rw [Finset.sum_filter]
      rw [hfilt]
      have hmaps : ∀ w ∈ Wo, w.length + 1 ∈ Icc 1 Rmax := by
        intro w hw
        have hwit : IsWitness G v geo δ i (Rlab i) w o := (Finset.mem_filter.mp hw).2
        obtain ⟨_, A, hA, hnn⟩ := hwit
        have hAlen : A.length = w.length + 2 := (armOf_eq_some hA).1
        have hnodup : A.Nodup := hnn.2.2.1
        have hle : A.length ≤ Fintype.card V := hnodup.length_le_card
        exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [Rmax]; omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun r hr => ?_
      set Sr : Finset (Pos n) := Wo.filter (fun w => w.length + 1 = r)
      have hconst : ∑ w ∈ Sr,
            M0 * Real.exp (κ * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1) =
          M0 * Real.exp (κ * (r : ℝ)) * ((d⁻¹) ^ r * (Sr.card : ℝ)) := by
        have hcongr : ∑ w ∈ Sr,
              M0 * Real.exp (κ * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1) =
            ∑ _w ∈ Sr, (M0 * Real.exp (κ * (r : ℝ)) * (d⁻¹) ^ r) :=
          Finset.sum_congr rfl fun w hw => by
            have hlen : w.length + 1 = r := (Finset.mem_filter.mp hw).2
            rw [hlen]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hconst]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM0_nn (Real.exp_nonneg _))
      by_cases hne : Sr.Nonempty
      · obtain ⟨w₀, hw₀⟩ := hne
        have hw₀_Wo : w₀ ∈ Wo := (Finset.mem_filter.mp hw₀).1
        have hw₀_all : w₀ ∈ allPos (T0 i) := (Finset.mem_filter.mp hw₀_Wo).1
        have hw₀_len : w₀.length + 1 = r := (Finset.mem_filter.mp hw₀).2
        have hr_ge1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hcapHi : ((r - Cdisp : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i := by
          rw [← hw₀_len]
          exact hHi i hi w₀ hw₀_all
        have hcard : Sr.card ≤ (witArms G v geo δ 0 i o r).card := by
          refine Finset.card_le_card_of_injOn
            (fun w => (armOf (v i) (Rlab i).lab w).getD []) ?_ ?_
          · intro w hw
            have hw_Wo : w ∈ Wo := (Finset.mem_filter.mp hw).1
            have hw_len : w.length + 1 = r := (Finset.mem_filter.mp hw).2
            have hwit : IsWitness G v geo δ i (Rlab i) w o := (Finset.mem_filter.mp hw_Wo).2
            obtain ⟨_, A, hA, hnn⟩ := hwit
            have hAlen : A.length = r + 1 := by
              have := (armOf_eq_some hA).1
              omega
            simpa [hA] using mem_witArms_of_isNonNatArm hAlen hnn
          · intro w₁ hw₁ w₂ hw₂ heq
            have hw₁_Wo : w₁ ∈ Wo := (Finset.mem_filter.mp hw₁).1
            have hw₂_Wo : w₂ ∈ Wo := (Finset.mem_filter.mp hw₂).1
            have hw₁_all : w₁ ∈ allPos (T0 i) := (Finset.mem_filter.mp hw₁_Wo).1
            have hw₂_all : w₂ ∈ allPos (T0 i) := (Finset.mem_filter.mp hw₂_Wo).1
            obtain ⟨_, A₁, hA₁, _⟩ := (Finset.mem_filter.mp hw₁_Wo).2
            obtain ⟨_, A₂, hA₂, _⟩ := (Finset.mem_filter.mp hw₂_Wo).2
            simp only [hA₁, hA₂, Option.getD_some] at heq
            subst heq
            exact armOf_inj_on_allPos (hinj i hi) hw₁_all hw₂_all hA₁ hA₂
        have hwitM : witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r =
            (d⁻¹) ^ r * ((witArms G v geo δ 0 i o r).card : ℝ) := by
          unfold witMassK
          rw [if_pos ⟨hi, ho_le, hr_ge1, hcapHi⟩]
        rw [hwitM]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact witMassK_nonneg G v N (n + 1) Cm Cdisp 0 geo δ i o r
    calc Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
          z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) []
        ≤ ∑ o ∈ range (N + 1), ∑ w ∈ allPos (T0 i), bound w o := h1
      _ ≤ ∑ o ∈ range (N + 1), ∑ r ∈ Icc 1 Rmax,
            M0 * Real.exp (κ * (r : ℝ)) * witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r :=
          Finset.sum_le_sum h2
      _ = ∑ r ∈ Icc 1 Rmax, ∑ o ∈ range (N + 1),
            M0 * Real.exp (κ * (r : ℝ)) * witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r :=
          Finset.sum_comm
      _ = bstar i := by
          dsimp [bstar]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => by ring

end CritFPTAS.SCShort
