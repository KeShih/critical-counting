import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Short

/-!
# CA-1 v2, P16 (`altAgyR2`). Linear-in-`unionLen` `(Z4)` bounds for `z4bC`, `z4C`, `z4DO_K`, and `z4DO_Delta`

Builds on `Z4Bounds` and `Z4Short` to prove, at the exact installed `D0` parameters
(`Lblk = D0.len`, `bblk = bblkT`, `Blast = D0.last`, on ALL of `dom L₀`) and at ANY rate
`lam ∈ (0, dec]` with `150 * s₀ ≤ lam * log d`:
1. Pure `(d, ε)` uniform ceilings `poisMax hd ε`, `lastMax hd ε`, `CbC hd ε`, `CbCDiff hd ε h`,
   `Cz4K hd Q ε h`.
2. **`z4bC_norm_and_diff_le_of_rate`**: single-block interior coefficient norm and difference
   bound in `unionLenFrom`.
3. **`z4C_norm_and_diff_le_of_rate`**: full route coefficient norm `≤ Cz4K * d^{-(1-lam) |z|}`
   and difference `‖z4C - k3C‖ ≤ Cz4K * ∑_{y ∈ S} d^{-(1-lam) unionLen [z, y]}`.
4. **`z4DO_K_linear_le_of_rate`** (both `g = none` and `g = some g0`, all 4 `k4case2` cases),
   **`z4DO_Delta_linear_le_of_rate`**, and **`z4DO_Delta_eq_zero_large_g`**.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

section ShortZ4K

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Blast" => (D0.last d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-! ## 0. Tree and layout helpers -/

lemma length_lt_mx_of_mem_nodes {n : ℕ} :
    ∀ {T : PTree n} {γ : Pos n}, γ ∈ nodes T → γ.length < T.mx
  | .leaf, γ, h => by simp [nodes] at h
  | .node c, [], _ => by simp [PTree.mx]
  | .node c, i :: γ', h => by
      simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq] at h
      obtain ⟨j, w, hw, rfl, rfl⟩ := h
      have ih := length_lt_mx_of_mem_nodes hw
      have hsup : (c j).mx ≤ Finset.univ.sup (fun l => (c l).mx) :=
        Finset.le_sup (f := fun l => (c l).mx) (Finset.mem_univ j)
      simp only [List.length_cons, PTree.mx]
      omega

lemma card_leaves_full {n : ℕ} : ∀ (L : ℕ), (leaves (PTree.full L : PTree n)).card = (n + 1) ^ L
  | 0 => by simp [PTree.full, leaves]
  | L + 1 => by
      simp only [PTree.full, leaves]
      rw [Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          card_leaves_full L, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, pow_succ']
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hc⟩ := Finset.mem_image.mp hx2
        exact hij (List.cons.inj hc).1.symm

lemma mem_pathsLen_iff {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen k ↔ p.length = k
  | 0, p => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map]
      constructor
      · rintro ⟨i, q, hq, rfl⟩
        simp [(mem_pathsLen_iff k q).mp hq]
      · intro hlen
        cases p with
        | nil => simp at hlen
        | cons i q => exact ⟨i, q, (mem_pathsLen_iff k q).mpr (by simpa using hlen), rfl⟩

lemma mx_sub_add_le {n : ℕ} :
    ∀ (t : PTree n) (p : Pos n) (s : PTree n), t.sub p = some s → s.mx + p.length ≤ t.mx
  | .leaf, [], s, h => by simp [PTree.sub] at h; subst h; simp
  | .leaf, _ :: _, _, h => by simp [PTree.sub] at h
  | .node c, [], s, h => by simp [PTree.sub] at h; subst h; simp
  | .node c, i :: p', s, h => by
      simp only [PTree.sub] at h
      have ih := mx_sub_add_le (c i) p' s h
      have hsup : (c i).mx ≤ Finset.univ.sup (fun j => (c j).mx) :=
        Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i)
      simp only [List.length_cons, PTree.mx]
      omega

lemma mem_layoutAux_reg_iff {n L b : ℕ} (hL : 1 ≤ L) :
    ∀ (fuel : ℕ) (t : PTree n), t.mx ≤ fuel → ∀ (v : Pos n),
      (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b fuel t ↔
        L ∣ v.length ∧ ∀ k ≤ v.length / L, ∃ s, t.sub (v.take (k * L)) = some s ∧ L + b + 2 ≤ s.mn := by
  intro fuel
  induction fuel with
  | zero =>
    intro t hmx v
    have hmn0 : t.mn = 0 := by have := mn_le_mx t; omega
    simp only [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, hmn0,
      show ¬ (L + b + 2 ≤ 0) by omega, ↓reduceIte, List.mem_singleton, Prod.mk.injEq,
      reduceCtorEq, and_false, false_iff, not_and, not_forall]
    intro _
    refine ⟨0, Nat.zero_le _, ?_⟩
    rintro ⟨s, hs, hge⟩
    simp only [zero_mul, List.take_zero, PTree.sub, Option.some.injEq] at hs
    cases t <;> simp_all
  | succ f ih =>
    intro t hmx v
    unfold SC.Phi.Layout2.layoutAux
    by_cases hcond : 1 ≤ L ∧ L + b + 2 ≤ t.mn
    · rw [if_pos hcond]
      cases v with
      | nil =>
        simp only [List.mem_cons, true_or, true_iff, List.length_nil, dvd_zero, Nat.zero_div,
          Nat.le_zero, forall_eq, List.take_nil, true_and]
        exact ⟨t, by cases t <;> rfl, hcond.2⟩
      | cons i v' =>
        set w : Pos n := i :: v'
        simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_true, false_or,
          List.mem_flatMap]
        constructor
        · rintro ⟨p, hp, hmatch⟩
          have hpL : p.length = L := (mem_pathsLen_iff L p).mp hp
          cases hsub : t.sub p with
          | none => simp [hsub] at hmatch
          | some s =>
            simp only [hsub, List.mem_map] at hmatch
            obtain ⟨⟨q, k⟩, hq, heq⟩ := hmatch
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨hpq, rfl⟩
            have hsmx : s.mx ≤ f := by have := mx_sub_add_le t p s hsub; omega
            obtain ⟨hqd, hqall⟩ := (ih s hsmx q).mp hq
            have hwlen : w.length = L + q.length := by rw [← hpq, List.length_append, hpL]
            refine ⟨by rw [hwlen]; exact dvd_add dvd_rfl hqd, fun k hk => ?_⟩
            cases k with
            | zero => simp only [zero_mul, List.take_zero]; exact ⟨t, sub_nil t, hcond.2⟩
            | succ k' =>
              have hdiv : w.length / L = 1 + q.length / L := by
                rw [hwlen, add_comm, Nat.add_div_right _ (by omega)]; omega
              have hk' : k' ≤ q.length / L := by omega
              obtain ⟨s', hs', hmn'⟩ := hqall k' hk'
              refine ⟨s', ?_, hmn'⟩
              have htake : w.take ((k' + 1) * L) = p ++ q.take (k' * L) := by
                rw [← hpq, List.take_append, hpL, show (k' + 1) * L = L + k' * L by ring,
                  List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
              rw [htake, sub_append p _ hsub, hs']
        · rintro ⟨hdvd, hall⟩
          have hwpos : 0 < w.length := by simp [w]
          have hLw : L ≤ w.length := Nat.le_of_dvd hwpos hdvd
          set p := w.take L
          set q := w.drop L
          have hpL : p.length = L := by rw [List.length_take, min_eq_left hLw]
          have hpq : p ++ q = w := List.take_append_drop L w
          have h1div : 1 ≤ w.length / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          obtain ⟨s, hs, hmn_s⟩ := hall 1 h1div
          simp only [one_mul] at hs
          refine ⟨p, (mem_pathsLen_iff L p).mpr hpL, ?_⟩
          rw [hs]
          simp only [List.mem_map]
          refine ⟨(q, PieceKind.regular), ?_, by simp [hpq]⟩
          have hsmx : s.mx ≤ f := by have := mx_sub_add_le t p s hs; omega
          rw [ih s hsmx q]
          have hqlen : q.length = w.length - L := List.length_drop
          refine ⟨by rw [hqlen]; exact Nat.dvd_sub hdvd dvd_rfl, fun k hk => ?_⟩
          have hk1 : k + 1 ≤ w.length / L := by
            have hdiv : q.length / L + 1 = w.length / L := by
              have hq1 : w.length = q.length + L := by omega
              rw [hq1, Nat.add_div_right _ (by omega)]
            omega
          obtain ⟨s', hs', hmn'⟩ := hall (k + 1) hk1
          have htake : w.take ((k + 1) * L) = p ++ q.take (k * L) := by
            conv_lhs => rw [← hpq]
            rw [List.take_append, hpL, show (k + 1) * L = L + k * L by ring,
              List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
          rw [htake, sub_append p _ hs] at hs'
          exact ⟨s', hs', hmn'⟩
    · rw [if_neg hcond]
      simp only [List.mem_singleton, Prod.mk.injEq, reduceCtorEq, and_false, false_iff,
        not_and, not_forall]
      intro _
      refine ⟨0, Nat.zero_le _, ?_⟩
      rintro ⟨s, hs, hge⟩
      simp only [zero_mul, List.take_zero, sub_nil, Option.some.injEq] at hs
      subst hs
      exact hcond ⟨hL, hge⟩

lemma mem_regRootsT0_iff {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (v : Pos n) :
    v ∈ regRootsT0 L b T0 ↔
      L ∣ v.length ∧ ∀ k ≤ v.length / L, ∃ s, T0.sub (v.take (k * L)) = some s ∧ L + b + 2 ≤ s.mn := by
  have h1 : v ∈ regRootsT0 L b T0 ↔ (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
    unfold regRootsT0
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩; exact hp
    · intro hp; exact ⟨(v, .regular), ⟨hp, rfl⟩, rfl⟩
  rw [h1, SC.Phi.Layout2.layoutT0]
  exact mem_layoutAux_reg_iff hL T0.mx T0 le_rfl v

lemma regRootsT0_sub {n L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) :
    L ∣ v.length ∧ ∃ s, T0.sub v = some s ∧ L + b + 2 ≤ s.mn := by
  obtain ⟨hdvd, hall⟩ := (mem_regRootsT0_iff hL T0 v).mp hv
  refine ⟨hdvd, ?_⟩
  obtain ⟨s, hs, hmn⟩ := hall (v.length / L) le_rfl
  rw [Nat.div_mul_cancel hdvd, List.take_length] at hs
  exact ⟨s, hs, hmn⟩

lemma regRootsT0_prefix_closed {n L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {v w : Pos n}
    (hdvd : L ∣ v.length) (hvw : v ++ w ∈ regRootsT0 L b T0) :
    v ∈ regRootsT0 L b T0 := by
  obtain ⟨_, hall⟩ := (mem_regRootsT0_iff hL T0 (v ++ w)).mp hvw
  rw [mem_regRootsT0_iff hL T0 v]
  refine ⟨hdvd, fun k hk => ?_⟩
  have hkle : k * L ≤ v.length := (Nat.le_div_iff_mul_le (by omega)).mp hk
  have hk2 : k ≤ (v ++ w).length / L :=
    hk.trans (Nat.div_le_div_right (by simp))
  obtain ⟨s, hs, hmn⟩ := hall k hk2
  rw [List.take_append_of_le_length hkle] at hs
  exact ⟨s, hs, hmn⟩

lemma isRegOf_mem_regRootsT0 {n L b : ℕ} {T0 : PTree n} {f : Pos n → Bool} {v : Pos n}
    (h : isRegOf L b T0 f v = true) : v ∈ regRootsT0 L b T0 := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout at h
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨p, k⟩, ⟨hp, _⟩, heq⟩ := h
  split_ifs at heq with hf
  · cases heq
  · cases heq
    unfold regRootsT0
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨(v, .regular), ⟨hp, rfl⟩, rfl⟩

lemma isRegOf_no_prefix_stopped {n L b : ℕ} {T0 : PTree n} {f : Pos n → Bool} {v : Pos n}
    (hv : isRegOf L b T0 f v = true) (u : Pos n) (hu : u ∈ regRootsT0 L b T0) (huv : u <+: v) :
    f u = false := by
  by_contra hne
  have hfu : f u = true := Bool.eq_true_of_not_eq_false hne
  unfold isRegOf SC.Phi.Layout2.inheritLayout at hv
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, not_and] at hv
  obtain ⟨⟨p, k⟩, ⟨hp, hflt⟩, heq⟩ := hv
  split_ifs at heq with hfp
  · cases heq
  · cases heq
    by_cases huv_eq : u = v
    · subst huv_eq; exact hfp hfu
    · have hu_lay : (u, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
        unfold regRootsT0 at hu
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hu
        obtain ⟨⟨p', k'⟩, ⟨hp', rfl⟩, rfl⟩ := hu; exact hp'
      exact hflt (u, .regular) hu_lay ⟨hfu, huv⟩ huv_eq

/-! ## 1. Pure `(d, ε)` Poisson and last-piece ceilings -/

/-- Uniform `(d, ε)` operator-norm ceiling of `poissonSolve (𝕜 := ℂ)` over all subsets of
`nodes (full Lblk)`. -/
def poisMax : ℝ :=
  let U : Finset (Finset (Pos (d - 1))) := (nodes (PTree.full Lblk : PTree (d - 1))).powerset
  have hUne : U.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  U.sup' hUne fun S =>
    SCAn.Poisson.poissonConst (𝕜 := ℂ)
      (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) S) S

lemma poisMax_nonneg : 0 ≤ poisMax hd ε := by
  have h0 : (0 : ℝ) ≤ SCAn.Poisson.poissonConst (𝕜 := ℂ)
      (SCAn.Poisson.hcWt (tG (d - 1)) ∅ (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) ∅) ∅ := norm_nonneg _
  exact h0.trans (Finset.le_sup' (f := fun S =>
    SCAn.Poisson.poissonConst (𝕜 := ℂ)
      (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) S) S)
    (Finset.mem_powerset.mpr (Finset.empty_subset _)))

/-- Uniform `(d, ε)` ceiling for `|lastC s σ γ|` over all last pieces `s` with `s.mx ≤ Blast`. -/
def lastMax : ℝ :=
  let U : Finset (Finset (Pos (d - 1))) := (nodes (PTree.full Blast : PTree (d - 1))).powerset
  have hUne : U.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  4 * U.sup' hUne fun S =>
    SCAn.Poisson.poissonConst (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) S) S

lemma lastMax_nonneg : 0 ≤ lastMax hd ε := by
  let U : Finset (Finset (Pos (d - 1))) := (nodes (PTree.full Blast : PTree (d - 1))).powerset
  have h0 : (0 : ℝ) ≤ SCAn.Poisson.poissonConst (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG (d - 1)) ∅ (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) ∅) ∅ := norm_nonneg _
  have hsup : SCAn.Poisson.poissonConst (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG (d - 1)) ∅ (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) ∅) ∅ ≤
      U.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩ fun S =>
        SCAn.Poisson.poissonConst (𝕜 := ℝ)
          (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
          (SCAn.Poisson.hcAgree (tG (d - 1)) S) S :=
    Finset.le_sup' (f := fun S =>
      SCAn.Poisson.poissonConst (𝕜 := ℝ)
        (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
        (SCAn.Poisson.hcAgree (tG (d - 1)) S) S)
      (Finset.mem_powerset.mpr (Finset.empty_subset _))
  unfold lastMax; dsimp only; linarith

lemma norm_poisC_le {S : Finset (Pos (d - 1))} (hS : S ⊆ nodes (PTree.full Lblk : PTree (d - 1)))
    (W : SCAn.Poisson.hcΩ (tG (d - 1)) S → ℂ) (I : Finset (Pos (d - 1))) (z : Pos (d - 1)) :
    ‖poisC (S := S) W I z‖ ≤ 2 * poisMax hd ε * ‖W‖ := by
  set g := SCAn.Poisson.poissonSolve (𝕜 := ℂ)
    (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
    (SCAn.Poisson.hcAgree (tG (d - 1)) S) S W
  have hg_le : ‖g‖ ≤ poisMax hd ε * ‖W‖ := by
    have h1 := SCAn.Poisson.norm_poissonSolve_le (𝕜 := ℂ)
      (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) S) S W
    have h2 : SCAn.Poisson.poissonConst (𝕜 := ℂ)
        (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
        (SCAn.Poisson.hcAgree (tG (d - 1)) S) S ≤ poisMax hd ε :=
      Finset.le_sup' (f := fun S' =>
        SCAn.Poisson.poissonConst (𝕜 := ℂ)
          (SCAn.Poisson.hcWt (tG (d - 1)) S' (fun _ => lamc (d - 1 + 1)))
          (SCAn.Poisson.hcAgree (tG (d - 1)) S') S')
        (Finset.mem_powerset.mpr hS)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hgExt : ∀ J : Finset (Pos (d - 1)), ‖SCAn.Poisson.gExt (tG (d - 1)) g J‖ ≤ ‖g‖ := fun J => by
    unfold SCAn.Poisson.gExt
    split_ifs with hJ
    · exact norm_le_pi_norm g ⟨J, hJ⟩
    · simp
  unfold poisC
  calc ‖SCAn.Poisson.gExt (tG (d - 1)) g (insert z (I.erase z)) -
          SCAn.Poisson.gExt (tG (d - 1)) g (I.erase z)‖
      ≤ ‖SCAn.Poisson.gExt (tG (d - 1)) g (insert z (I.erase z))‖ +
          ‖SCAn.Poisson.gExt (tG (d - 1)) g (I.erase z)‖ := norm_sub_le _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add (hgExt _) (hgExt _)
    _ = 2 * ‖g‖ := by ring
    _ ≤ 2 * (poisMax hd ε * ‖W‖) := mul_le_mul_of_nonneg_left hg_le (by norm_num)
    _ = 2 * poisMax hd ε * ‖W‖ := by ring

lemma poisC_sub {S : Finset (Pos (d - 1))}
    (W₁ W₂ : SCAn.Poisson.hcΩ (tG (d - 1)) S → ℂ) (I : Finset (Pos (d - 1))) (z : Pos (d - 1)) :
    poisC (S := S) W₁ I z - poisC (S := S) W₂ I z = poisC (S := S) (W₁ - W₂) I z := by
  unfold poisC
  set L := SCAn.Poisson.poissonSolve (𝕜 := ℂ)
    (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
    (SCAn.Poisson.hcAgree (tG (d - 1)) S) S
  have hsub : L (W₁ - W₂) = L W₁ - L W₂ := map_sub L W₁ W₂
  have hgExt_sub : ∀ J : Finset (Pos (d - 1)),
      SCAn.Poisson.gExt (tG (d - 1)) (L W₁ - L W₂) J =
        SCAn.Poisson.gExt (tG (d - 1)) (L W₁) J - SCAn.Poisson.gExt (tG (d - 1)) (L W₂) J := by
    intro J; unfold SCAn.Poisson.gExt; split_ifs <;> simp
  rw [hsub, hgExt_sub, hgExt_sub]
  ring

lemma lastC_abs_le_lastMax (s : PTree (d - 1)) (hs : s.mx ≤ Blast)
    (σ : Pos (d - 1) → Bool) (γ : Pos (d - 1)) :
    |lastC s σ γ| ≤ lastMax hd ε := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  set S : Finset (Pos (d - 1)) := lastFree s σ
  have hSU : S ⊆ nodes (PTree.full Blast : PTree (d - 1)) := by
    intro p hp
    have hpn : p ∈ nodes s := (Finset.mem_filter.mp hp).1
    exact (SC.Proj.mem_nodes_full Blast p).mpr (lt_of_lt_of_le (length_lt_mx_of_mem_nodes hpn) hs)
  set W : SCAn.Poisson.hcΩ (tG (d - 1)) S → ℝ := fun I => lastW s σ I.1
  set g := SCAn.Poisson.poissonSolve (𝕜 := ℝ)
    (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
    (SCAn.Poisson.hcAgree (tG (d - 1)) S) S W
  have hW_le : ‖W‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro I
    show |lastW s σ I.1| ≤ 2
    unfold lastW
    have hsp : ∀ p, 0 ≤ sp σ p ∧ sp σ p ≤ 1 := fun p => by
      unfold sp bv; split_ifs <;> norm_num
    have hv := Bridge.val_mem hd' s (sp σ) hsp
    have hbv : 0 ≤ bv (lastSpin s σ I.1 []) ∧ bv (lastSpin s σ I.1 []) ≤ 1 := by
      unfold bv; split_ifs <;> norm_num
    rw [abs_le]; constructor <;> linarith
  have hM0_nn : 0 ≤ lastMax hd ε / 4 := by
    have := lastMax_nonneg hd ε; linarith
  have hpc_le : SCAn.Poisson.poissonConst (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) S) S ≤ lastMax hd ε / 4 := by
    have hsup := Finset.le_sup' (f := fun S' =>
      SCAn.Poisson.poissonConst (𝕜 := ℝ)
        (SCAn.Poisson.hcWt (tG (d - 1)) S' (fun _ => lamc (d - 1 + 1)))
        (SCAn.Poisson.hcAgree (tG (d - 1)) S') S')
      (Finset.mem_powerset.mpr hSU)
    unfold lastMax; linarith
  have hg_le : ‖g‖ ≤ 2 * (lastMax hd ε / 4) := by
    have h1 := SCAn.Poisson.norm_poissonSolve_le (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) S) S W
    calc ‖g‖ ≤ _ * ‖W‖ := h1
      _ ≤ (lastMax hd ε / 4) * 2 := mul_le_mul hpc_le hW_le (norm_nonneg _) hM0_nn
      _ = 2 * (lastMax hd ε / 4) := by ring
  have hgExt : ∀ J : Finset (Pos (d - 1)), |SCAn.Poisson.gExt (tG (d - 1)) g J| ≤ ‖g‖ := fun J => by
    unfold SCAn.Poisson.gExt
    split_ifs with hJ
    · exact norm_le_pi_norm g ⟨J, hJ⟩
    · simp
  unfold lastC poisC
  calc _ ≤ |SCAn.Poisson.gExt (tG (d - 1)) g (insert γ (((nodes s).filter fun x => σ x = true).erase γ))| +
        |SCAn.Poisson.gExt (tG (d - 1)) g (((nodes s).filter fun x => σ x = true).erase γ)| :=
      abs_sub _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add (hgExt _) (hgExt _)
    _ ≤ lastMax hd ε := by linarith

/-! ## 2. Single-block interior coefficient `z4bC` bound -/

/-- Uniform `(d, ε)` ceiling for `‖z4bC‖` and `‖bC‖`. -/
def CbC : ℝ := 2 * poisMax hd ε * (2 + 2 * (d : ℝ) ^ Lblk)

/-- Uniform `(d, ε)` ceiling for `‖z4bC - bC‖` per unit of `∑_{y ∈ S, v <+: y} d^{-(1-lam) e_v(z, y)}`. -/
def CbCDiff : ℝ := 2 * poisMax hd ε * (3476 * (d : ℝ) ^ (3 * Lblk)) * s₀

lemma CbC_nonneg : 0 ≤ CbC hd ε := by
  unfold CbC; have := poisMax_nonneg hd ε; positivity

include h in
lemma CbCDiff_nonneg : 0 ≤ CbCDiff hd ε := by
  unfold CbCDiff; have := poisMax_nonneg hd ε; have := D0.small_pos hd h; positivity

/-- **Single-block interior coefficient `(Z4)` bound** on ALL of `dom L₀` at any rate
`lam ∈ (0, dec]` with `150 * s₀ ≤ lam * log d`. -/
theorem z4bC_norm_and_diff_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ))
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    (v γ : Pos (d - 1)) (hv : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true)
    (hact : P8.Active ov v) (hγLen : γ.length < Lblk) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    ‖z4bC Lblk bblk T0 f st ov σu σ w v γ‖ ≤ CbC hd ε ∧
    ‖(bC Lblk (promAt T0 st) ov σu σ v γ : ℂ)‖ ≤ CbC hd ε ∧
    ‖z4bC Lblk bblk T0 f st ov σu σ w v γ - (bC Lblk (promAt T0 st) ov σu σ v γ : ℂ)‖ ≤
      CbCDiff hd ε * ∑ y ∈ S.filter (v <+: ·),
        dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ γ, y] : ℝ)) := by
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay
    change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  unfold z4bC bC
  by_cases hpar : parS σu σ v = true
  · simp only [hpar, ↓reduceIte, Complex.ofReal_zero, sub_self, norm_zero]
    exact ⟨CbC_nonneg hd ε, CbC_nonneg hd ε,
      mul_nonneg (CbCDiff_nonneg hd ε h) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)⟩
  · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
    set t₁ : Pos (d - 1) → ℂ := fun s => z4f Lblk bblk T0 f st ov σ w (v ++ s)
    set t₂ : Pos (d - 1) → ℂ := fun s => (tf (promAt T0 st) σ ov (v ++ s) : ℂ)
    set τ : Pos (d - 1) → Bool := fun s => σ (v ++ s)
    have hrealC : (blkC (𝕜 := ℝ) Lblk (fun s => tf (promAt T0 st) σ ov (v ++ s)) τ γ : ℂ) =
        blkC (𝕜 := ℂ) Lblk t₂ τ γ :=
      ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).2.2 τ γ).symm
    rw [hrealC]
    have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := by
      intro z hz; unfold InBall at hz ⊢
      exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hball_all := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st σ ov hs hov hw v hv hact
    have h1_ball : ∀ s : Pos (d - 1), s.length = Lblk → InBall (d - 1) (5 * s₀) (t₁ s) :=
      fun s hsl => by
        have h := (hball_all.2.2 0 s hsl).1
        simpa [fullV, List.append_nil, t₁] using h
    have h2_ball : ∀ s : Pos (d - 1), s.length = Lblk → InBall (d - 1) (5 * s₀) (t₂ s) :=
      fun s hsl => by
        have h := h4le5 _ (hball_all.2.2 0 s hsl).2.1
        simpa [fullV, List.append_nil, t₂] using h
    have h12_diff : ∀ s : Pos (d - 1), s.length = Lblk →
        ‖t₁ s - t₂ s‖ ≤ (9 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ s) :=
      fun s hsl => by
        have h := (hball_all.2.2 0 s hsl).2.2
        simpa [fullV, List.append_nil, t₁, t₂] using h
    have hball_norm_le1 : ∀ z : ℂ, InBall (d - 1) (5 * s₀) z → ‖z‖ ≤ 1 := by
      intro z hz
      unfold InBall at hz; rw [hcastR] at hz
      have hp : ‖((pN (d - 1) : ℝ) : ℂ)‖ = 1 / (d : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold pN; positivity)]
        unfold pN; rw [hcastR]
      calc ‖z‖ ≤ ‖z - ((pN (d - 1) : ℝ) : ℂ)‖ + ‖((pN (d - 1) : ℝ) : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ 5 * s₀ / (d : ℝ) + 1 / (d : ℝ) := add_le_add hz hp.le
        _ = (5 * s₀ + 1) / (d : ℝ) := by ring
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hfv1_ball : InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) Lblk t₁) := by
      have h := (hball_all.2.2 Lblk [] (by simp)).1
      simpa [t₁] using h
    have hfv2_ball : InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) Lblk t₂) := by
      have h := h4le5 _ (hball_all.2.2 Lblk [] (by simp)).2.1
      simpa [t₂] using h
    have hfv_diff : ‖fullV (𝕜 := ℂ) Lblk t₁ - fullV (𝕜 := ℂ) Lblk t₂‖ ≤
        (9 * s₀ / (d : ℝ)) * P8.energy lam S v := by
      have h := (hball_all.2.2 Lblk [] (by simp)).2.2
      simpa [t₁, t₂] using h
    have hblkA_all : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
        ‖blkA (𝕜 := ℂ) Lblk t₁ τ s‖ ≤ 1 ∧ ‖blkA (𝕜 := ℂ) Lblk t₂ τ s‖ ≤ 1 ∧
        ‖blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₂ τ s‖ ≤
          1728 * s₀ * ∑ y ∈ S.filter (v <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) := by
      intro s hs_mem
      have hsl : s.length = Lblk := (SC.Proj.mem_leaves_full Lblk s).mp hs_mem
      have hbA := z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 W θ st ov σu σ hs hov hw v s hv hact hsl
      dsimp only at hbA
      simp only [z4bA, bA, hpar, Bool.false_eq_true, ↓reduceIte] at hbA
      have hrealA : (blkA (𝕜 := ℝ) Lblk (fun s' => tf (promAt T0 st) σ ov (v ++ s')) τ s : ℂ) =
          blkA (𝕜 := ℂ) Lblk t₂ τ s := ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).2.1 τ s).symm
      rw [hrealA] at hbA
      have hdp0 : dpow (d - 1) 0 = 1 := by unfold dpow; simp
      have hdp1 : dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ≤ 1 := by
        rw [← hdp0]
        exact dpow_mono_le hd' (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      exact ⟨hbA.1.trans hdp1, hbA.2.1.trans hdp1, hbA.2.2⟩
    have hcard_leaves : (leaves (PTree.full Lblk : PTree (d - 1))).card = d ^ Lblk := by
      rw [card_leaves_full, hcast]
    have hbK_le : ∀ b : Bool, ‖(bK (𝕜 := ℂ) b)‖ ≤ 1 := fun b => by cases b <;> simp [bK]
    have hW_norm : ∀ (t : Pos (d - 1) → ℂ),
        (∀ s : Pos (d - 1), s.length = Lblk → InBall (d - 1) (5 * s₀) (t s)) →
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) Lblk t) →
        (∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)), ‖blkA (𝕜 := ℂ) Lblk t τ s‖ ≤ 1) →
        ∀ I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ),
          ‖blkW (𝕜 := ℂ) Lblk t τ I.1‖ ≤ 2 + 2 * (d : ℝ) ^ Lblk := by
      intro t ht hfv hA I
      unfold blkW
      have h1 : ‖fullV (𝕜 := ℂ) Lblk t - bK (blkSpin Lblk τ I.1 [])‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hball_norm_le1 _ hfv, hbK_le (blkSpin Lblk τ I.1 [])])
      have h2 : ‖∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            blkA (𝕜 := ℂ) Lblk t τ s *
              (t s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))‖ ≤
          2 * (d : ℝ) ^ Lblk := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            ‖blkA (𝕜 := ℂ) Lblk t τ s *
              (t s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))‖ ≤ 2 := by
          intro s hsm
          rw [norm_mul]
          have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
          have hfac : ‖t s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)‖ ≤ 2 := by
            have h1b : ‖1 - bK (𝕜 := ℂ) (parS false (blkSpin Lblk τ I.1) s)‖ ≤ 1 := by
              cases parS false (blkSpin Lblk τ I.1) s <;> simp [bK]
            calc _ ≤ ‖t s * (1 - bK (parS false (blkSpin Lblk τ I.1) s))‖ + ‖bK (𝕜 := ℂ) (τ s)‖ :=
                  norm_sub_le _ _
              _ ≤ ‖t s‖ * 1 + 1 := by
                  rw [norm_mul]
                  exact add_le_add (mul_le_mul_of_nonneg_left h1b (norm_nonneg _)) (hbK_le _)
              _ ≤ 1 * 1 + 1 := by linarith [hball_norm_le1 _ (ht s hsl)]
              _ = 2 := by norm_num
          calc _ ≤ 1 * 2 := mul_le_mul (hA s hsm) hfac (norm_nonneg _) zero_le_one
            _ = 2 := one_mul 2
        calc _ ≤ ∑ _s ∈ leaves (PTree.full Lblk : PTree (d - 1)), (2 : ℝ) := Finset.sum_le_sum hterm
          _ = 2 * (d : ℝ) ^ Lblk := by
              rw [Finset.sum_const, hcard_leaves, nsmul_eq_mul]; push_cast; ring
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hFree_sub : blkFree Lblk τ ⊆ nodes (PTree.full Lblk : PTree (d - 1)) :=
      Finset.filter_subset _ _
    refine ⟨?_, ?_, ?_⟩
    · unfold blkC
      refine (norm_poisC_le hd ε hFree_sub _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [poisMax_nonneg hd ε])
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact hW_norm t₁ h1_ball hfv1_ball (fun s hsm => (hblkA_all s hsm).1)
    · unfold blkC
      refine (norm_poisC_le hd ε hFree_sub _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [poisMax_nonneg hd ε])
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact hW_norm t₂ h2_ball hfv2_ball (fun s hsm => (hblkA_all s hsm).2.1)
    · unfold blkC
      rw [poisC_sub]
      refine (norm_poisC_le hd ε hFree_sub _ _ _).trans ?_
      have hEv_sum : P8.energy lam S v = ∑ y ∈ S.filter (v <+: ·),
          dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
        unfold P8.energy dpow
        refine Finset.sum_congr rfl fun y _ => by congr 1; ring
      have hshift : ∀ y ∈ S.filter (v <+: ·),
          dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤
            (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ γ, y] : ℝ)) := by
        intro y hy
        have hvy : v <+: y := (Finset.mem_filter.mp hy).2
        have hu_le : unionLenFrom v [v ++ γ, y] ≤ (y.length - v.length) + Lblk := by
          rw [unionLenFrom_pair_drop]
          have h1 := unionLen_pair_eq γ (y.drop v.length)
          have h2 : (y.drop v.length).length = y.length - v.length := List.length_drop
          omega
        calc dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ))
            = (d : ℝ) ^ ((1 - lam) * (Lblk : ℝ)) *
                dpow (d - 1) ((1 - lam) * (((y.length - v.length) + Lblk : ℕ) : ℝ)) := by
              unfold dpow
              rw [hcastR, ← Real.rpow_add (by linarith)]
              congr 1; push_cast; ring
          _ ≤ (d : ℝ) ^ (Lblk : ℝ) *
                dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ γ, y] : ℝ)) := by
              refine mul_le_mul ?_ (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le) (by linarith)))
                (SC.Proj.dpow_nonneg _ _) (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
          _ = (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ γ, y] : ℝ)) := by
              rw [Real.rpow_natCast]
      set SumY : ℝ := ∑ y ∈ S.filter (v <+: ·),
        dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ γ, y] : ℝ))
      have hSumY_nn : 0 ≤ SumY := Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
      have hEv_le : P8.energy lam S v ≤ (d : ℝ) ^ Lblk * SumY := by
        rw [hEv_sum, Finset.mul_sum]; exact Finset.sum_le_sum hshift
      have hW_diff : ‖(fun I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ) =>
            blkW (𝕜 := ℂ) Lblk t₁ τ I.1) -
            (fun I => blkW (𝕜 := ℂ) Lblk t₂ τ I.1)‖ ≤
          3476 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro I
        show ‖blkW (𝕜 := ℂ) Lblk t₁ τ I.1 - blkW (𝕜 := ℂ) Lblk t₂ τ I.1‖ ≤ _
        unfold blkW
        have hsub_eq :
            ((fullV (𝕜 := ℂ) Lblk t₁ - bK (blkSpin Lblk τ I.1 [])) -
              ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                blkA (𝕜 := ℂ) Lblk t₁ τ s *
                  (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
            ((fullV (𝕜 := ℂ) Lblk t₂ - bK (blkSpin Lblk τ I.1 [])) -
              ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                blkA (𝕜 := ℂ) Lblk t₂ τ s *
                  (t₂ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) =
            (fullV (𝕜 := ℂ) Lblk t₁ - fullV (𝕜 := ℂ) Lblk t₂) -
              ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                ((blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₂ τ s) *
                  (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) +
                 blkA (𝕜 := ℂ) Lblk t₂ τ s *
                  ((t₁ s - t₂ s) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)))) := by
          rw [show ∀ a b c a' c' : ℂ, (a - b - c) - (a' - b - c') = (a - a') - (c - c') by intros; ring,
            ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hsub_eq]
        have hdL1 : (1 : ℝ) ≤ (d : ℝ) ^ Lblk := one_le_pow₀ (by linarith)
        have hterm_s : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            ‖(blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₂ τ s) *
                (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) +
              blkA (𝕜 := ℂ) Lblk t₂ τ s *
                ((t₁ s - t₂ s) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)))‖ ≤
              3465 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY := by
          intro s hsm
          have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
          have h1b : ‖1 - bK (𝕜 := ℂ) (parS false (blkSpin Lblk τ I.1) s)‖ ≤ 1 := by
            cases parS false (blkSpin Lblk τ I.1) s <;> simp [bK]
          have hfac2 : ‖t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)‖ ≤ 2 := by
            calc _ ≤ ‖t₁ s‖ * 1 + 1 :=
                  (norm_sub_le _ _).trans (add_le_add (by
                    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h1b (norm_nonneg _)) (hbK_le _))
              _ ≤ 1 * 1 + 1 := by linarith [hball_norm_le1 _ (h1_ball s hsl)]
              _ = 2 := by norm_num
          have hsumA_le : ∑ y ∈ S.filter (v <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) ≤
              (d : ℝ) ^ Lblk * SumY := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun y hy => ?_
            have hge : y.length - v.length ≤ unionLenFrom v [v ++ s, y] := by
              rw [unionLenFrom_pair_drop]
              have h1 := unionLen_pair_eq s (y.drop v.length)
              have h2 := inter_card_le_left s (y.drop v.length)
              have h3 : (y.drop v.length).length = y.length - v.length := List.length_drop
              omega
            exact (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hge)
              (by linarith))).trans (hshift y hy)
          have ht1_le : ‖(blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₂ τ s) *
              (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))‖ ≤
              3456 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY := by
            rw [norm_mul]
            calc _ ≤ (1728 * s₀ * ((d : ℝ) ^ Lblk * SumY)) * 2 :=
                  mul_le_mul ((hblkA_all s hsm).2.2.trans
                    (mul_le_mul_of_nonneg_left hsumA_le (by positivity))) hfac2
                    (norm_nonneg _) (by positivity)
              _ = 3456 * (d : ℝ) ^ Lblk * s₀ * SumY := by ring
              _ ≤ 3456 * ((d : ℝ) ^ Lblk * (d : ℝ) ^ Lblk) * s₀ * SumY := by
                  have hle : (d : ℝ) ^ Lblk ≤ (d : ℝ) ^ Lblk * (d : ℝ) ^ Lblk :=
                    le_mul_of_one_le_right (by positivity) hdL1
                  have hnn : 0 ≤ s₀ * SumY := mul_nonneg hs0_pos.le hSumY_nn
                  nlinarith
              _ = 3456 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY := by rw [two_mul, pow_add]
          have hEs_le : P8.energy lam S (v ++ s) ≤ (d : ℝ) ^ (2 * Lblk) * SumY := by
            have h1 : P8.energy lam S (v ++ s) ≤ (d : ℝ) ^ Lblk * P8.energy lam S v := by
              unfold P8.energy
              rw [Finset.mul_sum]
              have hsubf : S.filter (v ++ s <+: ·) ⊆ S.filter (v <+: ·) :=
                fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
                  (List.prefix_append v s).trans (Finset.mem_filter.mp hy).2⟩
              calc ∑ y ∈ S.filter (v ++ s <+: ·),
                    ((d - 1 + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - (v ++ s).length : ℕ) : ℝ))
                  ≤ ∑ y ∈ S.filter (v ++ s <+: ·),
                      (d : ℝ) ^ Lblk * ((d - 1 + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
                    refine Finset.sum_le_sum fun y hy => ?_
                    have hpre := (Finset.mem_filter.mp hy).2
                    have hlen := hpre.length_le
                    rw [List.length_append, hsl] at hlen ⊢
                    rw [hcastR]
                    have hsub_eq : y.length - (v.length + Lblk) + Lblk = y.length - v.length := by omega
                    have hrw : (d : ℝ) ^ (-(1 - lam) * ((y.length - (v.length + Lblk) : ℕ) : ℝ)) =
                        (d : ℝ) ^ ((1 - lam) * (Lblk : ℝ)) *
                          (d : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
                      rw [← Real.rpow_add (by linarith)]
                      congr 1
                      have hcast_eq : ((y.length - (v.length + Lblk) : ℕ) : ℝ) + (Lblk : ℝ) =
                          ((y.length - v.length : ℕ) : ℝ) := by exact_mod_cast hsub_eq
                      nlinarith
                    rw [hrw]
                    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
                    rw [← Real.rpow_natCast]
                    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
                      (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
                _ ≤ ∑ y ∈ S.filter (v <+: ·),
                      (d : ℝ) ^ Lblk * ((d - 1 + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsubf fun _ _ _ =>
                      mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
            calc P8.energy lam S (v ++ s) ≤ (d : ℝ) ^ Lblk * P8.energy lam S v := h1
              _ ≤ (d : ℝ) ^ Lblk * ((d : ℝ) ^ Lblk * SumY) :=
                  mul_le_mul_of_nonneg_left hEv_le (by positivity)
              _ = (d : ℝ) ^ (2 * Lblk) * SumY := by rw [two_mul, pow_add]; ring
          have ht2_le : ‖blkA (𝕜 := ℂ) Lblk t₂ τ s *
              ((t₁ s - t₂ s) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)))‖ ≤
              9 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY := by
            rw [norm_mul, norm_mul]
            have h9d : 9 * s₀ / (d : ℝ) ≤ 9 * s₀ := div_le_self (by positivity) (by linarith)
            calc _ ≤ 1 * (((9 * s₀ / (d : ℝ)) * ((d : ℝ) ^ (2 * Lblk) * SumY)) * 1) :=
                  mul_le_mul (hblkA_all s hsm).2.1
                    (mul_le_mul ((h12_diff s hsl).trans
                      (mul_le_mul_of_nonneg_left hEs_le (by positivity))) h1b
                      (norm_nonneg _) (by positivity))
                    (by positivity) zero_le_one
              _ = (9 * s₀ / (d : ℝ)) * ((d : ℝ) ^ (2 * Lblk) * SumY) := by ring
              _ ≤ (9 * s₀) * ((d : ℝ) ^ (2 * Lblk) * SumY) :=
                  mul_le_mul_of_nonneg_right h9d (by positivity)
              _ = 9 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY := by ring
          calc _ ≤ 3456 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY + 9 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY :=
                (norm_add_le _ _).trans (add_le_add ht1_le ht2_le)
            _ = 3465 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY := by ring
        have hsum_bd : ‖∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            ((blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₂ τ s) *
              (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) +
             blkA (𝕜 := ℂ) Lblk t₂ τ s *
              ((t₁ s - t₂ s) * (1 - bK (parS false (blkSpin Lblk τ I.1) s))))‖ ≤
            3465 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY := by
          calc _ ≤ ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                (3465 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_s)
            _ = (d : ℝ) ^ Lblk * (3465 * (d : ℝ) ^ (2 * Lblk) * s₀ * SumY) := by
                rw [Finset.sum_const, hcard_leaves, nsmul_eq_mul]; push_cast; ring
            _ = 3465 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY := by
                rw [show 3 * Lblk = Lblk + 2 * Lblk by omega, pow_add]; ring
        have hfv_bd : ‖fullV (𝕜 := ℂ) Lblk t₁ - fullV (𝕜 := ℂ) Lblk t₂‖ ≤
            9 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY := by
          have h9d : 9 * s₀ / (d : ℝ) ≤ 9 * s₀ := div_le_self (by positivity) (by linarith)
          have hdL_le : (d : ℝ) ^ Lblk ≤ (d : ℝ) ^ (3 * Lblk) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          calc _ ≤ (9 * s₀ / (d : ℝ)) * ((d : ℝ) ^ Lblk * SumY) :=
                hfv_diff.trans (mul_le_mul_of_nonneg_left hEv_le (by positivity))
            _ ≤ (9 * s₀) * ((d : ℝ) ^ (3 * Lblk) * SumY) :=
                mul_le_mul h9d (mul_le_mul_of_nonneg_right hdL_le hSumY_nn) (by positivity) (by positivity)
            _ = 9 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY := by ring
        calc _ ≤ 9 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY + 3465 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY :=
              (norm_sub_le _ _).trans (add_le_add hfv_bd hsum_bd)
          _ ≤ 3476 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY := by
              have hnn : 0 ≤ (d : ℝ) ^ (3 * Lblk) * s₀ * SumY := by positivity
              linarith
      calc 2 * poisMax hd ε * ‖_‖
          ≤ 2 * poisMax hd ε * (3476 * (d : ℝ) ^ (3 * Lblk) * s₀ * SumY) :=
            mul_le_mul_of_nonneg_left hW_diff (by linarith [poisMax_nonneg hd ε])
        _ = CbCDiff hd ε * SumY := by unfold CbCDiff; ring

/-! ## 3. Tree-structure helpers and full `z4C`/`z4DO_K`/`z4DO_Delta` bounds -/

lemma shortAt_sub_eq_of_no_stopped {n b : ℕ} :
    ∀ (T0 : PTree n) (f : Pos n → Bool) (r : Pos n),
      (∀ u, u <+: r → f u = false) →
      (shortAt b T0 f).sub r =
        (T0.sub r).map (fun s => shortAt b s (fun δ => f (r ++ δ)))
  | .leaf, _, [], _ => by simp [shortAt, PTree.sub]
  | .leaf, _, _ :: _, _ => by simp [shortAt, PTree.sub]
  | .node c, f, [], hno => by
      have hf0 : f [] = false := hno [] List.nil_prefix
      simp [shortAt, hf0, PTree.sub]
  | .node c, f, i :: r', hno => by
      have hf0 : f [] = false := hno [] List.nil_prefix
      simp only [shortAt, hf0, Bool.false_eq_true, ↓reduceIte, PTree.sub]
      exact shortAt_sub_eq_of_no_stopped (c i) (fun δ => f (i :: δ)) r' (fun u hu =>
        hno (i :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩))

lemma shortAt_eq_self_of_all_false {n b : ℕ} :
    ∀ (T0 : PTree n) (f : Pos n → Bool), (∀ u, f u = false) → shortAt b T0 f = T0
  | .leaf, _, _ => rfl
  | .node c, f, hf => by
      simp only [shortAt, hf [], Bool.false_eq_true, ↓reduceIte]
      congr 1; funext i
      exact shortAt_eq_self_of_all_false (c i) (fun δ => f (i :: δ)) (fun u => hf (i :: u))

lemma length_lt_of_mem_nodes_actT_stopped {n b : ℕ} (T0 : PTree n) (f st : Pos n → Bool)
    {y z : Pos n} (hy : f y = true) (hyz : y <+: z)
    (hz : z ∈ nodes (actT b T0 f st)) :
    z.length < y.length + (b + 1) := by
  have hz_sh : z ∈ nodes (shortAt b T0 f) := nodes_promAt_subset (shortAt b T0 f) st hz
  have haux : ∀ (t : PTree n) (g : Pos n → Bool) (u v : Pos n),
      g u = true → u <+: v → v ∈ nodes (shortAt b t g) → v.length < u.length + (b + 1) := by
    intro t
    induction t with
    | leaf => intro g u v _ _ hv; simp [shortAt, nodes] at hv
    | node c ih =>
      intro g u v hgu huv hv
      unfold shortAt at hv
      split_ifs at hv with hg0
      · have hcap_len : ∀ (k : ℕ) (s : PTree n) (w : Pos n),
            w ∈ nodes (PTree.cap k s) → w.length < k := by
          intro k; induction k with
          | zero => intro s w hw; simp [PTree.cap, nodes] at hw
          | succ k ihk =>
            intro s w hw; cases s with
            | leaf => simp [PTree.cap, nodes] at hw
            | node c' =>
              cases w with
              | nil => simp
              | cons j w' =>
                simp only [PTree.cap, nodes, Finset.mem_insert, reduceCtorEq, false_or,
                  Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
                  List.cons.injEq] at hw
                obtain ⟨l, w'', hw'', rfl, rfl⟩ := hw
                have := ihk (c' l) w'' hw''; simp; omega
        have := hcap_len (b + 1) (.node c) v hv; omega
      · cases u with
        | nil => exact absurd hgu hg0
        | cons i u' =>
          cases v with
          | nil => exact absurd (List.prefix_nil.mp huv) (List.cons_ne_nil _ _)
          | cons j v' =>
            have hij := List.cons_prefix_cons.mp huv
            rcases hij with ⟨rfl, huv'⟩
            simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
              Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq] at hv
            obtain ⟨l, w, hw, rfl, rfl⟩ := hv
            have := ih l (fun δ => g (l :: δ)) u' w hgu huv' hw
            simp; omega
  exact haux T0 f y z hy hyz hz_sh

lemma isRegOf_eq_of_no_stopped {n L b : ℕ} (T0 : PTree n) (f : Pos n → Bool) {r : Pos n}
    (hno : ∀ u, u <+: r → f u = false) :
    isRegOf L b T0 f r = isRegOf L b T0 (fun _ => false) r := by
  apply Bool.eq_iff_iff.mpr
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, Bool.false_eq_true, false_and, not_false_eq_true,
    implies_true, and_true, ↓reduceIte]
  constructor
  · rintro ⟨q, ⟨hq, _⟩, heq⟩
    split_ifs at heq with hfq
    · simp at heq
    · exact ⟨q, hq, heq⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(r, PieceKind.regular), ⟨hq, fun u _ => ?_⟩, by simp [hno r (List.prefix_refl r)]⟩
    rintro ⟨⟨hfu, hpre⟩, _⟩
    have := hno u.1 hpre
    rw [hfu] at this; exact Bool.noConfusion this

/-- If `b ≥ 1` and `z` has NO stopped prefix (`∀ u, u <+: z → f u = false`), then `shortAt b T0 f`
cannot turn any child of any prefix of `z` into a leaf, so `actT b T0 f st` and `promAt T0 st`
agree on membership of `z` in `nodes`. -/
lemma mem_nodes_actT_iff_of_no_stopped {n b : ℕ} (hb : 1 ≤ b) :
    ∀ (T0 : PTree n) (f st : Pos n → Bool) (z : Pos n),
      (∀ u, u <+: z → f u = false) →
      (z ∈ nodes (actT b T0 f st) ↔ z ∈ nodes (promAt T0 st))
  | .leaf, f, st, z, _ => by simp [actT, shortAt, promAt, nodes]
  | .node c, f, st, z, hno => by
      have hf0 : f [] = false := hno [] List.nil_prefix
      have hch_leaf : ∀ i : Fin (n + 1), isLeaf (shortAt b (c i) (fun δ => f (i :: δ))) = true ↔ isLeaf (c i) = true := by
        intro i
        cases hci : c i with
        | leaf => simp [shortAt, isLeaf]
        | node c' =>
          simp only [isLeaf, Bool.false_eq_true, iff_false]
          unfold shortAt
          split_ifs
          · simp [PTree.cap]
          · simp
      have hprom_eq :
          (∃ i, isLeaf (shortAt b (c i) (fun δ => f (i :: δ))) = true ∧ st [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ st [i] = true) :=
        exists_congr fun i => by rw [hch_leaf i]
      unfold actT
      simp only [shortAt, hf0, Bool.false_eq_true, ↓reduceIte]
      unfold promAt
      by_cases hp : ∃ i, isLeaf (c i) = true ∧ st [i] = true
      · rw [if_pos (hprom_eq.mpr hp), if_pos hp]
      · rw [if_neg (mt hprom_eq.mp hp), if_neg hp]
        cases z with
        | nil => simp [nodes]
        | cons i z' =>
          simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
          constructor
          · rintro ⟨j, w, hw, rfl, rfl⟩
            exact ⟨j, w, (mem_nodes_actT_iff_of_no_stopped hb (c j) (fun δ => f (j :: δ))
              (fun δ => st (j :: δ)) w (fun u hu =>
                hno (j :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩))).mp hw, rfl, rfl⟩
          · rintro ⟨j, w, hw, rfl, rfl⟩
            exact ⟨j, w, (mem_nodes_actT_iff_of_no_stopped hb (c j) (fun δ => f (j :: δ))
              (fun δ => st (j :: δ)) w (fun u hu =>
                hno (j :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩))).mpr hw, rfl, rfl⟩

/-- If `∀ δ, f (r ++ δ) = false` and `∀ u, u <+: r → f u = false`, then `(actT b T0 f st).sub r = (promAt T0 st).sub r`. -/
lemma actT_sub_eq_promAt_sub_of_no_stopped_below {n b : ℕ} (hb : 1 ≤ b) :
    ∀ (T0 : PTree n) (f st : Pos n → Bool) (r : Pos n),
      (∀ u, u <+: r → f u = false) → (∀ δ, f (r ++ δ) = false) →
      (actT b T0 f st).sub r = (promAt T0 st).sub r
  | .leaf, _, _, [], _, _ => by simp [actT, shortAt, promAt]
  | .leaf, _, _, _ :: _, _, _ => by simp [actT, shortAt, promAt, PTree.sub]
  | .node c, f, st, [], _, hbelow => by
      have hall : ∀ u, f u = false := fun u => by simpa using hbelow u
      simp [actT, shortAt_eq_self_of_all_false (.node c) f hall]
  | .node c, f, st, i :: r', hno, hbelow => by
      have hf0 : f [] = false := hno [] List.nil_prefix
      have hch_leaf : ∀ j : Fin (n + 1), isLeaf (shortAt b (c j) (fun δ => f (j :: δ))) = true ↔ isLeaf (c j) = true := by
        intro j; cases hcj : c j with
        | leaf => simp [shortAt, isLeaf]
        | node c' => simp only [isLeaf, Bool.false_eq_true, iff_false]; unfold shortAt; split_ifs <;> simp [PTree.cap]
      have hprom_eq :
          (∃ j, isLeaf (shortAt b (c j) (fun δ => f (j :: δ))) = true ∧ st [j] = true) ↔
          (∃ j, isLeaf (c j) = true ∧ st [j] = true) :=
        exists_congr fun j => by rw [hch_leaf j]
      unfold actT
      simp only [shortAt, hf0, Bool.false_eq_true, ↓reduceIte]
      unfold promAt
      by_cases hp : ∃ j, isLeaf (c j) = true ∧ st [j] = true
      · rw [if_pos (hprom_eq.mpr hp), if_pos hp]
      · rw [if_neg (mt hprom_eq.mp hp), if_neg hp]
        simp only [PTree.sub]
        exact actT_sub_eq_promAt_sub_of_no_stopped_below hb (c i) (fun δ => f (i :: δ))
          (fun δ => st (i :: δ)) r'
          (fun u hu => hno (i :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩))
          (fun δ => by simpa using hbelow δ)

lemma cap_sub_mx_le' {n : ℕ} : ∀ (k : ℕ) (t : PTree n) (u : Pos n) (s : PTree n),
    (PTree.cap k t).sub u = some s → s.mx ≤ k
  | 0, _, [], s, h => by simp [PTree.cap] at h; subst h; simp
  | 0, _, _ :: _, _, h => by simp [PTree.cap, PTree.sub] at h
  | _ + 1, .leaf, [], s, h => by simp [PTree.cap] at h; subst h; simp
  | _ + 1, .leaf, _ :: _, _, h => by simp [PTree.cap, PTree.sub] at h
  | k + 1, .node c, [], s, h => by
      simp only [PTree.cap, PTree.sub, Option.some.injEq] at h; subst h
      simp only [PTree.mx]
      have hsup : Finset.univ.sup (fun j => (PTree.cap k (c j)).mx) ≤ k :=
        Finset.sup_le fun j _ => cap_sub_mx_le' k (c j) [] _ (sub_nil _)
      omega
  | k + 1, .node c, i :: u', s, h => by
      simp only [PTree.cap, PTree.sub] at h
      exact (cap_sub_mx_le' k (c i) u' s h).trans (Nat.le_succ k)

lemma promAt_sub_mx_le {n : ℕ} : ∀ (t : PTree n) (st : Pos n → Bool) (u : Pos n) (s : PTree n),
    (promAt t st).sub u = some s → ∃ s0, t.sub u = some s0 ∧ s.mx ≤ s0.mx
  | .leaf, _, [], s, h => by simp [promAt] at h; subst h; exact ⟨.leaf, rfl, le_rfl⟩
  | .leaf, _, _ :: _, _, h => by simp [promAt, PTree.sub] at h
  | .node c, st, u, s, h => by
      unfold promAt at h
      split_ifs at h with hp
      · cases u with
        | nil => simp [PTree.sub] at h; subst h; exact ⟨.node c, rfl, Nat.zero_le _⟩
        | cons _ _ => simp [PTree.sub] at h
      · cases u with
        | nil =>
          simp only [PTree.sub, Option.some.injEq] at h; subst h
          refine ⟨.node c, rfl, ?_⟩
          simp only [PTree.mx]
          have hsup : Finset.univ.sup (fun j => (promAt (c j) (fun δ => st (j :: δ))).mx) ≤
              Finset.univ.sup (fun j => (c j).mx) :=
            Finset.sup_le fun j _ => by
              obtain ⟨s0, hs0, hle⟩ := promAt_sub_mx_le (c j) (fun δ => st (j :: δ)) [] _ (sub_nil _)
              simp only [sub_nil, Option.some.injEq] at hs0; subst hs0
              exact hle.trans (Finset.le_sup (f := fun l => (c l).mx) (Finset.mem_univ j))
          omega
        | cons i u' =>
          simp only [PTree.sub] at h
          exact promAt_sub_mx_le (c i) (fun δ => st (i :: δ)) u' s h

lemma shortAt_sub_mx_le_of_stopped {n b : ℕ} :
    ∀ (t : PTree n) (g : Pos n → Bool) (u : Pos n) (s : PTree n),
      g u = true → (shortAt b t g).sub u = some s → s.mx ≤ b + 1
  | .leaf, _, [], s, _, h => by simp [shortAt] at h; subst h; simp
  | .leaf, _, _ :: _, _, _, h => by simp [shortAt, PTree.sub] at h
  | .node c, g, u, s, hgu, h => by
      unfold shortAt at h
      split_ifs at h with hg0
      · exact cap_sub_mx_le' (b + 1) (.node c) u s h
      · cases u with
        | nil => exact absurd hgu hg0
        | cons i u' =>
          simp only [PTree.sub] at h
          exact shortAt_sub_mx_le_of_stopped (c i) (fun δ => g (i :: δ)) u' s hgu h

/-- Uniform `(d, ε)` ceiling for `‖z4C‖` and `‖z4DO_K‖`. -/
def Cz4K : ℝ :=
  max (max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast + D0.reserve hd ε h)
    (6912 * s₀ * max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast + CbCDiff hd ε)

lemma Cz4K_nonneg : 0 ≤ Cz4K hd ε h := by
  have h1 := CbC_nonneg hd ε
  have h2 := lastMax_nonneg hd ε
  have h3 := (D0.reserve_pos hd h).le
  have h4 := (D0.small_pos hd h).le
  have h5 := CbCDiff_nonneg hd ε h
  unfold Cz4K; positivity

lemma dpow_shift_Blast {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {k len : ℕ} (hle : len ≤ k + Blast) :
    dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) ≤
      (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (len : ℝ)) := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc dpow (d - 1) ((1 - lam / 2) * (k : ℝ))
      ≤ dpow (d - 1) ((1 - lam) * (k : ℝ)) :=
        dpow_mono_le hd' (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    _ = (d : ℝ) ^ ((1 - lam) * (Blast : ℝ)) *
          dpow (d - 1) ((1 - lam) * ((k + Blast : ℕ) : ℝ)) := by
        unfold dpow; rw [hcastR, ← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
    _ ≤ (d : ℝ) ^ (Blast : ℝ) * dpow (d - 1) ((1 - lam) * (len : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
          (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by linarith)))
          (SC.Proj.dpow_nonneg _ _) (by positivity)
    _ = (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (len : ℝ)) := by rw [Real.rpow_natCast]

lemma dpow_unionLen_shift_Blast {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {z y : Pos (d - 1)} {k : ℕ} (hkz : k ≤ z.length) (hle : z.length ≤ k + Blast) :
    dpow (d - 1) ((1 - lam) * (unionLen [z.take k, y] : ℝ)) ≤
      (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set vm := z.take k
  have hvm_len : vm.length = k := by rw [List.length_take, min_eq_left hkz]
  have hu_le : unionLen [z, y] ≤ unionLen [vm, y] + Blast := by
    have hsub_e : routeE z ⊆ routeE vm ∪ (Finset.Ico vm.length z.length).image (fun j => z.take (j + 1)) := by
      intro p hp
      obtain ⟨h1, hpre⟩ := (mem_routeE_iff z p).mp hp
      by_cases hpl : p.length ≤ vm.length
      · refine Finset.mem_union_left _ ((mem_routeE_iff vm p).mpr ⟨h1, ?_⟩)
        have e := List.prefix_iff_eq_take.mp hpre
        rw [List.prefix_iff_eq_take, e, List.length_take, min_eq_left hpre.length_le,
          show vm = z.take k from rfl, List.take_take, min_eq_left (by omega)]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.length - 1,
          Finset.mem_Ico.mpr ⟨by omega, by have := hpre.length_le; omega⟩, ?_⟩)
        rw [Nat.sub_add_cancel h1]; exact (List.prefix_iff_eq_take.mp hpre).symm
    have hcard_e : ((Finset.Ico vm.length z.length).image (fun j => z.take (j + 1))).card ≤ Blast := by
      calc _ ≤ (Finset.Ico vm.length z.length).card := Finset.card_image_le
        _ = z.length - vm.length := Nat.card_Ico _ _
        _ ≤ Blast := by rw [hvm_len]; omega
    have hu1 : routeE z ∪ routeE y ⊆ (routeE vm ∪ routeE y) ∪
        (Finset.Ico vm.length z.length).image (fun j => z.take (j + 1)) := by
      intro p hp; rcases Finset.mem_union.mp hp with hpz | hpy
      · rcases Finset.mem_union.mp (hsub_e hpz) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · exact Finset.mem_union_right _ h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpy)
    have hu_card : unionLen [z, y] = (routeE z ∪ routeE y).card := by simp [unionLen]
    have hvm_card : unionLen [vm, y] = (routeE vm ∪ routeE y).card := by simp [unionLen]
    rw [hu_card, hvm_card]
    exact (Finset.card_le_card hu1).trans ((Finset.card_union_le _ _).trans (by omega))
  calc dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ))
      = (d : ℝ) ^ ((1 - lam) * (Blast : ℝ)) *
          dpow (d - 1) ((1 - lam) * ((unionLen [vm, y] + Blast : ℕ) : ℝ)) := by
        unfold dpow; rw [hcastR, ← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
    _ ≤ (d : ℝ) ^ (Blast : ℝ) * dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
          (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le) (by linarith)))
          (SC.Proj.dpow_nonneg _ _) (by positivity)
    _ = (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by rw [Real.rpow_natCast]

/-- Helper: `z4expC` along `m` regular blocks of `isRegOf f`. -/
lemma z4expC_split_regular (T0 : PTree (d - 1)) (f st : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool) (w : ℂ)
    (z : Pos (d - 1)) :
    ∀ (m : ℕ) (fuel : ℕ) (r : ℕ), r ≤ m → m * Lblk ≤ z.length → m - r < fuel →
      (∀ k, r ≤ k → k < m → isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = true) →
      (∀ k, r ≤ k → k < m → ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk))) →
      z4expC Lblk bblk T0 f st ov σu σ w fuel (z.take (r * Lblk)) z =
        (∏ k ∈ Ico r m,
          z4bA Lblk bblk T0 f st ov σu σ w (z.take (k * Lblk))
            ((z.take ((k + 1) * Lblk)).drop (k * Lblk))) *
        z4expC Lblk bblk T0 f st ov σu σ w (fuel - (m - r)) (z.take (m * Lblk)) z := by
  intro m fuel
  induction fuel with
  | zero => intro r _ _ hlt _ _; omega
  | succ fuel ih =>
    intro r hrm hmz hlt hreg hnoov
    have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
    by_cases heq : r = m
    · subst heq; simp
    · have hrm_lt : r < m := by omega
      have hlen_r : (z.take (r * Lblk)).length = r * Lblk := by
        rw [List.length_take, min_eq_left (by nlinarith)]
      have hnotlt : ¬ (z.length < (z.take (r * Lblk)).length + Lblk) := by
        rw [hlen_r]; nlinarith
      have htake_eq : z.take ((z.take (r * Lblk)).length + Lblk) = z.take ((r + 1) * Lblk) := by
        rw [hlen_r, show r * Lblk + Lblk = (r + 1) * Lblk by ring]
      rw [z4expC, if_pos (List.take_prefix _ _), if_pos (hreg r le_rfl hrm_lt),
        if_neg hnotlt, htake_eq, if_neg (hnoov r le_rfl hrm_lt), hlen_r]
      rw [ih (r + 1) hrm_lt hmz (by omega) (fun k hk1 hk2 => hreg k (by omega) hk2)
        (fun k hk1 hk2 => hnoov k (by omega) hk2)]
      have hins : insert r (Ico (r + 1) m) = Ico r m := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hfuel_eq : fuel - (m - (r + 1)) = fuel + 1 - (m - r) := by omega
      rw [hfuel_eq, ← hins, Finset.prod_insert (by simp), mul_assoc]

/-- Matching helper for real `expC`. -/
lemma expC_split_regular (T : PTree (d - 1)) (isReg : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (z : Pos (d - 1)) :
    ∀ (m : ℕ) (fuel : ℕ) (r : ℕ), r ≤ m → m * Lblk ≤ z.length → m - r < fuel →
      (∀ k, r ≤ k → k < m → isReg (z.take (k * Lblk)) = true) →
      (∀ k, r ≤ k → k < m → ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk))) →
      expC Lblk T isReg ov σu σ fuel (z.take (r * Lblk)) z =
        (∏ k ∈ Ico r m,
          bA Lblk T ov σu σ (z.take (k * Lblk))
            ((z.take ((k + 1) * Lblk)).drop (k * Lblk))) *
        expC Lblk T isReg ov σu σ (fuel - (m - r)) (z.take (m * Lblk)) z := by
  intro m fuel
  induction fuel with
  | zero => intro r _ _ hlt _ _; omega
  | succ fuel ih =>
    intro r hrm hmz hlt hreg hnoov
    have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
    by_cases heq : r = m
    · subst heq; simp
    · have hrm_lt : r < m := by omega
      have hlen_r : (z.take (r * Lblk)).length = r * Lblk := by
        rw [List.length_take, min_eq_left (by nlinarith)]
      have hnotlt : ¬ (z.length < (z.take (r * Lblk)).length + Lblk) := by
        rw [hlen_r]; nlinarith
      have htake_eq : z.take ((z.take (r * Lblk)).length + Lblk) = z.take ((r + 1) * Lblk) := by
        rw [hlen_r, show r * Lblk + Lblk = (r + 1) * Lblk by ring]
      rw [expC, if_pos (List.take_prefix _ _), if_pos (hreg r le_rfl hrm_lt),
        if_neg hnotlt, htake_eq, if_neg (hnoov r le_rfl hrm_lt), hlen_r]
      rw [ih (r + 1) hrm_lt hmz (by omega) (fun k hk1 hk2 => hreg k (by omega) hk2)
        (fun k hk1 hk2 => hnoov k (by omega) hk2)]
      have hins : insert r (Ico (r + 1) m) = Ico r m := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hfuel_eq : fuel - (m - (r + 1)) = fuel + 1 - (m - r) := by omega
      rw [hfuel_eq, ← hins, Finset.prod_insert (by simp), mul_assoc]

/-- Helper: `v.length + unionLenFrom v [z, y] = unionLen [z, y]` whenever `v <+: z` and `v <+: y`. -/
lemma length_add_unionLenFrom_eq {n : ℕ} {v z y : Pos n} (hvz : v <+: z) (hvy : v <+: y) :
    v.length + unionLenFrom v [z, y] = unionLen [z, y] := by
  have hzd : v ++ z.drop v.length = z :=
    (congrArg (· ++ z.drop v.length) (List.prefix_iff_eq_take.mp hvz)).trans
      (List.take_append_drop v.length z)
  have hyd : v ++ y.drop v.length = y :=
    (congrArg (· ++ y.drop v.length) (List.prefix_iff_eq_take.mp hvy)).trans
      (List.take_append_drop v.length y)
  have hun : unionLenFrom v [z, y] = unionLen [z.drop v.length, y.drop v.length] := by
    simp [unionLenFrom]
  rw [hun]
  have h1 := unionLen_pair_eq z y
  have h2 := unionLen_pair_eq (z.drop v.length) (y.drop v.length)
  have hlen_z : (z.drop v.length).length = z.length - v.length := List.length_drop
  have hlen_y : (y.drop v.length).length = y.length - v.length := List.length_drop
  have hle_z : v.length ≤ z.length := hvz.length_le
  have hle_y : v.length ≤ y.length := hvy.length_le
  have happ_pre : ∀ {a b : Pos n}, (v ++ a <+: v ++ b) ↔ (a <+: b) := fun {a b} =>
    ⟨fun ⟨t, ht⟩ => ⟨t, by simpa [List.append_assoc] using ht⟩,
     fun ⟨t, ht⟩ => ⟨t, by simpa [List.append_assoc] using congrArg (v ++ ·) ht⟩⟩
  -- `routeE z ∩ routeE y` has `v.length` prefixes of `v`, plus shifted prefixes of `z.drop |v| ∩ y.drop |v|`
  have hinter : (routeE z ∩ routeE y).card =
      v.length + (routeE (z.drop v.length) ∩ routeE (y.drop v.length)).card := by
    have hle1 : v.length + (routeE (z.drop v.length) ∩ routeE (y.drop v.length)).card ≤
        (routeE z ∩ routeE y).card := by
      set k := (routeE (z.drop v.length) ∩ routeE (y.drop v.length)).card
      have hk_le : k ≤ (z.drop v.length).length := inter_card_le_left _ _
      have hpre_d : (z.drop v.length).take k <+: y.drop v.length :=
        (take_prefix_iff_le_inter _ _ hk_le).mpr le_rfl
      have hpre_all : z.take (v.length + k) <+: y := by
        have htake : z.take (v.length + k) = v ++ (z.drop v.length).take k := by
          conv_lhs => rw [← hzd]
          rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
        rw [htake, ← hyd]
        exact happ_pre.mpr hpre_d
      exact (take_prefix_iff_le_inter z y (by omega)).mp hpre_all
    have hle2 : (routeE z ∩ routeE y).card ≤
        v.length + (routeE (z.drop v.length) ∩ routeE (y.drop v.length)).card := by
      set c := (routeE z ∩ routeE y).card
      have hc_le : c ≤ z.length := inter_card_le_left z y
      have hpre_all : z.take c <+: y := (take_prefix_iff_le_inter z y hc_le).mpr le_rfl
      by_cases hcv : c ≤ v.length
      · omega
      · have hpre_d : (z.drop v.length).take (c - v.length) <+: y.drop v.length := by
          have h1' : z.take c = v ++ (z.drop v.length).take (c - v.length) := by
            conv_lhs => rw [← hzd]
            rw [List.take_append, List.take_of_length_le (by omega)]
          rw [h1'] at hpre_all
          conv_rhs at hpre_all => rw [← hyd]
          exact happ_pre.mp hpre_all
        have hle_d := (take_prefix_iff_le_inter (z.drop v.length) (y.drop v.length) (by omega)).mp hpre_d
        omega
    omega
  omega

/-- **Linear-in-`unionLen` bound for `z4C - k3C`** (and norm of `z4C`) on ALL of `dom L₀` at any
rate `lam ∈ (0, dec]` with `150 * s₀ ≤ lam * log d`, for balanced `T0`. -/
theorem z4C_norm_and_diff_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (st : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    (hk3C_le : ∀ z, |k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z| ≤
      D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z.length : ℝ)))
    {w : ℂ} (hw : w ∈ dom L₀) (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    ‖z4C Lblk bblk T0 f st ov σu σ w z‖ ≤
      Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) ∧
    ‖z4C Lblk bblk T0 f st ov σu σ w z -
        (k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖ ≤
      Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay
    change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hα_ge := alphaK5T_ge_one_sub_rate hd ε h h150
  have hCz_nn : 0 ≤ Cz4K hd ε h := Cz4K_nonneg hd ε h
  have hSum_nn : 0 ≤ ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
    Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
  have hk3_lam : ‖(k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖ ≤
      D0.reserve hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hk3C_le z).trans (mul_le_mul_of_nonneg_left
      (dpow_mono_le hd' (mul_le_mul_of_nonneg_right hα_ge (Nat.cast_nonneg _)))
      (D0.reserve_pos hd h).le)
  -- Define `m` = first `k ≤ z.length / Lblk` with `isRegOf f (z.take (k * Lblk)) = false`, or `z.length / Lblk`
  set mMax := z.length / Lblk
  set m := if hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = false
           then Nat.find hex else mMax
  have hm_le : m ≤ mMax := by
    dsimp only [m]; split_ifs with hex
    · exact (Nat.find_spec hex).1
    · exact le_rfl
  have hmL_le : m * Lblk ≤ z.length := (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hm_le
  have hreg_lt : ∀ k < m, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = true := by
    intro k hk
    dsimp only [m] at hk
    by_cases hex : ∃ k' ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k' * Lblk)) = false
    · rw [dif_pos hex] at hk
      have hne := Nat.find_min hex hk
      push Not at hne
      exact Bool.eq_true_of_not_eq_false (hne (hk.le.trans (Nat.find_spec hex).1))
    · rw [dif_neg hex] at hk
      push Not at hex
      exact Bool.eq_true_of_not_eq_false (hex k hk.le)
  have hreg_end : isRegOf Lblk bblk T0 f (z.take (m * Lblk)) = false ∨
      (isRegOf Lblk bblk T0 f (z.take (m * Lblk)) = true ∧ z.length < m * Lblk + Lblk) := by
    dsimp only [m]
    by_cases hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = false
    · rw [dif_pos hex]; exact Or.inl (Nat.find_spec hex).2
    · rw [dif_neg hex]; push Not at hex
      refine Or.inr ⟨Bool.eq_true_of_not_eq_false (hex mMax le_rfl), ?_⟩
      have := Nat.lt_div_mul_add (a := z.length) (b := Lblk) (by omega)
      dsimp only [mMax]; omega
  set vm : Pos (d - 1) := z.take (m * Lblk)
  have hvm_len : vm.length = m * Lblk := by rw [List.length_take, min_eq_left hmL_le]
  have hvm_take : ∀ k ≤ m, vm.take (k * Lblk) = z.take (k * Lblk) := fun k hk => by
    rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hk)]
  -- Helper: `z4Q` norm bound at any prefix `z.take (r * Lblk)` with `r ≤ m` and no override hit `< r`
  have hQ_bound : ∀ (r : ℕ), r ≤ m →
      (∀ k < r, ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk))) →
      ‖∏ k ∈ range r, z4bA Lblk bblk T0 f st ov σu σ w (z.take (k * Lblk))
          ((z.take ((k + 1) * Lblk)).drop (k * Lblk))‖ ≤
        dpow (d - 1) ((1 - lam / 2) * ((r * Lblk : ℕ) : ℝ)) ∧
      ((∀ k < r, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = true) →
        ‖(∏ k ∈ range r, z4bA Lblk bblk T0 f st ov σu σ w (z.take (k * Lblk))
            ((z.take ((k + 1) * Lblk)).drop (k * Lblk))) -
          ((∏ k ∈ range r, bA Lblk (promAt T0 st) ov σu σ (z.take (k * Lblk))
            ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℝ) : ℂ)‖ ≤
          6912 * s₀ * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z.take (r * Lblk), y] : ℝ))) := by
    intro r hrm hnoov_r
    set vr := z.take (r * Lblk)
    have hvr_len : vr.length = r * Lblk := by
      rw [List.length_take, min_eq_left (by nlinarith)]
    have hvr_take : ∀ k ≤ r, vr.take (k * Lblk) = z.take (k * Lblk) := fun k hk => by
      rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hk)]
    have hreg_r : ∀ k < r, isRegOf Lblk bblk T0 f (vr.take (k * Lblk)) = true := fun k hk => by
      rw [hvr_take k hk.le]; exact hreg_lt k (hk.trans_le hrm)
    have hreg0_r : ∀ k < r, isRegOf Lblk bblk T0 (fun _ => false) (vr.take (k * Lblk)) = true := fun k hk => by
      have h1 := hreg_r k hk
      have hno_u : ∀ u, u <+: vr.take (k * Lblk) → f u = false := by
        intro u hu
        by_contra hfu
        have hfu_t : f u = true := Bool.eq_true_of_not_eq_false hfu
        have huS : u ∈ S := by simpa [f, stoppedFn, S] using hfu_t
        have hureg : u ∈ regRootsT0 Lblk bblk T0 := (Finset.mem_filter.mp huS).1
        have h0 := isRegOf_no_prefix_stopped h1 u hureg hu
        rw [hfu_t] at h0; exact Bool.noConfusion h0
      rw [← isRegOf_eq_of_no_stopped T0 f hno_u]; exact h1
    have hact_r : ∀ k < r, P8.Active ov (vr.take (k * Lblk)) := by
      intro k hk a' pa' heq hpre
      obtain ⟨_, ⟨m', hm'1, ha'len, _⟩⟩ := hov a' pa' heq
      have hkl : (vr.take (k * Lblk)).length = k * Lblk := by
        rw [List.length_take, hvr_len, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
      have hle := hpre.length_le; rw [ha'len, hkl] at hle
      have hm'_le : m' ≤ k := Nat.le_of_mul_le_mul_right (by omega : m' * Lblk ≤ k * Lblk) (by omega)
      have hlt_r : m' - 1 < r := by omega
      have hne := hnoov_r (m' - 1) hlt_r
      apply hne
      rw [heq, Option.map_some, show m' - 1 + 1 = m' by omega]
      congr 1
      have hpre_z : a' <+: z := hpre.trans ((List.take_prefix _ vr).trans (List.take_prefix _ z))
      have e := List.prefix_iff_eq_take.mp hpre_z
      rw [ha'len] at e; exact e
    have hq := z4Q_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st ov σu σ hs hov hw vr r hvr_len hreg_r hreg0_r hact_r
    dsimp only at hq
    -- Rewrite `z4Q` and `k3Q` to the explicit `∏ k ∈ range r` products
    have hzQ_eq : z4Q Lblk bblk T0 f st ov σu σ w vr =
        ∏ k ∈ range r, z4bA Lblk bblk T0 f st ov σu σ w (z.take (k * Lblk))
          ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) := by
      have h1 : z4Q Lblk bblk T0 f st ov σu σ w vr =
          ∏ k ∈ Ico 0 r, z4bA Lblk bblk T0 f st ov σu σ w (vr.take (k * Lblk))
            ((vr.take ((k + 1) * Lblk)).drop (k * Lblk)) := by
        have hexp : ∀ (fuel t0 : ℕ), t0 ≤ r → r - t0 < fuel →
            z4expQ Lblk bblk T0 f st ov σu σ w fuel (vr.take (t0 * Lblk)) vr =
              ∏ k ∈ Ico t0 r, z4bA Lblk bblk T0 f st ov σu σ w (vr.take (k * Lblk))
                ((vr.take ((k + 1) * Lblk)).drop (k * Lblk)) := by
          intro fuel; induction fuel with
          | zero => intro t0 _ hlt; omega
          | succ fuel ih =>
            intro t0 ht0 hlt
            by_cases he : t0 = r
            · subst he; rw [← hvr_len, List.take_length, z4expQ, if_pos rfl, Finset.Ico_self, Finset.prod_empty]
            · have ht0_lt : t0 < r := by omega
              have hlen_t0 : (vr.take (t0 * Lblk)).length = t0 * Lblk := by
                rw [List.length_take, hvr_len, min_eq_left (Nat.mul_le_mul_right Lblk ht0)]
              have hne : vr.take (t0 * Lblk) ≠ vr := fun h0 => by
                have := congrArg List.length h0; rw [hlen_t0, hvr_len] at this
                have := Nat.mul_lt_mul_of_pos_right ht0_lt (show 0 < Lblk by omega); omega
              have hcond : vr.take (t0 * Lblk) <+: vr ∧ isRegOf Lblk bblk T0 f (vr.take (t0 * Lblk)) = true ∧
                  (vr.take (t0 * Lblk)).length + Lblk ≤ vr.length := by
                refine ⟨List.take_prefix _ _, hreg_r t0 ht0_lt, ?_⟩
                rw [hlen_t0, hvr_len, show t0 * Lblk + Lblk = (t0 + 1) * Lblk by ring]
                exact Nat.mul_le_mul_right Lblk ht0_lt
              rw [z4expQ, if_neg hne, if_pos hcond, hlen_t0, show t0 * Lblk + Lblk = (t0 + 1) * Lblk by ring,
                ih (t0 + 1) ht0_lt (by omega)]
              have hins : insert t0 (Ico (t0 + 1) r) = Ico t0 r := by
                ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
              rw [← hins, Finset.prod_insert (by simp)]
        unfold z4Q
        have hr_le_vr : r ≤ vr.length := by rw [hvr_len]; exact Nat.le_mul_of_pos_right r (by omega)
        have := hexp (vr.length + 1) 0 (Nat.zero_le _) (by omega)
        simpa using this
      rw [h1, Nat.Ico_zero_eq_range]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkr := Finset.mem_range.mp hk
      rw [hvr_take k hkr.le, hvr_take (k + 1) hkr]
    have hkQ_eq : (k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ vr : ℂ) =
        ((∏ k ∈ range r, bA Lblk (promAt T0 st) ov σu σ (z.take (k * Lblk))
          ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℝ) : ℂ) := by
      rw [k3Q_prod Lblk hL1 (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ vr r hvr_len hreg0_r]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkr := Finset.mem_range.mp hk
      rw [hvr_take k hkr.le, hvr_take (k + 1) hkr]
    rw [hzQ_eq, hkQ_eq, hvr_len] at hq
    exact ⟨hq.1, fun _ => hq.2⟩
  -- Check whether an override hits strictly before block `m`
  by_cases hov_hit : ∃ k < m, ov.map Prod.fst = some (z.take ((k + 1) * Lblk))
  · set k0 := Nat.find hov_hit
    have hk0_lt : k0 < m := (Nat.find_spec hov_hit).1
    have hk0_ov : ov.map Prod.fst = some (z.take ((k0 + 1) * Lblk)) := (Nat.find_spec hov_hit).2
    have hnoov_k0 : ∀ k < k0, ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk)) := fun k hk =>
      fun h' => Nat.find_min hov_hit hk ⟨hk.trans hk0_lt, h'⟩
    have hk01_le : (k0 + 1) * Lblk ≤ z.length :=
      (Nat.mul_le_mul_right Lblk hk0_lt).trans hmL_le
    have hk0_le_z : k0 * Lblk ≤ z.length := (Nat.mul_le_mul_right Lblk hk0_lt.le).trans hmL_le
    have hk0_le_k0L : k0 ≤ k0 * Lblk := Nat.le_mul_of_pos_right k0 (by omega)
    have hz4_zero : z4C Lblk bblk T0 f st ov σu σ w z = 0 := by
      unfold z4C
      split_ifs with hzn
      · have hsp := z4expC_split_regular hd ε T0 f st ov σu σ w z k0 (z.length + 1) 0
          (Nat.zero_le _) hk0_le_z (by omega)
          (fun k _ hk => hreg_lt k (hk.trans hk0_lt)) (fun k _ hk => hnoov_k0 k hk)
        simp only [zero_mul, List.take_zero, Nat.sub_zero] at hsp
        rw [hsp]
        have hlen_k0 : (z.take (k0 * Lblk)).length = k0 * Lblk := by
          rw [List.length_take, min_eq_left hk0_le_z]
        obtain ⟨f', hf'⟩ : ∃ f', z.length + 1 - k0 = f' + 1 := ⟨z.length + 1 - k0 - 1, by omega⟩
        rw [hf', z4expC, if_pos (List.take_prefix _ _), if_pos (hreg_lt k0 hk0_lt),
          if_neg (by rw [hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring]; omega),
          hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring, if_pos hk0_ov, mul_zero]
      · rfl
    rw [hz4_zero, norm_zero, zero_sub, norm_neg]
    refine ⟨mul_nonneg hCz_nn (SC.Proj.dpow_nonneg _ _), ?_⟩
    by_cases hstop_z : ∃ y ∈ S, y <+: z
    · obtain ⟨y0, hy0_S, hy0_pre⟩ := hstop_z
      have hun_eq : unionLen [z, y0] = z.length := by
        have h1 := unionLen_pair_eq z y0
        have h2 : (routeE z ∩ routeE y0).card = y0.length :=
          le_antisymm (inter_card_le_right z y0)
            ((take_prefix_iff_le_inter y0 z le_rfl).mp (by rwa [List.take_length]) |> fun h' => by
              rwa [Finset.inter_comm] at h')
        omega
      have hres_le : D0.reserve hd ε h ≤ Cz4K hd ε h := by
        have h1 : 0 ≤ max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast := by
          have := CbC_nonneg hd ε; have := lastMax_nonneg hd ε; positivity
        exact (le_add_of_nonneg_left h1).trans (le_max_left _ _)
      calc _ ≤ D0.reserve hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := hk3_lam
        _ ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) := by
            rw [hun_eq]; exact mul_le_mul_of_nonneg_right hres_le (SC.Proj.dpow_nonneg _ _)
        _ ≤ Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)))
                (fun _ _ => SC.Proj.dpow_nonneg _ _) hy0_S) hCz_nn
    · -- No stopped prefix of `z`: `k3C` ALSO hits the same override at `k0` and equals `0`!
      push Not at hstop_z
      have hno_z : ∀ u, u <+: z → f u = false := fun u hu => by
        by_contra hfu; exact hstop_z u (by simpa [f, stoppedFn, S] using Bool.eq_true_of_not_eq_false hfu) hu
      have hk3_zero : k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z = 0 := by
        unfold k3C
        split_ifs with hzn
        · have hreg0_lt : ∀ k ≤ k0, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = true := by
            intro k hk
            rw [← isRegOf_eq_of_no_stopped T0 f (fun u hu => hno_z u (hu.trans (List.take_prefix _ _)))]
            exact hreg_lt k (hk.trans_lt hk0_lt)
          have hsp := expC_split_regular hd ε (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false))
            ov σu σ z k0 (z.length + 1) 0 (Nat.zero_le _) hk0_le_z (by omega)
            (fun k _ hk => hreg0_lt k hk.le) (fun k _ hk => hnoov_k0 k hk)
          simp only [zero_mul, List.take_zero, Nat.sub_zero] at hsp
          rw [hsp]
          have hlen_k0 : (z.take (k0 * Lblk)).length = k0 * Lblk := by
            rw [List.length_take, min_eq_left hk0_le_z]
          obtain ⟨f', hf'⟩ : ∃ f', z.length + 1 - k0 = f' + 1 := ⟨z.length + 1 - k0 - 1, by omega⟩
          rw [hf', expC, if_pos (List.take_prefix _ _), if_pos (hreg0_lt k0 le_rfl),
            if_neg (by rw [hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring]; omega),
            hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring, if_pos hk0_ov, mul_zero]
        · rfl
      rw [hk3_zero, Complex.ofReal_zero, norm_zero]
      exact mul_nonneg hCz_nn hSum_nn
  · -- No override hit strictly before block `m`
    push Not at hov_hit
    obtain ⟨hQm_norm, hQm_diff⟩ := hQ_bound m le_rfl hov_hit
    set Q1 : ℂ := ∏ k ∈ range m, z4bA Lblk bblk T0 f st ov σu σ w (z.take (k * Lblk))
      ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
    set Q2 : ℂ := ((∏ k ∈ range m, bA Lblk (promAt T0 st) ov σu σ (z.take (k * Lblk))
      ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℝ) : ℂ)
    have hm_le_mL : m ≤ m * Lblk := Nat.le_mul_of_pos_right m (by omega)
    have hsp_z4 : z4expC Lblk bblk T0 f st ov σu σ w (z.length + 1) [] z =
        Q1 * z4expC Lblk bblk T0 f st ov σu σ w (z.length + 1 - m) vm z := by
      have h1 := z4expC_split_regular hd ε T0 f st ov σu σ w z m (z.length + 1) 0
        (Nat.zero_le _) hmL_le (by omega) (fun k _ hk => hreg_lt k hk) (fun k _ hk => hov_hit k hk)
      simpa [Nat.Ico_zero_eq_range, Q1, vm] using h1
    obtain ⟨fm, hfm⟩ : ∃ fm, z.length + 1 - m = fm + 1 := ⟨z.length + 1 - m - 1, by omega⟩
    by_cases hstop_z : ∃ y ∈ S, y <+: z
    · -- Case 1: Some `y0 ∈ S` is a prefix of `z` ⇒ `unionLen [z, y0] = z.length`
      obtain ⟨y0, hy0_S, hy0_pre⟩ := hstop_z
      have hun_eq : unionLen [z, y0] = z.length := by
        have h1 := unionLen_pair_eq z y0
        have h2 : (routeE z ∩ routeE y0).card = y0.length :=
          le_antisymm (inter_card_le_right z y0)
            ((take_prefix_iff_le_inter y0 z le_rfl).mp (by rwa [List.take_length]) |> fun h' => by
              rwa [Finset.inter_comm] at h')
        omega
      -- Show `y0 = vm` (so `f vm = true`, `isRegOf f vm = false`)
      have hy0_reg : y0 ∈ regRootsT0 Lblk bblk T0 := (Finset.mem_filter.mp hy0_S).1
      have hy0_dvd : Lblk ∣ y0.length := (regRootsT0_sub hL1 hy0_reg).1
      set ky := y0.length / Lblk
      have hkyL : ky * Lblk = y0.length := by rw [mul_comm]; exact Nat.mul_div_cancel' hy0_dvd
      have hky_le : ky ≤ mMax := Nat.div_le_div_right hy0_pre.length_le
      have hy0_take : z.take (ky * Lblk) = y0 := by
        rw [hkyL, ← List.prefix_iff_eq_take.mp hy0_pre]
      have hy0_f : f y0 = true := by simpa [f, stoppedFn, S] using hy0_S
      have hky_nr : isRegOf Lblk bblk T0 f (z.take (ky * Lblk)) = false := by
        rw [hy0_take]
        by_contra htr
        have h1 := isRegOf_no_prefix_stopped (Bool.eq_true_of_not_eq_false htr) y0 hy0_reg (List.prefix_refl y0)
        rw [hy0_f] at h1; exact Bool.noConfusion h1
      have hm_eq_ky : m = ky := by
        apply le_antisymm
        · dsimp only [m]
          have hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = false := ⟨ky, hky_le, hky_nr⟩
          rw [dif_pos hex]; exact Nat.find_min' hex ⟨hky_le, hky_nr⟩
        · by_contra hlt; push Not at hlt
          have hvm_pre_y0 : vm <+: y0 := by
            rw [List.prefix_iff_eq_take, ← hy0_take, show vm = z.take (m * Lblk) from rfl,
              List.length_take, min_eq_left hmL_le, List.take_take,
              min_eq_left (Nat.mul_le_mul_right Lblk hlt.le)]
          have hvm_ne_y0 : vm ≠ y0 := fun h' => by
            have := congrArg List.length h'; rw [hvm_len, ← hkyL] at this
            have := Nat.mul_lt_mul_of_pos_right hlt (show 0 < Lblk by omega); omega
          have hvm_reg : vm ∈ regRootsT0 Lblk bblk T0 := by
            have h1 : vm ++ y0.drop (m * Lblk) = y0 := by
              rw [List.prefix_iff_eq_take.mp hvm_pre_y0, hvm_len, List.take_append_drop]
            exact regRootsT0_prefix_closed hL1 (by rw [hvm_len]; exact dvd_mul_left Lblk m) (h1.symm ▸ hy0_reg)
          have hvm_lay : (vm, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 Lblk bblk T0 := by
            unfold regRootsT0 at hvm_reg
            simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hvm_reg
            obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := hvm_reg; exact hp
          have hno_u : ∀ u ∈ regRootsT0 Lblk bblk T0, u <+: vm → f u = false := by
            intro u hu huv
            have huy : u <+: y0 := huv.trans hvm_pre_y0
            have hne : u ≠ y0 := fun h' => hvm_ne_y0
              (hvm_pre_y0.eq_of_length (le_antisymm hvm_pre_y0.length_le (h' ▸ huv).length_le))
            have hltW := (Finset.mem_filter.mp hy0_S).2.1.2 u hu huy hne
            have hu_notS : u ∉ S := fun huS => by
              have hge := (Finset.mem_filter.mp huS).2.2; linarith
            simp [f, stoppedFn, S, hu_notS]
          have hvm_true : isRegOf Lblk bblk T0 f vm = true := by
            unfold isRegOf SC.Phi.Layout2.inheritLayout
            rw [decide_eq_true_eq, List.mem_map]
            refine ⟨(vm, PieceKind.regular), List.mem_filter.mpr ⟨hvm_lay, ?_⟩,
              by simp [hno_u vm hvm_reg (List.prefix_refl vm)]⟩
            rw [Bool.not_eq_true', List.any_eq_false]
            intro q _
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
            rintro ⟨hfq, hqpre⟩ _
            have hqS : q.1 ∈ S := by simpa [f, stoppedFn, S] using hfq
            have hqreg : q.1 ∈ regRootsT0 Lblk bblk T0 := (Finset.mem_filter.mp hqS).1
            have := hno_u q.1 hqreg hqpre
            rw [hfq] at this; exact Bool.noConfusion this
          rcases hreg_end with hfalse | ⟨_, hltz⟩
          · rw [hvm_true] at hfalse; exact Bool.noConfusion hfalse
          · have : m * Lblk + Lblk ≤ ky * Lblk := by
              rw [show m * Lblk + Lblk = (m + 1) * Lblk by ring]
              exact Nat.mul_le_mul_right Lblk hlt
            have := hy0_pre.length_le; omega
      have hvm_eq_y0 : vm = y0 := by simpa [vm, hm_eq_ky] using hy0_take
      have hvm_nr : isRegOf Lblk bblk T0 f vm = false := by simpa [vm, hm_eq_ky] using hky_nr
      -- Now bound `‖z4C ... z‖`
      have hz4_le : ‖z4C Lblk bblk T0 f st ov σu σ w z‖ ≤
          lastMax hd ε * (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by
        unfold z4C
        split_ifs with hzn
        · rw [hsp_z4, hfm, z4expC, if_pos (List.take_prefix _ _), if_neg (by rw [hvm_nr]; simp),
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hlC_le : |lC (actT bblk T0 f st) σu σ vm (z.drop vm.length)| ≤ lastMax hd ε := by
            unfold lC; split_ifs
            · rw [abs_zero]; exact lastMax_nonneg hd ε
            · cases hsub : (actT bblk T0 f st).sub vm with
              | none => rw [abs_zero]; exact lastMax_nonneg hd ε
              | some sr =>
                obtain ⟨s0, hs0, hmx_le⟩ := promAt_sub_mx_le (shortAt bblk T0 f) st vm sr hsub
                have hs0_mx := shortAt_sub_mx_le_of_stopped T0 f vm s0 (hvm_eq_y0 ▸ hy0_f) hs0
                have hBlast : bblk + 1 ≤ Blast := by unfold D0.last Probe2Layout.Blast; omega
                exact lastC_abs_le_lastMax hd ε sr (by omega) _ _
          have hz_lt : z.length < vm.length + (bblk + 1) :=
            length_lt_of_mem_nodes_actT_stopped T0 f st (hvm_eq_y0 ▸ hy0_f) (List.take_prefix _ _) hzn
          have hBlast : bblk + 1 ≤ Blast := by unfold D0.last Probe2Layout.Blast; omega
          have hshift_z : dpow (d - 1) ((1 - lam / 2) * ((m * Lblk : ℕ) : ℝ)) ≤
              (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
            dpow_shift_Blast hd ε hlam0 hlam1 (by rw [← hvm_len]; omega)
          have hdB_nn : (0 : ℝ) ≤ (d : ℝ) ^ Blast := by positivity
          calc ‖Q1‖ * |lC (actT bblk T0 f st) σu σ vm (z.drop vm.length)|
              ≤ ((d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ))) * lastMax hd ε :=
                mul_le_mul (hQm_norm.trans hshift_z) hlC_le (abs_nonneg _)
                  (mul_nonneg hdB_nn (SC.Proj.dpow_nonneg _ _))
            _ = lastMax hd ε * (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by ring
        · rw [norm_zero]; exact mul_nonneg (mul_nonneg (lastMax_nonneg hd ε) (by positivity)) (SC.Proj.dpow_nonneg _ _)
      have hcoeff_le : lastMax hd ε * (d : ℝ) ^ Blast + D0.reserve hd ε h ≤ Cz4K hd ε h := by
        have hmax : lastMax hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_right _ _
        have h1 : lastMax hd ε * (d : ℝ) ^ Blast ≤ max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast :=
          mul_le_mul_of_nonneg_right hmax (by positivity)
        exact (add_le_add h1 le_rfl).trans (le_max_left _ _)
      refine ⟨hz4_le.trans (mul_le_mul_of_nonneg_right (by linarith [(D0.reserve_pos hd h).le]) (SC.Proj.dpow_nonneg _ _)), ?_⟩
      calc ‖z4C Lblk bblk T0 f st ov σu σ w z -
              (k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖
          ≤ ‖z4C Lblk bblk T0 f st ov σu σ w z‖ +
              ‖(k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖ := norm_sub_le _ _
        _ ≤ lastMax hd ε * (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) +
              D0.reserve hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := add_le_add hz4_le hk3_lam
        _ = (lastMax hd ε * (d : ℝ) ^ Blast + D0.reserve hd ε h) * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by ring
        _ ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) := by
            rw [hun_eq]; exact mul_le_mul_of_nonneg_right hcoeff_le (SC.Proj.dpow_nonneg _ _)
        _ ≤ Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)))
                (fun _ _ => SC.Proj.dpow_nonneg _ _) hy0_S) hCz_nn
    · -- Case 2: NO `y ∈ S` is a prefix of `z`
      push Not at hstop_z
      have hno_z : ∀ u, u <+: z → f u = false := fun u hu => by
        by_contra hfu; exact hstop_z u (by simpa [f, stoppedFn, S] using Bool.eq_true_of_not_eq_false hfu) hu
      have hreg_eq : ∀ r, r <+: z → isRegOf Lblk bblk T0 f r = isRegOf Lblk bblk T0 (fun _ => false) r :=
        fun r hr => isRegOf_eq_of_no_stopped T0 f (fun u hu => hno_z u (hu.trans hr))
      have hreg0_lt : ∀ k < m, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = true :=
        fun k hk => by rw [← hreg_eq _ (List.take_prefix _ _)]; exact hreg_lt k hk
      have hQ_diff_m := hQm_diff hreg0_lt
      have hnodes_iff : z ∈ nodes (actT bblk T0 f st) ↔ z ∈ nodes (promAt T0 st) :=
        mem_nodes_actT_iff_of_no_stopped (by omega) T0 f st z hno_z
      by_cases hzn : z ∈ nodes (actT bblk T0 f st)
      · have hzn0 : z ∈ nodes (promAt T0 st) := hnodes_iff.mp hzn
        have hsp_k3 : expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (z.length + 1) [] z =
            (∏ k ∈ range m, bA Lblk (promAt T0 st) ov σu σ (z.take (k * Lblk))
              ((z.take ((k + 1) * Lblk)).drop (k * Lblk))) *
            expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (z.length + 1 - m) vm z := by
          have h1 := expC_split_regular hd ε (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false))
            ov σu σ z m (z.length + 1) 0 (Nat.zero_le _) hmL_le (by omega)
            (fun k _ hk => hreg0_lt k hk) (fun k _ hk => hov_hit k hk)
          simpa [Nat.Ico_zero_eq_range, vm] using h1
        have hz4_eq : z4C Lblk bblk T0 f st ov σu σ w z =
            Q1 * z4expC Lblk bblk T0 f st ov σu σ w (fm + 1) vm z := by
          unfold z4C; rw [if_pos hzn, hsp_z4, hfm]
        have hk3_eq : (k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) =
            Q2 * (expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (fm + 1) vm z : ℂ) := by
          unfold k3C; rw [if_pos hzn0, hsp_k3, hfm, Complex.ofReal_mul]
        rcases hreg_end with hvm_nr | ⟨hvm_r, hz_lt_mL⟩
        · -- Subcase 2a: `vm` is an original last piece of `T0`
          have hvm_nr0 : isRegOf Lblk bblk T0 (fun _ => false) vm = false := by
            rw [← hreg_eq vm (List.take_prefix _ _)]; exact hvm_nr
          have hvm_not_reg : vm ∉ regRootsT0 Lblk bblk T0 := by
            intro hmem
            have hlay : (vm, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 Lblk bblk T0 := by
              unfold regRootsT0 at hmem
              simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hmem
              obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := hmem; exact hp
            have htr : isRegOf Lblk bblk T0 (fun _ => false) vm = true := by
              unfold isRegOf SC.Phi.Layout2.inheritLayout
              rw [decide_eq_true_eq, List.mem_map]
              exact ⟨(vm, PieceKind.regular), List.mem_filter.mpr ⟨hlay, by simp⟩, by simp⟩
            rw [htr] at hvm_nr0; exact Bool.noConfusion hvm_nr0
          have hno_below : ∀ δ, f (vm ++ δ) = false := by
            intro δ; by_contra hfd
            have hS' : vm ++ δ ∈ S := by simpa [f, stoppedFn, S] using Bool.eq_true_of_not_eq_false hfd
            have hreg' : vm ++ δ ∈ regRootsT0 Lblk bblk T0 := (Finset.mem_filter.mp hS').1
            exact hvm_not_reg (regRootsT0_prefix_closed hL1 (by rw [hvm_len]; exact dvd_mul_left Lblk m) hreg')
          have hsub_eq : (actT bblk T0 f st).sub vm = (promAt T0 st).sub vm :=
            actT_sub_eq_promAt_sub_of_no_stopped_below (by omega) T0 f st vm
              (fun u hu => hno_z u (hu.trans (List.take_prefix _ _))) hno_below
          have hlC_eq : lC (actT bblk T0 f st) σu σ vm (z.drop vm.length) =
              lC (promAt T0 st) σu σ vm (z.drop vm.length) := by
            unfold lC; rw [hsub_eq]
          have hvm_mx_le : ∀ s0, (promAt T0 st).sub vm = some s0 → s0.mx ≤ Blast := by
            intro s0 hs0
            obtain ⟨st0, hst0, hmx_s0⟩ := promAt_sub_mx_le T0 st vm s0 hs0
            have hbal_st0 : Balanced 4 st0 := hbal.sub vm hst0
            have hmn_lt : st0.mn < Lblk + bblk + 2 := by
              by_contra hge; push Not at hge
              apply hvm_not_reg
              rw [mem_regRootsT0_iff hL1 T0 vm]
              refine ⟨by rw [hvm_len]; exact dvd_mul_left Lblk m, fun k hk => ?_⟩
              have hkm : k ≤ m := by
                rw [hvm_len, Nat.mul_div_cancel _ (by omega)] at hk; exact hk
              by_cases hkeq : k = m
              · subst hkeq; rw [← hvm_len, List.take_length]; exact ⟨st0, hst0, hge⟩
              · have hkr := hreg_lt k (by omega)
                rw [← hvm_take k hkm] at hkr
                exact (regRootsT0_sub hL1 (isRegOf_mem_regRootsT0 hkr)).2
            have hmx4 : st0.mx ≤ 4 * st0.mn := hbal_st0.mx_le
            have hB : 4 * (Lblk + bblk + 1) = Blast := by unfold D0.last Probe2Layout.Blast; rfl
            omega
          have hlC_le : |lC (promAt T0 st) σu σ vm (z.drop vm.length)| ≤ lastMax hd ε := by
            unfold lC; split_ifs
            · rw [abs_zero]; exact lastMax_nonneg hd ε
            · cases hsub : (promAt T0 st).sub vm with
              | none => rw [abs_zero]; exact lastMax_nonneg hd ε
              | some s0 => exact lastC_abs_le_lastMax hd ε s0 (hvm_mx_le s0 hsub) _ _
          have hz_le_B : z.length ≤ m * Lblk + Blast := by
            obtain ⟨s0, hs0, hzd_mem⟩ : ∃ s0, (promAt T0 st).sub vm = some s0 ∧ z.drop vm.length ∈ nodes s0 := by
              have h1 : z = vm ++ z.drop vm.length := by
                rw [hvm_len]; exact (List.take_append_drop (m * Lblk) z).symm
              have hsub_nodes : ∀ (t : PTree (d - 1)) (u v : Pos (d - 1)),
                  u ++ v ∈ nodes t → ∃ s', t.sub u = some s' ∧ v ∈ nodes s' := by
                intro t; induction t with
                | leaf => intro u v h'; simp [nodes] at h'
                | node c ih =>
                  intro u v h'; cases u with
                  | nil => exact ⟨.node c, rfl, h'⟩
                  | cons i u' =>
                    simp only [List.cons_append, nodes, Finset.mem_insert, reduceCtorEq, false_or,
                      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
                      List.cons.injEq] at h'
                    obtain ⟨j, w, hw, rfl, he⟩ := h'
                    simp only [PTree.sub]
                    exact ih j u' v (he ▸ hw)
              exact hsub_nodes (promAt T0 st) vm (z.drop vm.length) (h1 ▸ hzn0)
            have hlt_mx := length_lt_mx_of_mem_nodes hzd_mem
            have hmxB := hvm_mx_le s0 hs0
            rw [List.length_drop, hvm_len] at hlt_mx
            omega
          have htail1 : z4expC Lblk bblk T0 f st ov σu σ w (fm + 1) vm z =
              (lC (promAt T0 st) σu σ vm (z.drop vm.length) : ℂ) := by
            rw [z4expC, if_pos (List.take_prefix _ _), if_neg (by rw [hvm_nr]; simp), hlC_eq]
          have htail2 : expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (fm + 1) vm z =
              lC (promAt T0 st) σu σ vm (z.drop vm.length) := by
            rw [expC, if_pos (List.take_prefix _ _), if_neg (by rw [hvm_nr0]; simp)]
          rw [hz4_eq, hk3_eq, htail1, htail2]
          have hshift_z : dpow (d - 1) ((1 - lam / 2) * ((m * Lblk : ℕ) : ℝ)) ≤
              (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
            dpow_shift_Blast hd ε hlam0 hlam1 hz_le_B
          have hshift_u : ∀ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ)) ≤
              (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
            fun y _ => dpow_unionLen_shift_Blast hd ε hlam0 hlam1 hmL_le hz_le_B
          have hdB_nn : (0 : ℝ) ≤ (d : ℝ) ^ Blast := by positivity
          refine ⟨?_, ?_⟩
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : lastMax hd ε * (d : ℝ) ^ Blast ≤ Cz4K hd ε h := by
              have hmax : lastMax hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_right _ _
              have h2 : lastMax hd ε * (d : ℝ) ^ Blast ≤ max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast :=
                mul_le_mul_of_nonneg_right hmax hdB_nn
              exact (h2.trans (le_add_of_nonneg_right (D0.reserve_pos hd h).le)).trans (le_max_left _ _)
            calc _ ≤ ((d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ))) * lastMax hd ε :=
                  mul_le_mul (hQm_norm.trans hshift_z) hlC_le (abs_nonneg _)
                    (mul_nonneg hdB_nn (SC.Proj.dpow_nonneg _ _))
              _ = (lastMax hd ε * (d : ℝ) ^ Blast) * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by ring
              _ ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 (SC.Proj.dpow_nonneg _ _)
          · rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hsum_sh : ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ)) ≤
                (d : ℝ) ^ Blast * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hshift_u
            have hs0_nn := (D0.small_pos hd h).le
            have hc2 : 6912 * s₀ * lastMax hd ε * (d : ℝ) ^ Blast ≤ Cz4K hd ε h := by
              have hmax : lastMax hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_right _ _
              have h1 : 6912 * s₀ * lastMax hd ε * (d : ℝ) ^ Blast ≤
                  6912 * s₀ * max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast := by
                have := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 6912 * s₀)
                exact mul_le_mul_of_nonneg_right this hdB_nn
              exact (h1.trans (le_add_of_nonneg_right (CbCDiff_nonneg hd ε h))).trans (le_max_right _ _)
            calc ‖Q1 - Q2‖ * |lC (promAt T0 st) σu σ vm (z.drop vm.length)|
                ≤ (6912 * s₀ * ((d : ℝ) ^ Blast * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)))) *
                    lastMax hd ε :=
                  mul_le_mul (hQ_diff_m.trans (mul_le_mul_of_nonneg_left hsum_sh (by positivity)))
                    hlC_le (abs_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hdB_nn hSum_nn))
              _ = (6912 * s₀ * lastMax hd ε * (d : ℝ) ^ Blast) *
                    ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by ring
              _ ≤ Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc2 hSum_nn
        · -- Subcase 2b: `vm` is regular and `z.length < m * Lblk + Lblk`
          have hvm_r0 : isRegOf Lblk bblk T0 (fun _ => false) vm = true := by
            rw [← hreg_eq vm (List.take_prefix _ _)]; exact hvm_r
          have hact_vm : P8.Active ov vm := by
            intro a' pa' heq hpre
            obtain ⟨_, ⟨m', hm'1, ha'len, _⟩⟩ := hov a' pa' heq
            have hle := hpre.length_le; rw [ha'len, hvm_len] at hle
            have hm'_le : m' ≤ m := Nat.le_of_mul_le_mul_right (by omega : m' * Lblk ≤ m * Lblk) (by omega)
            have hne := hov_hit (m' - 1) (by omega)
            apply hne
            rw [heq, Option.map_some, show m' - 1 + 1 = m' by omega]
            congr 1
            have e := List.prefix_iff_eq_take.mp (hpre.trans (List.take_prefix _ _))
            rw [ha'len] at e; exact e
          set γ := z.drop vm.length
          have hγ_len : γ.length < Lblk := by rw [List.length_drop, hvm_len]; omega
          have hvmγ : vm ++ γ = z := by
            rw [show vm = z.take vm.length by rw [hvm_len], List.take_append_drop]
          have hbC := z4bC_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
            T0 W θ st ov σu σ hs hov hw vm γ hvm_r hact_vm hγ_len
          dsimp only at hbC
          rw [hvmγ] at hbC
          have htail1 : z4expC Lblk bblk T0 f st ov σu σ w (fm + 1) vm z =
              z4bC Lblk bblk T0 f st ov σu σ w vm γ := by
            rw [z4expC, if_pos (List.take_prefix _ _), if_pos hvm_r, if_pos (by rw [hvm_len]; omega)]
          have htail2 : expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (fm + 1) vm z =
              bC Lblk (promAt T0 st) ov σu σ vm γ := by
            rw [expC, if_pos (List.take_prefix _ _), if_pos hvm_r0, if_pos (by rw [hvm_len]; omega)]
          rw [hz4_eq, hk3_eq, htail1, htail2]
          have hLB : Lblk ≤ Blast := by unfold D0.last Probe2Layout.Blast; omega
          have hz_le_B : z.length ≤ m * Lblk + Blast := by omega
          have hshift_z : dpow (d - 1) ((1 - lam / 2) * ((m * Lblk : ℕ) : ℝ)) ≤
              (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
            dpow_shift_Blast hd ε hlam0 hlam1 hz_le_B
          have hshift_u : ∀ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ)) ≤
              (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
            fun y _ => dpow_unionLen_shift_Blast hd ε hlam0 hlam1 hmL_le hz_le_B
          have hdB_nn : (0 : ℝ) ≤ (d : ℝ) ^ Blast := by positivity
          refine ⟨?_, ?_⟩
          · rw [norm_mul]
            have h1 : CbC hd ε * (d : ℝ) ^ Blast ≤ Cz4K hd ε h := by
              have hmax : CbC hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_left _ _
              have h2 : CbC hd ε * (d : ℝ) ^ Blast ≤ max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast :=
                mul_le_mul_of_nonneg_right hmax hdB_nn
              exact (h2.trans (le_add_of_nonneg_right (D0.reserve_pos hd h).le)).trans (le_max_left _ _)
            calc _ ≤ ((d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (z.length : ℝ))) * CbC hd ε :=
                  mul_le_mul (hQm_norm.trans hshift_z) hbC.1 (norm_nonneg _)
                    (mul_nonneg hdB_nn (SC.Proj.dpow_nonneg _ _))
              _ = (CbC hd ε * (d : ℝ) ^ Blast) * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by ring
              _ ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 (SC.Proj.dpow_nonneg _ _)
          · have hsplit_prod : Q1 * z4bC Lblk bblk T0 f st ov σu σ w vm γ -
                Q2 * (bC Lblk (promAt T0 st) ov σu σ vm γ : ℂ) =
                (Q1 - Q2) * (bC Lblk (promAt T0 st) ov σu σ vm γ : ℂ) +
                Q1 * (z4bC Lblk bblk T0 f st ov σu σ w vm γ - (bC Lblk (promAt T0 st) ov σu σ vm γ : ℂ)) := by ring
            rw [hsplit_prod]
            have hs0_nn := (D0.small_pos hd h).le
            have ht1 : ‖(Q1 - Q2) * (bC Lblk (promAt T0 st) ov σu σ vm γ : ℂ)‖ ≤
                6912 * s₀ * CbC hd ε * (d : ℝ) ^ Blast *
                  ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
              rw [norm_mul]
              have hsum_sh : ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ)) ≤
                  (d : ℝ) ^ Blast * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hshift_u
              calc _ ≤ (6912 * s₀ * ((d : ℝ) ^ Blast * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)))) *
                      CbC hd ε :=
                    mul_le_mul (hQ_diff_m.trans (mul_le_mul_of_nonneg_left hsum_sh (by positivity)))
                      hbC.2.1 (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hdB_nn hSum_nn))
                _ = _ := by ring
            have ht2 : ‖Q1 * (z4bC Lblk bblk T0 f st ov σu σ w vm γ -
                (bC Lblk (promAt T0 st) ov σu σ vm γ : ℂ))‖ ≤
                CbCDiff hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
              rw [norm_mul]
              have hprod_le : dpow (d - 1) ((1 - lam / 2) * ((m * Lblk : ℕ) : ℝ)) *
                  ∑ y ∈ S.filter (vm <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom vm [z, y] : ℝ)) ≤
                  ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
                rw [Finset.mul_sum]
                refine (Finset.sum_le_sum fun y hy => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => SC.Proj.dpow_nonneg _ _)
                have hvy : vm <+: y := (Finset.mem_filter.mp hy).2
                have hvz : vm <+: z := List.take_prefix _ _
                have hlen_add := length_add_unionLenFrom_eq hvz hvy
                calc dpow (d - 1) ((1 - lam / 2) * ((m * Lblk : ℕ) : ℝ)) *
                      dpow (d - 1) ((1 - lam) * (unionLenFrom vm [z, y] : ℝ))
                    ≤ dpow (d - 1) ((1 - lam) * (vm.length : ℝ)) *
                        dpow (d - 1) ((1 - lam) * (unionLenFrom vm [z, y] : ℝ)) := by
                      rw [hvm_len]
                      exact mul_le_mul_of_nonneg_right
                        (dpow_mono_le hd' (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
                        (SC.Proj.dpow_nonneg _ _)
                  _ = dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
                      rw [← dpow_add_eq, ← mul_add]
                      congr 2; exact_mod_cast hlen_add
              calc _ ≤ dpow (d - 1) ((1 - lam / 2) * ((m * Lblk : ℕ) : ℝ)) *
                      (CbCDiff hd ε * ∑ y ∈ S.filter (vm <+: ·),
                        dpow (d - 1) ((1 - lam) * (unionLenFrom vm [z, y] : ℝ))) :=
                    mul_le_mul hQm_norm hbC.2.2 (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
                _ = CbCDiff hd ε * (dpow (d - 1) ((1 - lam / 2) * ((m * Lblk : ℕ) : ℝ)) *
                      ∑ y ∈ S.filter (vm <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom vm [z, y] : ℝ))) := by ring
                _ ≤ CbCDiff hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                    mul_le_mul_of_nonneg_left hprod_le (CbCDiff_nonneg hd ε h)
            have hc_sum : 6912 * s₀ * CbC hd ε * (d : ℝ) ^ Blast + CbCDiff hd ε ≤ Cz4K hd ε h := by
              have hmax : CbC hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_left _ _
              have h1 : 6912 * s₀ * CbC hd ε * (d : ℝ) ^ Blast ≤
                  6912 * s₀ * max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity)) hdB_nn
              exact (add_le_add h1 le_rfl).trans (le_max_right _ _)
            calc _ ≤ 6912 * s₀ * CbC hd ε * (d : ℝ) ^ Blast *
                    ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) +
                  CbCDiff hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                  (norm_add_le _ _).trans (add_le_add ht1 ht2)
              _ = (6912 * s₀ * CbC hd ε * (d : ℝ) ^ Blast + CbCDiff hd ε) *
                    ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by ring
              _ ≤ Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc_sum hSum_nn
      · -- `z ∉ nodes (actT)` and `z ∉ nodes (promAt)`: BOTH `z4C` and `k3C` vanish!
        have hzn0 : z ∉ nodes (promAt T0 st) := mt hnodes_iff.mpr hzn
        simp only [z4C, k3C, if_neg hzn, if_neg hzn0, Complex.ofReal_zero, sub_self, norm_zero]
        exact ⟨mul_nonneg hCz_nn (SC.Proj.dpow_nonneg _ _), mul_nonneg hCz_nn hSum_nn⟩

/-- **Linear-in-`unionLen` bound for `z4K` and `z4DO_K`** (`g = none` AND `g = some g0`, all 4
`k4case2` cases!) on ALL of `dom L₀` at any rate `lam ∈ (0, dec]` with `150 * s₀ ≤ lam * log d`. -/
theorem z4DO_K_linear_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (J : ℕ → Fin (d - 1 + 1))
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hfeas : TFeas (promAt T0 st) σu σ)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀) (g : Option ℕ) (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    ‖z4K Lblk bblk Bbuf ω g T0 J f st σu σ w z‖ ≤
      Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) ∧
    ‖z4DO_K Lblk bblk Bbuf ω g T0 J f st σu σ w z‖ ≤
      2 * Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hCz_nn : 0 ≤ Cz4K hd ε h := Cz4K_nonneg hd ε h
  have hSum_nn : 0 ≤ ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
    Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
  have hStop0 : StopOK Lblk bblk T0 (fun _ => false) := fun r hr => by simp at hr
  have hact0 : actT bblk T0 (fun _ => false) st = promAt T0 st := by
    rw [actT, shortAt_eq_self_of_all_false T0 _ (fun _ => rfl)]
  have hfeas0 : TFeas (actT bblk T0 (fun _ => false) st) σu σ := hact0 ▸ hfeas
  have hk6 := (D0.proj6 hd ε h).choose_spec.2
  have hC6 : (D0.proj6 hd ε h).choose ≤ D0.reserve hd ε h := proj6_const_le_reserve hd ε h
  have hk3_none : ∀ z', |k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z'| ≤
      D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)) := fun z' => by
    have h1 := hk6.1 T0 hbal (fun _ => false) hStop0 st σu σ hfeas0 z'
    rw [hact0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
  have hov_none : OvOK Lblk bblk T0 f none := fun _ _ h' => by cases h'
  have hC_none := z4C_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 hbal W θ st none σu σ hs hov_none hk3_none hw z
  cases g with
  | none =>
    unfold z4DO_K z4K z4KOrig
    refine ⟨hC_none.1, hC_none.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hSum_nn
  | some g0 =>
    unfold z4DO_K z4K z4KOrig k4C
    dsimp only
    cases hc : SC.Phi.K4.k4case2 Lblk bblk Bbuf ω g0 T0 J (fun p => f p = true) with
    | a =>
      have hc0 := k4case2_orig_of_eq.1 hc
      rw [hc0]; simp only [Complex.ofReal_zero, sub_self, norm_zero]
      exact ⟨mul_nonneg hCz_nn (SC.Proj.dpow_nonneg _ _), mul_nonneg (by positivity) hSum_nn⟩
    | b =>
      have hc0 := k4case2_orig_of_eq.2.1 hc
      rw [hc0]
      exact ⟨hC_none.1, hC_none.2.trans (mul_le_mul_of_nonneg_right (by linarith) hSum_nn)⟩
    | c =>
      have hc0 := k4case2_orig_of_eq.2.2.2 hc
      rw [hc0]
      set a := k4a Lblk Bbuf ω g0 J
      set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
      have hReach : Reach Lblk (isRegOf Lblk bblk T0 f) a := SC.Proj.k4c_reach hL1 hc
      have hov_c : OvOK Lblk bblk T0 f ov := fun a' pa' heq => by
        simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩; exact ⟨rfl, hReach⟩
      have hpf : (fun p : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by funext p; simp
      have hk3_c : ∀ z', |k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z'| ≤
          D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)) := fun z' => by
        have h1 := (hk6.2.2.1 T0 hbal (fun _ => false) hStop0 st σu σ hfeas0 Bbuf ω g0 J
          (by rw [hpf]; exact hc0) z').1
        rw [hact0] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
      have hC_c := z4C_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 hbal W θ st ov σu σ hs hov_c hk3_c hw z
      exact ⟨hC_c.1, hC_c.2.trans (mul_le_mul_of_nonneg_right (by linarith) hSum_nn)⟩
    | d =>
      -- `z4K = z4C none`, `z4KOrig = k3C ov` (`hc0 = .c`) and `∃ y0 ∈ S, y0 <+: a`!
      obtain ⟨hc0, k0, hk0_le, hk0_stop⟩ := k4case2_orig_of_eq.2.2.1 hc
      rw [hc0]
      set a := k4a Lblk Bbuf ω g0 J
      set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
      set y0 : Pos (d - 1) := SC.Phi.K4.chainPath J (k0 * Lblk)
      have hy0_S : y0 ∈ S := by simpa [f, stoppedFn, S] using hk0_stop
      have hy0_pre_a : y0 <+: a := by
        have h1 : k0 * Lblk ≤ la Lblk (lamK ω g0 Bbuf) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hk0_le
        have hcp : ∀ n1 n2 : ℕ, n1 ≤ n2 → SC.Phi.K4.chainPath J n1 <+: SC.Phi.K4.chainPath J n2 := by
          intro n1 n2 hle
          have htake : SC.Phi.K4.chainPath J n1 = (SC.Phi.K4.chainPath J n2).take n1 := by
            apply List.ext_getElem
            · simp [SC.Phi.K4.chainPath, min_eq_left hle]
            · intro i h1 h2
              simp [SC.Phi.K4.chainPath]
          rw [htake]; exact List.take_prefix _ _
        exact hcp _ _ h1
      have hpf : (fun p : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by funext p; simp
      have hsw := (hk6.2.2.1 T0 hbal (fun _ => false) hStop0 st σu σ hfeas0 Bbuf ω g0 J
        (by rw [hpf]; exact hc0) z).2
      rw [hact0] at hsw
      have hα_ge := alphaK5T_ge_one_sub_rate hd ε h h150
      have hlam1 : lam ≤ 1 := hlam_le.trans (by
        have hb := beta_le_tiny_log hd ε h
        have hlog := ConcreteCA1.L.log_pos_of_two_le hd
        unfold D8.decay
        change D0.beta hd ε / (4 * Real.log d) ≤ 1
        rw [div_le_one (by positivity)]; linarith)
      have hsw_y0 : |k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z -
          k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z| ≤
          D0.reserve hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) := by
        have hu_le : unionLen [z, y0] ≤ unionLen [z, a] := by
          have hsub : routeE z ∪ routeE y0 ⊆ routeE z ∪ routeE a := by
            intro p hp
            rcases Finset.mem_union.mp hp with hpz | hpy
            · exact Finset.mem_union_left _ hpz
            · obtain ⟨h1, hpre⟩ := (mem_routeE_iff y0 p).mp hpy
              exact Finset.mem_union_right _ ((mem_routeE_iff a p).mpr ⟨h1, hpre.trans hy0_pre_a⟩)
          simpa [unionLen] using Finset.card_le_card hsub
        rw [abs_sub_comm]
        calc _ ≤ (D0.proj6 hd ε h).choose * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (unionLen [z, a] : ℝ)) := by
              simpa [ov, a] using hsw
          _ ≤ D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (unionLen [z, a] : ℝ)) :=
              mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _)
          _ ≤ D0.reserve hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (dpow_mono_le hd' ?_) (D0.reserve_pos hd h).le
              calc (1 - lam) * (unionLen [z, y0] : ℝ)
                  ≤ (1 - lam) * (unionLen [z, a] : ℝ) :=
                    mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le) (by linarith)
                _ ≤ ConcreteCA1.L.alphaK5T d s₀ * (unionLen [z, a] : ℝ) :=
                    mul_le_mul_of_nonneg_right hα_ge (Nat.cast_nonneg _)
      have hres_le : D0.reserve hd ε h ≤ Cz4K hd ε h := by
        have h1 : 0 ≤ max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast := by
          have := CbC_nonneg hd ε; have := lastMax_nonneg hd ε; positivity
        exact (le_add_of_nonneg_left h1).trans (le_max_left _ _)
      refine ⟨hC_none.1, ?_⟩
      have hsplit : z4C Lblk bblk T0 f st none σu σ w z -
          (k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) =
          (z4C Lblk bblk T0 f st none σu σ w z -
            (k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) +
          ((k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z -
            k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsplit]
      have hterm2 : ‖((k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z -
          k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℝ) : ℂ)‖ ≤
          Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hsw_y0.trans ((mul_le_mul_of_nonneg_right hres_le (SC.Proj.dpow_nonneg _ _)).trans
          (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)))
              (fun _ _ => SC.Proj.dpow_nonneg _ _) hy0_S) hCz_nn))
      calc _ ≤ Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) +
            Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
            (norm_add_le _ _).trans (add_le_add hC_none.2 hterm2)
        _ = 2 * Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by ring

/-- **Linear-in-`unionLen` bound for the switch difference `z4DO_Delta`** on ALL of `dom L₀`. -/
theorem z4DO_Delta_linear_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (J : ℕ → Fin (d - 1 + 1))
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hfeas : TFeas (promAt T0 st) σu σ)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀) (g0 : ℕ) (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    ‖z4DO_Delta Lblk bblk Bbuf ω g0 T0 J f st σu σ w z‖ ≤
      4 * Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
  dsimp only
  have h1 := (z4DO_K_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 ω T0 hbal W θ J st σu σ hfeas hs hw (some g0) z).2
  have h2 := (z4DO_K_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 ω T0 hbal W θ J st σu σ hfeas hs hw none z).2
  have heq : z4DO_Delta Lblk bblk Bbuf ω g0 T0 J (stoppedFn Lblk bblk T0 W θ) st σu σ w z =
      z4DO_K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) st σu σ w z -
      z4DO_K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) st σu σ w z := by
    unfold z4DO_Delta z4Delta z4DeltaOrig z4DO_K; ring
  rw [heq]
  calc _ ≤ 2 * Cz4K hd ε h * _ + 2 * Cz4K hd ε h * _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = 4 * Cz4K hd ε h * _ := by ring

/-- Large-`g` vanishing of `z4DO_Delta` via `SCShort.switch_vanish`. -/
theorem z4DO_Delta_eq_zero_large_g (ω : ℝ) (T0 : PTree (d - 1)) {R : ℕ}
    (hR : ∀ u ∈ allPos T0, u.length ≤ R) (g0 : ℕ)
    (hg : R < la Lblk (lamK ω g0 Bbuf))
    (J : ℕ → Fin (d - 1 + 1)) (stopped st : Pos (d - 1) → Bool)
    (σu : Bool) (σ : Pos (d - 1) → Bool) (w : ℂ) (z : Pos (d - 1)) :
    z4DO_Delta Lblk bblk Bbuf ω g0 T0 J stopped st σu σ w z = 0 :=
  (SCShort.switch_vanish (d - 1) Lblk bblk Bbuf ω g0 T0 R J stopped st σu σ w z hR hg).2.2.2.1

end ShortZ4K

end CritFPTAS.CA1V2J.P16.altAgyR2
end
