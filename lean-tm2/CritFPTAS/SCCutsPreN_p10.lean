import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCTransportFinal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# CUTS-PRE node [P10] `p10`: proof of `P10Stmt` from `P10UnresStmt` (proof/cuts.md:97–105)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Matrix

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p10_aux

section matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Entrywise nonnegativity of `N_j` (`SCTransport.nbMat_walk`, `Walks.walkP_nonneg`). -/
lemma nbMat_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (x y : V) :
    0 ≤ SCTransport.nbMat G d j x y := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  rw [SCTransport.nbMat_walk hd hdeg σ j x y]
  exact Walks.walkP_nonneg σ (by omega) j x y

/-- Row-stochasticity of `N_j` (`SCTransport.nbMat_walk`, `Walks.walkP_sum`). -/
lemma nbMat_rowSum {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (x : V) :
    ∑ y, SCTransport.nbMat G d j x y = 1 := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  simp_rw [SCTransport.nbMat_walk hd hdeg σ j x]
  exact Walks.walkP_sum σ (by omega) j x

/-- Product of entrywise-nonnegative matrices is entrywise nonnegative. -/
lemma mat_mul_nonneg {α β γ : Type*} [Fintype β] {M : Matrix α β ℝ} {N : Matrix β γ ℝ}
    (hM : ∀ i k, 0 ≤ M i k) (hN : ∀ k j, 0 ≤ N k j) (i : α) (j : γ) :
    0 ≤ (M * N) i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hM i k) (hN k j)

/-- Entrywise nonnegativity of `portU`. -/
lemma portU_nonneg (d : ℕ) (p : V × Fin (d + 1)) (v : V) : 0 ≤ Walks.portU V d p v := by
  unfold Walks.portU
  split_ifs <;> positivity

/-- Semigroup factorization of the port operator: `K_{a+b} = K_a C K_b` for `a, b ≥ 1`. -/
lemma KK_add {d : ℕ} (σ : Walks.SlotLabel G d) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Walks.KK σ (a + b) =
      Walks.KK σ a * Walks.Cop (Walks.portU V d) (1 / d) (1 + 1 / d) * Walks.KK σ b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  unfold Walks.KK Walks.Kop
  have heq : a' + 1 + (b' + 1) - 1 = a' + (1 + b') := by omega
  have ha' : a' + 1 - 1 = a' := by omega
  have hb' : b' + 1 - 1 = b' := by omega
  rw [heq, ha', hb', pow_add, pow_add, pow_one]
  simp only [Matrix.mul_assoc]

/-- Dropping the single joint exclusion: `N_{a+b} ≤ ((d+1)/d) N_a N_b` entrywise (cuts.md:105). -/
lemma nbMat_add_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a b : ℕ) (x y : V) :
    SCTransport.nbMat G d (a + b) x y ≤
      ((d : ℝ) + 1) / d * (SCTransport.nbMat G d a * SCTransport.nbMat G d b) x y := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hα1 : (1 : ℝ) ≤ ((d : ℝ) + 1) / d := by rw [le_div_iff₀ hd0]; linarith
  have hαeq : (1 : ℝ) + 1 / (d : ℝ) = ((d : ℝ) + 1) / d := by field_simp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_add, SCTransport.nbMat.eq_1, Matrix.one_mul]
    exact le_mul_of_one_le_left (nbMat_nonneg hd hdeg b x y) hα1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [add_zero, SCTransport.nbMat.eq_1, Matrix.mul_one]
    exact le_mul_of_one_le_left (nbMat_nonneg hd hdeg a x y) hα1
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  have hNa : SCTransport.nbMat G d a = (Walks.portU V d)ᵀ * Walks.KK σ a * Walks.portU V d := by
    rw [SCTransport.nb_nbMat_eq_vblock σ (by omega) a]
    simp [SCTransport.nb_vblock, ha.ne']
  have hNb : SCTransport.nbMat G d b = (Walks.portU V d)ᵀ * Walks.KK σ b * Walks.portU V d := by
    rw [SCTransport.nb_nbMat_eq_vblock σ (by omega) b]
    simp [SCTransport.nb_vblock, hb.ne']
  have hNab : SCTransport.nbMat G d (a + b) =
      (Walks.portU V d)ᵀ * Walks.KK σ (a + b) * Walks.portU V d := by
    rw [SCTransport.nb_nbMat_eq_vblock σ (by omega) (a + b)]
    simp [SCTransport.nb_vblock, ha.ne']
  have hdecomp : SCTransport.nbMat G d (a + b) =
      (((d : ℝ) + 1) / d) • (SCTransport.nbMat G d a * SCTransport.nbMat G d b) -
        (1 / (d : ℝ)) •
          ((Walks.portU V d)ᵀ * Walks.KK σ a * Walks.KK σ b * Walks.portU V d) := by
    rw [hNab, hNa, hNb, KK_add σ ha hb, Walks.Cop, ← hαeq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc]
  have hsub0 : 0 ≤ ((Walks.portU V d)ᵀ * Walks.KK σ a * Walks.KK σ b * Walks.portU V d) x y := by
    have hUT : ∀ v p, 0 ≤ (Walks.portU V d)ᵀ v p := fun v p => portU_nonneg d p v
    have hKa : ∀ p q, 0 ≤ Walks.KK σ a p q := Walks.KK_nonneg σ (by omega) a
    have hKb : ∀ p q, 0 ≤ Walks.KK σ b p q := Walks.KK_nonneg σ (by omega) b
    exact mat_mul_nonneg
      (mat_mul_nonneg (mat_mul_nonneg hUT hKa) hKb) (portU_nonneg d) x y
  rw [hdecomp, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have : 0 ≤ (1 / (d : ℝ)) *
      ((Walks.portU V d)ᵀ * Walks.KK σ a * Walks.KK σ b * Walks.portU V d) x y :=
    mul_nonneg (by positivity) hsub0
  linarith

/-- Jensen's inequality for the row-stochastic matrix `N_l` and `t ↦ t^s`, `s ≥ 1` (cuts.md:105). -/
lemma nbMat_mulVec_rpow_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 1 ≤ s) (l : ℕ) (g : V → ℝ) (hg : ∀ y, 0 ≤ g y) (x : V) :
    (SCTransport.nbMat G d l *ᵥ g) x ^ s ≤ ∑ y, SCTransport.nbMat G d l x y * g y ^ s := by
  have h := (convexOn_rpow hs).map_sum_le
    (t := Finset.univ) (w := fun y => SCTransport.nbMat G d l x y) (p := g)
    (fun y _ => nbMat_nonneg hd hdeg l x y)
    (nbMat_rowSum hd hdeg l x)
    (fun y _ => Set.mem_Ici.2 (hg y))
  simpa only [Matrix.mulVec, dotProduct, smul_eq_mul] using h

end matrix

end p10_aux

/-- **[P10]**. -/
theorem p10_proof {d : ℕ} (hd : 2 ≤ d) (hu : P10UnresStmt d) : P10Stmt d := by
  intro s hs c₁ C₁ K hc₁ hK
  obtain ⟨Cu, hCu, hU⟩ := hu s hs
  set B : ℕ := ⌈c₁⌉₊ with hB_def
  obtain ⟨CB, hCB, hQ3⟩ := SCTransport.q3 hd B
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set α : ℝ := ((d : ℝ) + 1) / d with hα_def
  have hα0 : 0 ≤ α := by positivity
  refine ⟨α ^ s * CB * K * Cu / c₁, by positivity, ?_⟩
  intro V _ _ G _ hdeg A R hR f
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hs0 : (0 : ℝ) < s := by linarith
  set a : ℕ := ⌈c₁ * (R : ℝ)⌉₊ with ha_def
  set b : ℕ := ⌊C₁ * (R : ℝ)⌋₊ with hb_def
  set Sret : Finset V :=
    A.filter (fun x => x ∉ SCTransport.Hset G d K (1 / (R : ℝ)) A) with hSret_def
  have hRHS0 : 0 ≤ α ^ s * CB * K * Cu / c₁ / (R : ℝ) * ∑ x, |f x| ^ s := by
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg (f x)) s
  -- Empty `j`-range gives `0`.
  by_cases hab : a ≤ b
  · -- Nonempty `j`-range: `a ≤ b`.
    have : Nonempty ↥(Icc a b) := ⟨⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩⟩
    set M : V → ℝ := fun y =>
      (range (b + 1)).sup' nonempty_range_add_one
        (fun j => (SCTransport.nbMat G d j *ᵥ (fun z => |f z|)) y) with hM_def
    have hM0 : ∀ y, 0 ≤ M y := by
      intro y
      have h0mem : 0 ∈ range (b + 1) := Finset.mem_range.2 (Nat.succ_pos b)
      have h0le : (SCTransport.nbMat G d 0 *ᵥ (fun z => |f z|)) y ≤ M y :=
        Finset.le_sup' (f := fun j => (SCTransport.nbMat G d j *ᵥ (fun z => |f z|)) y) h0mem
      have h0nn : 0 ≤ (SCTransport.nbMat G d 0 *ᵥ (fun z => |f z|)) y :=
        Finset.sum_nonneg fun z _ => mul_nonneg (p10_aux.nbMat_nonneg hd hdeg 0 y z) (abs_nonneg _)
      exact h0nn.trans h0le
    -- Step 1: pointwise dominance `0 ≤ nbMaxR x ≤ α * (N_l M) x` for all `l ≤ a`.
    have hnb0 : ∀ x, 0 ≤ nbMaxR G d f c₁ C₁ R x := by
      intro x
      unfold nbMaxR
      have hbdd : BddAbove (Set.range (fun j : ↥(Icc a b) =>
          (SCTransport.nbMat G d (j : ℕ) *ᵥ (fun y => |f y|)) x)) :=
        (Set.finite_range _).bddAbove
      have ha_le : (SCTransport.nbMat G d a *ᵥ (fun y => |f y|)) x ≤
          ⨆ j : ↥(Icc a b), (SCTransport.nbMat G d (j : ℕ) *ᵥ (fun y => |f y|)) x :=
        le_ciSup hbdd ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩
      have ha_nn : 0 ≤ (SCTransport.nbMat G d a *ᵥ (fun y => |f y|)) x :=
        Finset.sum_nonneg fun y _ => mul_nonneg (p10_aux.nbMat_nonneg hd hdeg a x y) (abs_nonneg _)
      exact ha_nn.trans ha_le
    have hpt : ∀ l ≤ a, ∀ x, nbMaxR G d f c₁ C₁ R x ≤ α * (SCTransport.nbMat G d l *ᵥ M) x := by
      intro l hl x
      unfold nbMaxR
      refine ciSup_le fun ⟨j, hj⟩ => ?_
      obtain ⟨haj, hjb⟩ := Finset.mem_Icc.1 hj
      set k : ℕ := j - l with hk_def
      have hj_eq : j = l + k := (Nat.add_sub_of_le (hl.trans haj)).symm
      have hk_mem : k ∈ range (b + 1) := Finset.mem_range.2 (by omega)
      calc (SCTransport.nbMat G d j *ᵥ (fun z => |f z|)) x
          = ∑ z, SCTransport.nbMat G d (l + k) x z * |f z| := by
              rw [hj_eq]; rfl
        _ ≤ ∑ z, (α * (SCTransport.nbMat G d l * SCTransport.nbMat G d k) x z) * |f z| :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
                (p10_aux.nbMat_add_le hd hdeg l k x z) (abs_nonneg _)
        _ = α * ((SCTransport.nbMat G d l * SCTransport.nbMat G d k) *ᵥ (fun z => |f z|)) x := by
              simp only [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
        _ = α * (SCTransport.nbMat G d l *ᵥ
              (SCTransport.nbMat G d k *ᵥ (fun z => |f z|))) x := by
              rw [Matrix.mulVec_mulVec]
        _ ≤ α * (SCTransport.nbMat G d l *ᵥ M) x := by
              refine mul_le_mul_of_nonneg_left ?_ hα0
              refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
                (p10_aux.nbMat_nonneg hd hdeg l x y)
              exact Finset.le_sup' (f := fun m => (SCTransport.nbMat G d m *ᵥ (fun z => |f z|)) y)
                hk_mem
    -- Step 2: raise to `s` and apply Jensen on `N_l`.
    have hpow : ∀ l ≤ a, ∀ x, nbMaxR G d f c₁ C₁ R x ^ s ≤
        α ^ s * ∑ y, SCTransport.nbMat G d l x y * M y ^ s := by
      intro l hl x
      have hNM0 : 0 ≤ (SCTransport.nbMat G d l *ᵥ M) x :=
        Finset.sum_nonneg fun y _ => mul_nonneg (p10_aux.nbMat_nonneg hd hdeg l x y) (hM0 y)
      calc nbMaxR G d f c₁ C₁ R x ^ s
          ≤ (α * (SCTransport.nbMat G d l *ᵥ M) x) ^ s :=
            Real.rpow_le_rpow (hnb0 x) (hpt l hl x) hs0.le
        _ = α ^ s * (SCTransport.nbMat G d l *ᵥ M) x ^ s := Real.mul_rpow hα0 hNM0
        _ ≤ α ^ s * ∑ y, SCTransport.nbMat G d l x y * M y ^ s :=
            mul_le_mul_of_nonneg_left (p10_aux.nbMat_mulVec_rpow_le hd hdeg hs.le l M hM0 x)
              (Real.rpow_nonneg hα0 s)
    -- Step 3: average over `l ≤ a` and apply (Q3) with `B = ⌈c₁⌉₊`.
    have ha_le_BR : a ≤ B * R := by
      rw [ha_def]
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil c₁) (Nat.cast_nonneg R)
    have havg : ∀ x, ((a + 1 : ℕ) : ℝ) * nbMaxR G d f c₁ C₁ R x ^ s ≤
        α ^ s * CB * ∑ y, SCTransport.resolv G d (1 / (R : ℝ)) x y * M y ^ s := by
      intro x
      have hsum_l : ∑ _l ∈ range (a + 1), nbMaxR G d f c₁ C₁ R x ^ s ≤
          ∑ l ∈ range (a + 1), α ^ s * ∑ y, SCTransport.nbMat G d l x y * M y ^ s :=
        Finset.sum_le_sum fun l hl => hpow l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) x
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum_l
      have hswap : ∑ l ∈ range (a + 1), ∑ y, SCTransport.nbMat G d l x y * M y ^ s =
          ∑ y, (∑ l ∈ range (a + 1), SCTransport.nbMat G d l x y) * M y ^ s := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      have hsub : range (a + 1) ⊆ range (B * R + 1) :=
        Finset.range_mono (Nat.succ_le_succ ha_le_BR)
      calc ((a + 1 : ℕ) : ℝ) * nbMaxR G d f c₁ C₁ R x ^ s
          ≤ α ^ s * ∑ y, (∑ l ∈ range (a + 1), SCTransport.nbMat G d l x y) * M y ^ s := by
            rwa [← hswap]
        _ ≤ α ^ s * ∑ y, (∑ l ∈ range (B * R + 1), SCTransport.nbMat G d l x y) * M y ^ s := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
              (Real.rpow_nonneg hα0 s)
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hM0 y) s)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
              p10_aux.nbMat_nonneg hd hdeg l x y
        _ ≤ α ^ s * ∑ y, (CB * SCTransport.resolv G d (1 / (R : ℝ)) x y) * M y ^ s := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
              (Real.rpow_nonneg hα0 s)
            exact mul_le_mul_of_nonneg_right (hQ3 V G hdeg R hR x y)
              (Real.rpow_nonneg (hM0 y) s)
        _ = α ^ s * CB * ∑ y, SCTransport.resolv G d (1 / (R : ℝ)) x y * M y ^ s := by
            simp only [mul_assoc, ← Finset.mul_sum]
    -- Step 4: sum over retained `x ∈ Sret`, apply symmetry and maximum principle.
    have hsR : (0 : ℝ) < 1 / (R : ℝ) := by positivity
    obtain ⟨-, -, hRsym⟩ := SCTransport.resolv_basic' hd G hdeg hsR
    have hSret_sub : Sret ⊆ A \ SCTransport.Hset G d K (1 / (R : ℝ)) A := by
      intro x hx
      rw [hSret_def, Finset.mem_filter] at hx
      exact Finset.mem_sdiff.2 hx
    have hmax : ∀ y, ∑ x ∈ Sret, SCTransport.resolv G d (1 / (R : ℝ)) x y ≤ K := by
      intro y
      have hm := SCTransport.maxPrinciple_ret hd G hdeg hsR hK.le A Sret hSret_sub y
      have he : (SCTransport.resolv G d (1 / (R : ℝ)) *ᵥ SCTransport.ind Sret) y =
          ∑ x ∈ Sret, SCTransport.resolv G d (1 / (R : ℝ)) x y := by
        simp only [Matrix.mulVec, dotProduct, SCTransport.ind, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun x _ => hRsym y x
      rw [← he]
      exact hm
    have htot : ((a + 1 : ℕ) : ℝ) * ∑ x ∈ Sret, nbMaxR G d f c₁ C₁ R x ^ s ≤
        α ^ s * CB * K * Cu * ∑ y, |f y| ^ s := by
      have h1 : ((a + 1 : ℕ) : ℝ) * ∑ x ∈ Sret, nbMaxR G d f c₁ C₁ R x ^ s ≤
          α ^ s * CB * ∑ y, (∑ x ∈ Sret, SCTransport.resolv G d (1 / (R : ℝ)) x y) * M y ^ s := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ Sret, ((a + 1 : ℕ) : ℝ) * nbMaxR G d f c₁ C₁ R x ^ s
            ≤ ∑ x ∈ Sret, α ^ s * CB * ∑ y, SCTransport.resolv G d (1 / (R : ℝ)) x y * M y ^ s :=
              Finset.sum_le_sum fun x _ => havg x
          _ = α ^ s * CB * ∑ x ∈ Sret, ∑ y, SCTransport.resolv G d (1 / (R : ℝ)) x y * M y ^ s := by
              rw [← Finset.mul_sum]
          _ = α ^ s * CB * ∑ y, (∑ x ∈ Sret, SCTransport.resolv G d (1 / (R : ℝ)) x y) * M y ^ s := by
              congr 1
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      have h2 : ∑ y, (∑ x ∈ Sret, SCTransport.resolv G d (1 / (R : ℝ)) x y) * M y ^ s ≤
          K * ∑ y, M y ^ s := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hmax y) (Real.rpow_nonneg (hM0 y) s)
      have h3 : ∑ y, M y ^ s ≤ Cu * ∑ y, |f y| ^ s := hU V G hdeg f b
      calc ((a + 1 : ℕ) : ℝ) * ∑ x ∈ Sret, nbMaxR G d f c₁ C₁ R x ^ s
          ≤ α ^ s * CB * (K * ∑ y, M y ^ s) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.rpow_nonneg hα0 s) hCB))
        _ ≤ α ^ s * CB * (K * (Cu * ∑ y, |f y| ^ s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK.le)
              (mul_nonneg (Real.rpow_nonneg hα0 s) hCB)
        _ = α ^ s * CB * K * Cu * ∑ y, |f y| ^ s := by ring
    -- Step 5: divide by `c₁ * R ≤ a + 1`.
    have hcR_le : c₁ * (R : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
      have : c₁ * (R : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have hsum0 : 0 ≤ ∑ x ∈ Sret, nbMaxR G d f c₁ C₁ R x ^ s :=
      Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hnb0 x) s
    have hmul : (c₁ * (R : ℝ)) * ∑ x ∈ Sret, nbMaxR G d f c₁ C₁ R x ^ s ≤
        α ^ s * CB * K * Cu * ∑ y, |f y| ^ s :=
      (mul_le_mul_of_nonneg_right hcR_le hsum0).trans htot
    have hcR_pos : 0 < c₁ * (R : ℝ) := mul_pos hc₁ hRpos
    calc ∑ x ∈ Sret, nbMaxR G d f c₁ C₁ R x ^ s
        ≤ (α ^ s * CB * K * Cu * ∑ y, |f y| ^ s) / (c₁ * (R : ℝ)) :=
          (le_div_iff₀' hcR_pos).2 hmul
      _ = α ^ s * CB * K * Cu / c₁ / (R : ℝ) * ∑ y, |f y| ^ s := by ring
  · -- Empty `j`-range: `nbMaxR = 0`.
    have hemp : IsEmpty ↥(Icc a b) := by
      refine ⟨fun ⟨j, hj⟩ => hab ?_⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
      exact h1.trans h2
    have hzero : ∀ x, nbMaxR G d f c₁ C₁ R x = 0 := by
      intro x
      unfold nbMaxR
      rw [iSup, Set.range_eq_empty, Real.sSup_empty]
    have hLHS : ∑ x ∈ Sret, nbMaxR G d f c₁ C₁ R x ^ s = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hzero x, Real.zero_rpow (ne_of_gt hs0)]
    rw [hLHS]
    exact hRHS0

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p10_proof
