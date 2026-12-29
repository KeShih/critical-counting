import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCTransportFinal
import CritFPTAS.WalksLostB
import CriticalCounting.HardCore.Geometry.Paths

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels
open CritFPTAS.SCCutsPre (Cut)

private def normY {V : Type} {d : ℕ} {ι : Type} (F : NPRows V d ι) (i : ι) : ℕ :=
  (F.yR i).length - 1

private def normArm {V : Type} {d : ℕ} {ι : Type} (F : NPRows V d ι) (i : ι)
    (T : Cut V d) (b : List (Fin (d + 1))) : List V :=
  F.yR i ++ (SCCutsPre.route d T b).tail

private def normS {V : Type} {d : ℕ} {ι : Type} (F : NPRows V d ι) (i : ι)
    (ct C0 C1 : ℝ) (r : ℕ) : Finset ℕ :=
  Icc (normY F i + ⌈ct * r - C0⌉₊) (normY F i + ⌈C1 * r⌉₊)

private def normQ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (F : NPRows V d ι) (i : ι)
    (ct C0 C1 : ℝ) (r : ℕ) (z : V) : ℝ :=
  ∑ s ∈ normS F i ct C0 C1 r, armT G d v (F.pos i) s z

private lemma norm_route_injOn {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) :
    Set.InjOn (SCCutsPre.route d T) ((T.S ∪ T.P : Finset _) : Set _) := by
  intro γ₁ hγ₁ γ₂ hγ₂ heq
  induction γ₁ using List.reverseRecOn generalizing γ₂ with
  | nil =>
    have h := congrArg List.length heq
    simp [SCCutsPre.length_route] at h
    exact h.symm
  | append_singleton δ₁ i₁ ih =>
    have hγ₂ne : γ₂ ≠ [] := by
      intro h
      subst h
      have h := congrArg List.length heq
      simp [SCCutsPre.length_route] at h
    rw [← List.dropLast_append_getLast hγ₂ne] at hγ₂ heq ⊢
    set δ₂ := γ₂.dropLast
    set i₂ := γ₂.getLast hγ₂ne
    have hlen : (SCCutsPre.route d T δ₁).length = (SCCutsPre.route d T δ₂).length := by
      have h := congrArg List.length heq
      simp [SCCutsPre.length_route] at h
      simp [SCCutsPre.length_route, h]
    rw [SCCutsPre.route_concat, SCCutsPre.route_concat] at heq
    obtain ⟨hroute, hlab⟩ := List.append_inj heq hlen
    have hδ₁ : δ₁ ∈ T.S := SCCutsPre.dropLast_mem_S hT hγ₁
    have hδ₂ : δ₂ ∈ T.S := SCCutsPre.dropLast_mem_S hT hγ₂
    have hδ : δ₁ = δ₂ :=
      ih (Finset.mem_union_left _ hδ₁) (Finset.mem_union_left _ hδ₂) hroute
    rw [← hδ] at hγ₂ hlab ⊢
    have hlab' : T.lab (δ₁ ++ [i₁]) = T.lab (δ₁ ++ [i₂]) := by simpa using hlab
    have hi : i₁ = i₂ := hT.kids_inj δ₁ i₁ i₂ hγ₁ hγ₂ hlab'
    rw [hi]

private lemma norm_arm_length {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type} (F : NPRows V d ι) (i : ι)
    (T : Cut V d) (b : List (Fin (d + 1))) (hy : 1 ≤ (F.yR i).length) :
    (normArm F i T b).length = (normY F i + b.length) + 1 := by
  rw [normArm, List.length_append, List.length_tail, SCCutsPre.length_route]
  unfold normY
  omega

private lemma norm_arm_getLast {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type} (F : NPRows V d ι) (i : ι)
    (T : Cut V d) (b : List (Fin (d + 1)))
    (hy : (F.yR i).getLast? = some (T.lab [])) :
    (normArm F i T b).getLast? = some (T.lab b) := by
  by_cases ht : (SCCutsPre.route d T b).tail = []
  · have hb : b = [] := by
      have hlen : (SCCutsPre.route d T b).tail.length = 0 := by rw [ht]; rfl
      rw [List.length_tail, SCCutsPre.length_route] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst b
    rw [normArm, SCCutsPre.route_nil]
    simpa using hy
  · rw [normArm, List.getLast?_append_of_ne_nil _ ht]
    have he : (SCCutsPre.route d T b).tail.getLast? =
        (SCCutsPre.route d T b).getLast? := by
      generalize SCCutsPre.route d T b = l at ht ⊢
      cases l with
      | nil => simp at ht
      | cons a t =>
        cases t with
        | nil => simp at ht
        | cons c u => simp
    rw [he, SCCutsPre.route_getLast?]

private lemma norm_frontier_bound {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (F : NPRows V d ι) (i : ι)
    (ct C0 C1 : ℝ) (r : ℕ) (T : Cut V d) (z : V)
    (hy : 1 ≤ (F.yR i).length)
    (harm : ∀ b ∈ T.P, IsLvArm G v (F.pos i) (normArm F i T b))
    (hlast : ∀ b ∈ T.P, (normArm F i T b).getLast? = some (T.lab b))
    (hinj : Set.InjOn (normArm F i T) (T.P : Set _))
    (hwin : LeafWin T (ct * r - C0) (C1 * r)) :
    F.u i * (∑ b ∈ T.P.filter (fun b => T.lab b = z), ((d : ℝ)⁻¹) ^ b.length) ≤
      normQ G v F i ct C0 C1 r z := by
  classical
  let L := T.P.filter (fun b => T.lab b = z)
  let S := normS F i ct C0 C1 r
  have hmaps : ∀ b ∈ L, normY F i + b.length ∈ S := by
    intro b hb
    obtain ⟨hbP, hbz⟩ := Finset.mem_filter.1 hb
    obtain ⟨hlo, hhi⟩ := hwin.1 b hbP
    apply Finset.mem_Icc.2
    constructor
    · exact Nat.add_le_add_left (Nat.ceil_le.2 hlo) _
    · exact Nat.add_le_add_left (by exact_mod_cast hhi.trans (Nat.le_ceil _)) _
  have hbase : (∑ b ∈ L, ((d : ℝ)⁻¹) ^ (normY F i + b.length)) ≤
      ∑ s ∈ S, armT G d v (F.pos i) s z := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun s hs => ?_
    let B := L.filter (fun b => normY F i + b.length = s)
    let A := (arms G v (F.pos i) s).filter (fun A => A.getLast? = some z)
    have hmap : ∀ b ∈ B, normArm F i T b ∈ A := by
      intro b hb
      obtain ⟨hbL, hbs⟩ := Finset.mem_filter.1 hb
      obtain ⟨hbP, hbz⟩ := Finset.mem_filter.1 hbL
      apply Finset.mem_filter.2
      constructor
      · apply (mem_arms G).2
        refine ⟨harm b hbP, ?_⟩
        rw [norm_arm_length F i T b hy, hbs]
      · rw [hlast b hbP, hbz]
    have hinj' : Set.InjOn (normArm F i T) (B : Set _) := by
      apply hinj.mono
      intro b hb
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1
    have hc : B.card ≤ A.card := Finset.card_le_card_of_injOn _ hmap hinj'
    have hBw : (∑ b ∈ B, ((d : ℝ)⁻¹) ^ (normY F i + b.length)) =
        (B.card : ℝ) * ((d : ℝ)⁻¹) ^ s := by
      calc
        (∑ b ∈ B, ((d : ℝ)⁻¹) ^ (normY F i + b.length)) =
            ∑ _b ∈ B, ((d : ℝ)⁻¹) ^ s := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [(Finset.mem_filter.1 hb).2]
        _ = (B.card : ℝ) * ((d : ℝ)⁻¹) ^ s := by simp [nsmul_eq_mul]
    change (∑ b ∈ B, ((d : ℝ)⁻¹) ^ (normY F i + b.length)) ≤ armT G d v (F.pos i) s z
    rw [hBw]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  rw [Finset.mul_sum]
  calc
    (∑ b ∈ T.P.filter (fun b => T.lab b = z),
        F.u i * ((d : ℝ)⁻¹) ^ b.length) =
        ∑ b ∈ L, ((d : ℝ)⁻¹) ^ (normY F i + b.length) := by
      apply Finset.sum_congr rfl
      intro b _hb
      simp only [NPRows.u, normY, pow_add]
    _ ≤ ∑ s ∈ S, armT G d v (F.pos i) s z := hbase
    _ = normQ G v F i ct C0 C1 r z := rfl

private lemma normQ_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (F : NPRows V d ι) (i : ι)
    (ct C0 C1 : ℝ) (r : ℕ) (z : V) : 0 ≤ normQ G v F i ct C0 C1 r z :=
  Finset.sum_nonneg fun _ _ => armT_nonneg G d v _ _ _

private lemma norm_route_head_tail {V : Type} {d : ℕ} (T : Cut V d)
    (b : List (Fin (d + 1))) :
    SCCutsPre.route d T b = T.lab [] :: (SCCutsPre.route d T b).tail := by
  cases b <;> rfl

private lemma norm_arm_injOn_of_cut {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : NPRows V d ι) (i : ι)
    {x : V} {pre : Option V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T) :
    Set.InjOn (normArm F i T) (T.P : Set _) := by
  intro b₁ hb₁ b₂ hb₂ heq
  apply norm_route_injOn hT (Finset.mem_union_right _ hb₁) (Finset.mem_union_right _ hb₂)
  obtain ⟨-, ht⟩ := List.append_inj heq (rfl : (F.yR i).length = (F.yR i).length)
  rw [norm_route_head_tail T b₁, norm_route_head_tail T b₂, ht]

private lemma norm_qW_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (N K CB : ℕ)
    (ct C0 C1 : ℝ) (g r : ℕ) (F : NPRows V d ι) (i : ι)
    (hrow : NPRowOK G d v N K CB ct C0 C1 g r F i) (z : V) :
    F.u i * qW d (F.a i) (F.T₁ i) (F.T₂ i) z ≤ 2 * normQ G v F i ct C0 C1 r z := by
  classical
  rcases hrow with ⟨hpos, hpair, hyhead, hylast, hydrop, hylen, harm₁, harm₂⟩
  rcases hpair with ⟨hadj, hT₁, hT₂, hgeo, hshort, hbal₁, hbal₂, hw₁, hw₂⟩
  have hy : 1 ≤ (F.yR i).length := by
    by_contra h
    have : (F.yR i).length = 0 := by omega
    have : F.yR i = [] := List.eq_nil_of_length_eq_zero this
    simp [this] at hyhead
  have hlast₂ : ∀ b ∈ (F.T₂ i).P, (normArm F i (F.T₂ i) b).getLast? =
      some ((F.T₂ i).lab b) := fun b _ => norm_arm_getLast F i _ b hylast
  have hroot₁ : (F.yR i).getLast? = some ((F.T₁ i).lab []) := by
    rcases hT₁ with hc | hp
    · have he := hshort.2.2 [] (Finset.mem_union_left _ hc.root_mem)
      rw [he]
      exact hylast
    · rw [hp.2.2]
      exact hylast
  have hlast₁ : ∀ b ∈ (F.T₁ i).P, (normArm F i (F.T₁ i) b).getLast? =
      some ((F.T₁ i).lab b) := fun b _ => norm_arm_getLast F i _ b hroot₁
  have hinj₂ : Set.InjOn (normArm F i (F.T₂ i)) ((F.T₂ i).P : Set _) :=
    norm_arm_injOn_of_cut G F i hT₂
  have hinj₁ : Set.InjOn (normArm F i (F.T₁ i)) ((F.T₁ i).P : Set _) := by
    rcases hT₁ with hc | hp
    · exact norm_arm_injOn_of_cut G F i hc
    · intro b₁ hb₁ b₂ hb₂ _
      have hb₁' : b₁ = [] := by simpa [hp.2.1] using hb₁
      have hb₂' : b₂ = [] := by simpa [hp.2.1] using hb₂
      rw [hb₁', hb₂']
  have h₁ := norm_frontier_bound G v F i ct C0 C1 r (F.T₁ i) z hy harm₁ hlast₁ hinj₁ hw₁
  have h₂ := norm_frontier_bound G v F i ct C0 C1 r (F.T₂ i) z hy harm₂ hlast₂ hinj₂ hw₂
  by_cases hza : z = F.a i
  · simp only [qW, if_pos hza, mul_zero]
    exact mul_nonneg (by norm_num) (normQ_nonneg G v F i ct C0 C1 r z)
  · rw [qW, if_neg hza, mul_add]
    exact (add_le_add h₁ h₂).trans_eq (two_mul _).symm

private lemma normQ_row {d : ℕ} (hd : 2 ≤ d) (hRow : N6RowStmt d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x ≤ d + 1) (v : ℕ → V) {ι : Type} (F : NPRows V d ι) (i : ι)
    (ct C0 C1 : ℝ) (r : ℕ) :
    ∑ z, normQ G v F i ct C0 C1 r z ≤
      (⌈C1 * r⌉₊ + 1 : ℕ) * (((d : ℝ) + 1) / d) := by
  classical
  have hα : 0 ≤ ((d : ℝ) + 1) / d := by positivity
  calc
    (∑ z, normQ G v F i ct C0 C1 r z) =
        ∑ s ∈ normS F i ct C0 C1 r, ∑ z, armT G d v (F.pos i) s z := by
      change (∑ z, ∑ s ∈ normS F i ct C0 C1 r, armT G d v (F.pos i) s z) = _
      rw [Finset.sum_comm]
    _ ≤ ∑ _s ∈ normS F i ct C0 C1 r, ((d : ℝ) + 1) / d := by
      exact Finset.sum_le_sum fun s _ => hRow V G hdeg v (F.pos i) s
    _ = ((normS F i ct C0 C1 r).card : ℝ) * (((d : ℝ) + 1) / d) := by
      simp [nsmul_eq_mul]
    _ ≤ (⌈C1 * r⌉₊ + 1 : ℕ) * (((d : ℝ) + 1) / d) := by
      apply mul_le_mul_of_nonneg_right _ hα
      have hc : (normS F i ct C0 C1 r).card ≤ ⌈C1 * r⌉₊ + 1 := by
        simp only [normS, Nat.card_Icc]
        omega
      exact_mod_cast hc

private lemma norm_sum_rows_le_mult {ι : Type} [DecidableEq ι] (J : Finset ι) (pos : ι → ℕ)
    (m0 : ℕ) (hm : ∀ p, (J.filter (fun i => pos i = p)).card ≤ m0)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ i ∈ J, f (pos i) ≤ (m0 : ℝ) * ∑ p ∈ J.image pos, f p := by
  classical
  have hmaps : ∀ i ∈ J, pos i ∈ J.image pos := fun i hi => Finset.mem_image_of_mem pos hi
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  calc
    (∑ i ∈ J.filter (fun i => pos i = p), f (pos i)) =
        ∑ _i ∈ J.filter (fun i => pos i = p), f p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    _ = ((J.filter (fun i => pos i = p)).card : ℝ) * f p := by simp [nsmul_eq_mul]
    _ ≤ (m0 : ℝ) * f p := mul_le_mul_of_nonneg_right (by exact_mod_cast hm p) (hf p)

private def normH (Cm : ℕ) (ct C0 β cH : ℝ) (r : ℕ) : ℕ :=
  min (⌈β * r - cH⌉₊ / (2 * Cm) - 1) ⌈ct * r - C0⌉₊

private lemma norm_aMinus_one {V : Type} (G : SimpleGraph V) (v : ℕ → V) (i : ℕ) :
    (1 : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v i := by
  classical
  unfold SC.Phi.Geo3.aMinus SC.Phi.Geo3.aOf
  split_ifs with h
  · exact_mod_cast (Nat.find_spec h).1
  · exact le_top

private lemma norm_cap_radius {Cm A : ℕ} (hCm : 1 ≤ Cm) (a : ℕ∞) (ha : 1 ≤ a)
    (hcap : (A : ℕ∞) ≤ Probe3LEVELS.capH Cm a) :
    ((2 * (A / (2 * Cm) - 1) + 1 : ℕ) : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have hn : 1 ≤ n := by exact_mod_cast ha
    have hc : A ≤ Cm * (1 + n) := by
      have h' : (A : ℕ∞) ≤ ((Cm * (1 + n) : ℕ) : ℕ∞) := by
        push_cast
        exact hcap
      exact_mod_cast h'
    by_cases hz : A / (2 * Cm) - 1 = 0
    · rw [hz]
      exact_mod_cast hn
    · have hq : 1 ≤ A / (2 * Cm) := by omega
      have hmul : Cm * (2 * (A / (2 * Cm) - 1 + 1)) ≤ Cm * (1 + n) := by
        rw [Nat.sub_add_cancel hq]
        calc
          Cm * (2 * (A / (2 * Cm))) = (2 * Cm) * (A / (2 * Cm)) := by ring
          _ ≤ A := Nat.mul_div_le _ _
          _ ≤ Cm * (1 + n) := hc
      have := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < Cm)
      norm_cast
      omega

private lemma norm_weighted_arm_sum {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : ℕ → V) {ι : Type} [DecidableEq ι]
    (F : NPRows V d ι) (J : Finset ι) (ct C0 C1 : ℝ) (r s : ℕ) (z : V)
    (m0 : ℕ) (hm : ∀ p, (J.filter (fun i => F.pos i = p)).card ≤ m0)
    (K R : ℝ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hu : ∀ i ∈ J, s ∈ normS F i ct C0 C1 r → F.u i ≤ K)
    (hcol : ∑ p ∈ J.image F.pos, armT G d v p s z ≤ R) :
    (∑ i ∈ J, if s ∈ normS F i ct C0 C1 r then F.u i * armT G d v (F.pos i) s z else 0) ≤
      K * (m0 : ℝ) * R := by
  classical
  rw [← Finset.sum_filter]
  let J0 := J.filter (fun i => s ∈ normS F i ct C0 C1 r)
  have hJ0 : J0 ⊆ J := by
    intro i hi
    exact (Finset.mem_filter.1 hi).1
  calc
    (∑ i ∈ J0, F.u i * armT G d v (F.pos i) s z) ≤
        ∑ i ∈ J0, K * armT G d v (F.pos i) s z := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hu i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2)
        (armT_nonneg G d v _ _ _)
    _ = K * ∑ i ∈ J0, armT G d v (F.pos i) s z := by rw [Finset.mul_sum]
    _ ≤ K * ((m0 : ℝ) * ∑ p ∈ J0.image F.pos, armT G d v p s z) := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply norm_sum_rows_le_mult J0 F.pos m0 (f := fun p => armT G d v p s z)
      · intro p
        apply (Finset.card_le_card ?_).trans (hm p)
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hJ0 hi.1, hi.2⟩
      · exact fun p => armT_nonneg G d v p s z
    _ ≤ K * ((m0 : ℝ) * ∑ p ∈ J.image F.pos, armT G d v p s z) := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m0)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_mono (f := F.pos) hJ0)
      exact fun _ _ _ => armT_nonneg G d v _ _ _
    _ ≤ K * (m0 : ℝ) * R := by
      calc
        K * ((m0 : ℝ) * ∑ p ∈ J.image F.pos, armT G d v p s z) ≤ K * ((m0 : ℝ) * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg m0)) hK
        _ = K * (m0 : ℝ) * R := by ring

private lemma norm_prefix_tail {V : Type} {d : ℕ} {ι : Type} (F : NPRows V d ι) (i : ι)
    (ct C0 C1 : ℝ) (r s : ℕ) (hd : 2 ≤ d) (hs : s ∈ normS F i ct C0 C1 r) :
    F.u i ≤ (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ s := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hq1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  have hsU : s ≤ normY F i + ⌈C1 * r⌉₊ := (Finset.mem_Icc.1 hs).2
  have heq : F.u i = (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (normY F i + ⌈C1 * r⌉₊) := by
    rw [NPRows.u, normY, pow_add]
    have hcancel : (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ ⌈C1 * r⌉₊ = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
    symm
    calc
      (d : ℝ) ^ ⌈C1 * r⌉₊ * (((d : ℝ)⁻¹) ^ ((F.yR i).length - 1) *
          ((d : ℝ)⁻¹) ^ ⌈C1 * r⌉₊) =
          ((d : ℝ)⁻¹) ^ ((F.yR i).length - 1) *
            ((d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ ⌈C1 * r⌉₊) := by ring
      _ = ((d : ℝ)⁻¹) ^ ((F.yR i).length - 1) := by rw [hcancel, mul_one]
  rw [heq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 hsU) (by positivity)

private lemma normQ_column {d : ℕ} (hd : 2 ≤ d) (hCol : N6ColStmt d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x ≤ d + 1) (v : ℕ → V) (N : ℕ) (hbb : IsBackbone G v N)
    {ι : Type} [DecidableEq ι] (F : NPRows V d ι) (J : Finset ι)
    (m0 Cm : ℕ) (ct C0 C1 β cH : ℝ) (r : ℕ) (hCm : 1 ≤ Cm)
    (hpos : ∀ i ∈ J, F.pos i ≤ N)
    (hcap : ∀ i ∈ J, ((⌈β * r - cH⌉₊ : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm (F.pos i))
    (hm : ∀ p, (J.filter (fun i => F.pos i = p)).card ≤ m0) (z : V) :
    ∑ i ∈ J, F.u i * normQ G v F i ct C0 C1 r z ≤
      (m0 : ℝ) * (((d : ℝ) + 1) / d) *
        (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
          (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) /
            (1 - (d : ℝ)⁻¹)) := by
  classical
  let U := ⌈C1 * r⌉₊
  let h := normH Cm ct C0 β cH r
  let A := ((d : ℝ) + 1) / d
  let q := (d : ℝ)⁻¹
  let B := ∑ i ∈ J, (normY F i + U + 1)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d))
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hS : ∀ i ∈ J, normS F i ct C0 C1 r ⊆ range B := by
    intro i hi s hs
    apply Finset.mem_range.2
    have hsU : s ≤ normY F i + U := (Finset.mem_Icc.1 hs).2
    have hle : normY F i + U + 1 ≤ B := by
      dsimp [B]
      exact Finset.single_le_sum (f := fun i => normY F i + U + 1) (fun _ _ => Nat.zero_le _) hi
    omega
  have hswap : (∑ i ∈ J, F.u i * normQ G v F i ct C0 C1 r z) =
      ∑ s ∈ range B, ∑ i ∈ J,
        if s ∈ normS F i ct C0 C1 r then F.u i * armT G d v (F.pos i) s z else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [normQ, Finset.mul_sum, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (hS i hi)]
  have hpivot : ∀ (k s : ℕ), k ≤ s →
      (∀ i ∈ J, ((2 * k + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v (F.pos i)) →
      ∑ p ∈ J.image F.pos, armT G d v p s z ≤ A * q ^ k := by
    intro k s hks ha
    apply hCol V G hdeg v N hbb k (J.image F.pos) _ s hks z
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hpos i hi, ha i hi⟩
  have hsmall : ∀ s ∈ range B, s < 2 * U →
      (∑ i ∈ J, if s ∈ normS F i ct C0 C1 r then F.u i * armT G d v (F.pos i) s z else 0) ≤
        (m0 : ℝ) * A * q ^ h := by
    intro s _ hs
    by_cases he : ∃ i ∈ J, s ∈ normS F i ct C0 C1 r
    · obtain ⟨i, hi, his⟩ := he
      have hhs : h ≤ s := by
        have hhW : h ≤ ⌈ct * r - C0⌉₊ := min_le_right _ _
        have hWs : ⌈ct * r - C0⌉₊ ≤ normY F i + ⌈ct * r - C0⌉₊ := Nat.le_add_left _ _
        exact hhW.trans (hWs.trans (Finset.mem_Icc.1 his).1)
      have ha : ∀ j ∈ J, ((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v (F.pos j) := by
        intro j hj
        have hjcap := hcap j hj
        unfold SC.Phi.Geo3.capHi at hjcap
        have hrad := norm_cap_radius hCm _ (norm_aMinus_one G v (F.pos j)) hjcap
        have hnat : 2 * h + 1 ≤ 2 * (⌈β * r - cH⌉₊ / (2 * Cm) - 1) + 1 := by
          dsimp [h, normH]
          omega
        have hnat' : ((2 * h + 1 : ℕ) : ℕ∞) ≤
            ((2 * (⌈β * r - cH⌉₊ / (2 * Cm) - 1) + 1 : ℕ) : ℕ∞) := by
          exact_mod_cast hnat
        exact hnat'.trans hrad
      have hbase := norm_weighted_arm_sum v F J ct C0 C1 r s z m0 hm 1 (A * q ^ h)
        zero_le_one (mul_nonneg hA0 (pow_nonneg hq0 _)) (fun i _ _ => by
          rw [NPRows.u]
          exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))))
        (hpivot h s hhs ha)
      convert hbase using 1 <;> ring
    · push Not at he
      have hz : (∑ i ∈ J, if s ∈ normS F i ct C0 C1 r then
          F.u i * armT G d v (F.pos i) s z else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [he i hi]
      rw [hz]
      positivity
  have htail : ∀ s ∈ range B, 2 * U ≤ s →
      (∑ i ∈ J, if s ∈ normS F i ct C0 C1 r then F.u i * armT G d v (F.pos i) s z else 0) ≤
        (m0 : ℝ) * A * ((d : ℝ) ^ U * q ^ s) := by
    intro s _ hs
    have ha : ∀ i ∈ J, ((2 * 0 + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v (F.pos i) := by
      intro i _
      simpa using norm_aMinus_one G v (F.pos i)
    have hbase := norm_weighted_arm_sum v F J ct C0 C1 r s z m0 hm
      ((d : ℝ) ^ U * q ^ s) (A * q ^ 0) (by positivity) (mul_nonneg hA0 (pow_nonneg hq0 _))
      (fun i hi his => norm_prefix_tail F i ct C0 C1 r s hd his) (hpivot 0 s (Nat.zero_le _) ha)
    convert hbase using 1 <;> ring
  rw [hswap]
  by_cases hB : 2 * U ≤ B
  · rw [show B = 2 * U + (B - 2 * U) by omega, Finset.sum_range_add]
    have hfirst : (∑ s ∈ range (2 * U), ∑ i ∈ J,
        if s ∈ normS F i ct C0 C1 r then F.u i * armT G d v (F.pos i) s z else 0) ≤
          (2 * U : ℕ) * ((m0 : ℝ) * A * q ^ h) := by
      calc
        _ ≤ ∑ _s ∈ range (2 * U), (m0 : ℝ) * A * q ^ h := by
          apply Finset.sum_le_sum
          intro s hs
          apply hsmall s
          · apply Finset.mem_range.2
            have hs' := Finset.mem_range.1 hs
            omega
          · exact Finset.mem_range.1 hs
        _ = (2 * U : ℕ) * ((m0 : ℝ) * A * q ^ h) := by simp [nsmul_eq_mul]
    have hsecond : (∑ x ∈ range (B - 2 * U), ∑ i ∈ J,
        if 2 * U + x ∈ normS F i ct C0 C1 r then F.u i * armT G d v (F.pos i) (2 * U + x) z else 0) ≤
          ∑ x ∈ range (B - 2 * U), (m0 : ℝ) * A * ((d : ℝ) ^ U * q ^ (2 * U + x)) := by
      apply Finset.sum_le_sum
      intro x hx
      apply htail
      · apply Finset.mem_range.2
        have hx' := Finset.mem_range.1 hx
        omega
      · exact Nat.le_add_right _ _
    calc
      _ ≤ (2 * U : ℕ) * ((m0 : ℝ) * A * q ^ h) +
          ∑ x ∈ range (B - 2 * U), (m0 : ℝ) * A * ((d : ℝ) ^ U * q ^ (2 * U + x)) := add_le_add hfirst hsecond
      _ ≤ (2 * U : ℕ) * ((m0 : ℝ) * A * q ^ h) +
          ((m0 : ℝ) * A * ((d : ℝ) ^ U * q ^ (2 * U))) / (1 - q) := by
        apply add_le_add le_rfl
        let D := (m0 : ℝ) * A * ((d : ℝ) ^ U * q ^ (2 * U))
        have hD0 : 0 ≤ D := by dsimp [D]; positivity
        have hk' := mul_le_mul_of_nonneg_left
          (Probe3LEVELS.geom_partial_le hq0 hq1 (B - 2 * U)) hD0
        calc
          (∑ x ∈ range (B - 2 * U), (m0 : ℝ) * A * ((d : ℝ) ^ U * q ^ (2 * U + x))) =
              D * ∑ x ∈ range (B - 2 * U), q ^ x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            dsimp [D]
            rw [pow_add]
            ring
          _ ≤ D / (1 - q) := by
            rw [div_eq_mul_inv, ← one_div]
            exact hk'
      _ = (m0 : ℝ) * A * (((2 * U : ℕ) : ℝ) * q ^ h + (d : ℝ) ^ U * q ^ (2 * U) / (1 - q)) := by
        push_cast
        field_simp
  · have hBk : B ≤ 2 * U := by omega
    calc
      _ ≤ ∑ _s ∈ range B, (m0 : ℝ) * A * q ^ h := by
        apply Finset.sum_le_sum
        intro s hs
        apply hsmall s hs
        have hs' := Finset.mem_range.1 hs
        omega
      _ = (B : ℝ) * ((m0 : ℝ) * A * q ^ h) := by simp [nsmul_eq_mul]
      _ ≤ (2 * U : ℕ) * ((m0 : ℝ) * A * q ^ h) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBk) (by positivity)
      _ ≤ (m0 : ℝ) * A * (((2 * U : ℕ) : ℝ) * q ^ h + (d : ℝ) ^ U * q ^ (2 * U) / (1 - q)) := by
        have ht : 0 ≤ (m0 : ℝ) * A * ((d : ℝ) ^ U * q ^ (2 * U) / (1 - q)) := by positivity
        push_cast
        calc
          (2 * U : ℝ) * ((m0 : ℝ) * A * q ^ h) = (m0 : ℝ) * A * ((2 * U : ℝ) * q ^ h) := by ring
          _ ≤ (m0 : ℝ) * A * ((2 * U : ℝ) * q ^ h) +
              (m0 : ℝ) * A * ((d : ℝ) ^ U * q ^ (2 * U) / (1 - q)) := by linarith
          _ = (m0 : ℝ) * A * ((2 * U : ℝ) * q ^ h + (d : ℝ) ^ U * q ^ (2 * U) / (1 - q)) := by rw [mul_add]

/-! ### Kraft: the row sums of the `(N8)` majorants -/

private lemma norm_mem_S_of_prefix_ne {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    {γ δ : List (Fin (d + 1))} (hγ : γ ∈ T.S ∪ T.P) (hδ : δ <+: γ) (hne : δ ≠ γ) :
    δ ∈ T.S := by
  have hγne : γ ≠ [] := by
    intro h
    subst h
    exact hne (List.prefix_nil.1 hδ)
  have hsplit : γ = γ.dropLast ++ [γ.getLast hγne] :=
    (List.dropLast_append_getLast hγne).symm
  have hδ' : δ <+: γ.dropLast := by
    rw [hsplit] at hδ
    rcases List.prefix_concat_iff.1 hδ with h | h
    · exact absurd (h.trans hsplit.symm) hne
    · exact h
  exact SCCutsPre.prefix_mem_S hT γ.dropLast (hT.par_mem γ hγ hγne) δ hδ'

private lemma norm_prefix_of_route_prefix {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    {b b' : List (Fin (d + 1))} (hb : b ∈ T.S ∪ T.P) (hb' : b' ∈ T.S ∪ T.P)
    (h : SCCutsPre.route d T b' <+: SCCutsPre.route d T b) : b' <+: b := by
  induction b using List.reverseRecOn generalizing b' with
  | nil =>
    have hl : b'.length + 1 ≤ 0 + 1 := by
      simpa [SCCutsPre.length_route] using h.length_le
    have hb'nil : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hb'nil]
  | append_singleton γ i ih =>
    rw [SCCutsPre.route_concat] at h
    rcases List.prefix_concat_iff.1 h with heq | hpre
    · have hbγ : γ ∈ T.S := SCCutsPre.dropLast_mem_S hT hb
      have heq' : b' = γ ++ [i] := by
        apply norm_route_injOn hT hb' hb
        simpa [SCCutsPre.route_concat] using heq
      simp [heq']
    · have hbγ : γ ∈ T.S := SCCutsPre.dropLast_mem_S hT hb
      exact (ih (Finset.mem_union_left _ hbγ) hb' hpre).trans (List.prefix_append γ [i])

/-- Kraft's inequality for the realized frontier routes; `Paths.lean:440`. -/
private lemma norm_leaf_sum_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) :
    ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length ≤ ((d : ℝ) + 1) / d := by
  classical
  let F := T.P.image (fun b => (SCCutsPre.route d T b).reverse)
  have hinj : Set.InjOn (fun b => (SCCutsPre.route d T b).reverse) (T.P : Set _) := by
    intro b₁ hb₁ b₂ hb₂ heq
    apply norm_route_injOn hT (Finset.mem_union_right _ hb₁) (Finset.mem_union_right _ hb₂)
    exact List.reverse_injective heq
  have hF : ∀ l ∈ F, l ∈ CriticalCounting.HardCore.Geometry.SP G ∧ l.getLast? = some x := by
    intro l hl
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hl
    have hp := SCCutsPre.route_mem_pfrom hT b (Finset.mem_union_right _ hb)
    obtain ⟨hhead, hnd, hchain⟩ := Walks.mem_pfrom.1 hp
    have hne : (SCCutsPre.route d T b).reverse ≠ [] := by
      simp only [ne_eq, List.reverse_eq_nil_iff]
      intro h
      have := SCCutsPre.length_route T b
      rw [h] at this
      simp at this
    refine ⟨CriticalCounting.HardCore.Geometry.mem_SP.2 ⟨hne, List.nodup_reverse.2 hnd, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact hchain.imp fun _ _ h => h.symm
    · simpa using hhead
  have hpf : ∀ l ∈ F, ∀ l' ∈ F, l <:+ l' → l = l' := by
    intro l hl l' hl' hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hl'
    have hpre : SCCutsPre.route d T b <+: SCCutsPre.route d T b' := List.reverse_suffix.1 hs
    have hpre' : b <+: b' :=
      norm_prefix_of_route_prefix hT (Finset.mem_union_right _ hb')
        (Finset.mem_union_right _ hb) hpre
    have hprefFree : b = b' := by
      by_contra hne
      have hbS : b ∈ T.S := norm_mem_S_of_prefix_ne hT (Finset.mem_union_right _ hb') hpre' hne
      exact Finset.disjoint_left.1 hT.disj hbS hb
    rw [hprefFree]
  have hk := CriticalCounting.HardCore.Geometry.sum_wt_le_of_prefixFree hd hdeg x F hF hpf
  calc
    ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length =
        ∑ l ∈ F, CriticalCounting.HardCore.Geometry.wt d l := by
      dsimp [F]
      rw [Finset.sum_image (fun b₁ hb₁ b₂ hb₂ h => hinj hb₁ hb₂ h)]
      apply Finset.sum_congr rfl
      intro b _
      simp [CriticalCounting.HardCore.Geometry.wt, SCCutsPre.length_route, inv_pow]
    _ ≤ ((d : ℝ) + 1) / d := hk

private lemma norm_leaf_sum_le_of_pin {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x a : V} {T : Cut V d}
    (hT : IsCutOrPin G d x a T) :
    ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length ≤ ((d : ℝ) + 1) / d := by
  rcases hT with hT | ⟨hS, hP, hlab⟩
  · exact norm_leaf_sum_le hd hdeg hT
  · rw [hP]
    simp only [Finset.sum_singleton, List.length_nil, pow_zero]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [le_div_iff₀ hd0]
    linarith

private lemma norm_leafsum_fiber {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (T : Cut V d) :
    ∑ z, (∑ b ∈ T.P.filter (fun b => T.lab b = z), ((d : ℝ)⁻¹) ^ b.length) =
      ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.lab) (t := (univ : Finset V))
    (fun _ _ => mem_univ _)]

/-- The `l¹` bound on `Q`: both frontiers obey Kraft. -/
private lemma norm_qW_sum_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x a : V} {T₁ T₂ : Cut V d} (hT₁ : IsCutOrPin G d x a T₁)
    (hT₂ : SCCutsPre.IsCut G d x (some a) T₂) :
    ∑ z, qW d a T₁ T₂ z ≤ 2 * (((d : ℝ) + 1) / d) := by
  classical
  have hkey : ∀ z : V, qW d a T₁ T₂ z ≤
      (∑ b ∈ T₁.P.filter (fun b => T₁.lab b = z), ((d : ℝ)⁻¹) ^ b.length) +
        ∑ b ∈ T₂.P.filter (fun b => T₂.lab b = z), ((d : ℝ)⁻¹) ^ b.length := by
    intro z
    unfold qW
    split_ifs with hz
    · exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
    · exact le_rfl
  calc
    ∑ z, qW d a T₁ T₂ z ≤
        ∑ z, ((∑ b ∈ T₁.P.filter (fun b => T₁.lab b = z), ((d : ℝ)⁻¹) ^ b.length) +
          ∑ b ∈ T₂.P.filter (fun b => T₂.lab b = z), ((d : ℝ)⁻¹) ^ b.length) :=
      Finset.sum_le_sum fun z _ => hkey z
    _ = (∑ b ∈ T₁.P, ((d : ℝ)⁻¹) ^ b.length) + ∑ b ∈ T₂.P, ((d : ℝ)⁻¹) ^ b.length := by
      rw [Finset.sum_add_distrib, norm_leafsum_fiber, norm_leafsum_fiber]
    _ ≤ (((d : ℝ) + 1) / d) + (((d : ℝ) + 1) / d) :=
      add_le_add (norm_leaf_sum_le_of_pin (by omega) hdeg hT₁)
        (norm_leaf_sum_le (by omega) hdeg hT₂)
    _ = 2 * (((d : ℝ) + 1) / d) := by ring

private lemma norm_row_qW_sum {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 2 ≤ d) (hdeg : ∀ x, G.degree x ≤ d + 1)
    (v : ℕ → V) (N K CB : ℕ) (ct C0 C1 : ℝ) (g r : ℕ) (F : NPRows V d ι) (i : ι)
    (hrow : NPRowOK G d v N K CB ct C0 C1 g r F i) :
    ∑ z, qW d (F.a i) (F.T₁ i) (F.T₂ i) z ≤ 2 * (((d : ℝ) + 1) / d) :=
  norm_qW_sum_le hd hdeg hrow.2.1.2.1 hrow.2.1.2.2.1

/-! ### The nonreversing averages -/

private lemma norm_nbMat_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (w z : V) :
    0 ≤ SCTransport.nbMat G d j w z := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  rw [SCTransport.nbMat_walk hd hdeg σ j w z]
  exact Walks.walkP_nonneg σ (by omega) j w z

private lemma norm_nbMat_rowSum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (w : V) :
    ∑ z, SCTransport.nbMat G d j w z = 1 := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  simp_rw [SCTransport.nbMat_walk hd hdeg σ j w]
  exact Walks.walkP_sum σ (by omega) j w

private lemma norm_nbMat_colSum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (z : V) :
    ∑ w, SCTransport.nbMat G d j w z = 1 := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  calc
    ∑ w, SCTransport.nbMat G d j w z = ∑ w, SCTransport.nbMat G d j z w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [SCTransport.nbMat_walk hd hdeg σ j w z, SCTransport.nbMat_walk hd hdeg σ j z w]
      exact Walks.walkP_symm σ j w z
    _ = 1 := norm_nbMat_rowSum hd hdeg j z

/-- Row sums of `L = Q Σ_{j ≤ J} N_j`: the averages are stochastic. -/
private lemma norm_lW_sum {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (a : V) (T₁ T₂ : Cut V d) (Jr : ℕ) :
    ∑ z, lW G d a T₁ T₂ Jr z = ((Jr : ℝ) + 1) * ∑ w, qW d a T₁ T₂ w := by
  classical
  calc
    ∑ z, lW G d a T₁ T₂ Jr z
        = ∑ j ∈ range (Jr + 1), ∑ z, ∑ w, qW d a T₁ T₂ w * |SCTransport.nbMat G d j w z| := by
      unfold lW
      rw [Finset.sum_comm]
    _ = ∑ _j ∈ range (Jr + 1), ∑ w, qW d a T₁ T₂ w := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have habs : ∀ z : V, qW d a T₁ T₂ w * |SCTransport.nbMat G d j w z| =
          qW d a T₁ T₂ w * SCTransport.nbMat G d j w z := by
        intro z
        rw [abs_of_nonneg (norm_nbMat_nonneg hd hdeg j w z)]
      rw [Finset.sum_congr rfl (fun z (_ : z ∈ (univ : Finset V)) => habs z), ← Finset.mul_sum,
        norm_nbMat_rowSum hd hdeg j w, mul_one]
    _ = ((Jr : ℝ) + 1) * ∑ w, qW d a T₁ T₂ w := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

/-- Column sums of `u L` from those of `u Q`. -/
private lemma norm_colL_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ι : Type} (F : NPRows V d ι) (J : Finset ι) (Jr : ℕ) (CQ : ℝ)
    (hCQ : ∀ w, ∑ i ∈ J, F.u i * (F.u i * qW d (F.a i) (F.T₁ i) (F.T₂ i) w) ≤ CQ) (z : V) :
    ∑ i ∈ J, F.u i * (F.u i * lW G d (F.a i) (F.T₁ i) (F.T₂ i) Jr z) ≤
      ((Jr : ℝ) + 1) * CQ := by
  classical
  have e1 : ∀ i : ι, F.u i * (F.u i * lW G d (F.a i) (F.T₁ i) (F.T₂ i) Jr z) =
      ∑ j ∈ range (Jr + 1), ∑ w, (F.u i * (F.u i * qW d (F.a i) (F.T₁ i) (F.T₂ i) w)) *
        |SCTransport.nbMat G d j w z| := by
    intro i
    simp only [lW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => by ring
  calc
    ∑ i ∈ J, F.u i * (F.u i * lW G d (F.a i) (F.T₁ i) (F.T₂ i) Jr z)
        = ∑ j ∈ range (Jr + 1), ∑ w,
            (∑ i ∈ J, F.u i * (F.u i * qW d (F.a i) (F.T₁ i) (F.T₂ i) w)) *
              |SCTransport.nbMat G d j w z| := by
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ J) => e1 i), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]
    _ ≤ ∑ j ∈ range (Jr + 1), ∑ w, CQ * SCTransport.nbMat G d j w z := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => ?_
      rw [abs_of_nonneg (norm_nbMat_nonneg hd hdeg j w z)]
      exact mul_le_mul_of_nonneg_right (hCQ w) (norm_nbMat_nonneg hd hdeg j w z)
    _ = ((Jr : ℝ) + 1) * CQ := by
      have hc : ∀ j : ℕ, ∑ w, CQ * SCTransport.nbMat G d j w z = CQ := by
        intro j
        rw [← Finset.mul_sum, norm_nbMat_colSum hd hdeg j z, mul_one]
      rw [Finset.sum_congr rfl (fun j (_ : j ∈ range (Jr + 1)) => hc j), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

/-! ### The weighted Schur test -/

/-- Schur's test with weights `u` (`Probe3LEVELSCore.lean:702` is the case `u ≡ 1`). -/
private lemma norm_schur_weighted {ι : Type} (J : Finset ι) (M : ι → ι → ℝ) (u y : ι → ℝ)
    (hM : ∀ i i', 0 ≤ M i i') (hu : ∀ i, 0 < u i)
    {κ : ℝ} (hrow : ∀ i ∈ J, ∑ i' ∈ J, u i' * M i i' ≤ κ * u i)
    (hcol : ∀ i' ∈ J, ∑ i ∈ J, u i * M i i' ≤ κ * u i') :
    ∑ i ∈ J, ∑ i' ∈ J, y i * M i i' * y i' ≤ κ * ∑ i ∈ J, y i ^ 2 := by
  have h1 : ∀ i i', y i * M i i' * y i' ≤
      (M i i' * (u i' * y i ^ 2 / u i) + M i i' * (u i * y i' ^ 2 / u i')) / 2 := by
    intro i i'
    have hui := hu i
    have hui' := hu i'
    have hkey : 2 * (y i * y i') ≤ u i' * y i ^ 2 / u i + u i * y i' ^ 2 / u i' := by
      rw [div_add_div _ _ (ne_of_gt hui) (ne_of_gt hui'), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (y i * u i' - y i' * u i)]
    nlinarith [mul_le_mul_of_nonneg_left hkey (hM i i')]
  calc
    ∑ i ∈ J, ∑ i' ∈ J, y i * M i i' * y i'
        ≤ ∑ i ∈ J, ∑ i' ∈ J,
            (M i i' * (u i' * y i ^ 2 / u i) + M i i' * (u i * y i' ^ 2 / u i')) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i'
    _ = (∑ i ∈ J, ∑ i' ∈ J, M i i' * (u i' * y i ^ 2 / u i)) / 2 +
          (∑ i ∈ J, ∑ i' ∈ J, M i i' * (u i * y i' ^ 2 / u i')) / 2 := by
      rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = (∑ i ∈ J, (y i ^ 2 / u i) * ∑ i' ∈ J, u i' * M i i') / 2 +
          (∑ i' ∈ J, (y i' ^ 2 / u i') * ∑ i ∈ J, u i * M i i') / 2 := by
      congr 2
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (∑ i ∈ J, (y i ^ 2 / u i) * (κ * u i)) / 2 +
          (∑ i' ∈ J, (y i' ^ 2 / u i') * (κ * u i')) / 2 := by
      have hA : ∑ i ∈ J, (y i ^ 2 / u i) * ∑ i' ∈ J, u i' * M i i' ≤
          ∑ i ∈ J, (y i ^ 2 / u i) * (κ * u i) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hrow i hi) (div_nonneg (sq_nonneg _) (hu i).le)
      have hB : ∑ i' ∈ J, (y i' ^ 2 / u i') * ∑ i ∈ J, u i * M i i' ≤
          ∑ i' ∈ J, (y i' ^ 2 / u i') * (κ * u i') :=
        Finset.sum_le_sum fun i' hi' =>
          mul_le_mul_of_nonneg_left (hcol i' hi') (div_nonneg (sq_nonneg _) (hu i').le)
      linarith
    _ = κ * ∑ i ∈ J, y i ^ 2 := by
      have e : ∀ i, (y i ^ 2 / u i) * (κ * u i) = κ * y i ^ 2 := by
        intro i
        have hne := (hu i).ne'
        field_simp
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ J) => e i), ← Finset.mul_sum]
      ring

/-- The rectangular form: row and column bounds of the two majorant kernels. -/
private lemma norm_bilinear_le {V : Type} [Fintype V] {ι : Type}
    (J : Finset ι) (P Q : ι → V → ℝ) (u y : ι → ℝ)
    (hP : ∀ i z, 0 ≤ P i z) (hQ : ∀ i z, 0 ≤ Q i z) (hu : ∀ i, 0 < u i)
    {RP RQ CP CQ κ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hRP : ∀ i ∈ J, ∑ z, P i z ≤ RP * u i)
    (hRQ : ∀ i ∈ J, ∑ z, Q i z ≤ RQ * u i)
    (hCP : ∀ z, ∑ i ∈ J, u i * P i z ≤ CP)
    (hCQ : ∀ z, ∑ i ∈ J, u i * Q i z ≤ CQ)
    (hκ1 : RP * CQ ≤ κ) (hκ2 : RQ * CP ≤ κ) :
    ∑ i ∈ J, ∑ i' ∈ J, y i * (∑ z, P i z * Q i' z) * y i' ≤ κ * ∑ i ∈ J, y i ^ 2 := by
  refine norm_schur_weighted J (fun i i' => ∑ z, P i z * Q i' z) u y
    (fun i i' => Finset.sum_nonneg fun z _ => mul_nonneg (hP i z) (hQ i' z)) hu ?_ ?_
  · intro i hi
    calc
      ∑ i' ∈ J, u i' * (∑ z, P i z * Q i' z) = ∑ z, P i z * ∑ i' ∈ J, u i' * Q i' z := by
        rw [Finset.sum_congr rfl (fun i' (_ : i' ∈ J) => Finset.mul_sum _ _ _), Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ => by ring
      _ ≤ ∑ z, P i z * CQ :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hCQ z) (hP i z)
      _ = CQ * ∑ z, P i z := by rw [← Finset.sum_mul]; ring
      _ ≤ CQ * (RP * u i) := mul_le_mul_of_nonneg_left (hRP i hi) hCQ0
      _ = RP * CQ * u i := by ring
      _ ≤ κ * u i := mul_le_mul_of_nonneg_right hκ1 (hu i).le
  · intro i' hi'
    calc
      ∑ i ∈ J, u i * (∑ z, P i z * Q i' z) = ∑ z, (∑ i ∈ J, u i * P i z) * Q i' z := by
        rw [Finset.sum_congr rfl (fun i (_ : i ∈ J) => Finset.mul_sum _ _ _), Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ z, CP * Q i' z :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hCP z) (hQ i' z)
      _ = CP * ∑ z, Q i' z := by rw [Finset.mul_sum]
      _ ≤ CP * (RQ * u i') := mul_le_mul_of_nonneg_left (hRQ i' hi') hCP0
      _ = RQ * CP * u i' := by ring
      _ ≤ κ * u i' := mul_le_mul_of_nonneg_right hκ2 (hu i').le

/-! ### The rate -/

private lemma norm_pow_inv_eq_exp {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ((d : ℝ)⁻¹) ^ n = Real.exp (-((n : ℝ) * Real.log d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : Real.exp ((n : ℝ) * Real.log d) = (d : ℝ) ^ n := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [Real.exp_neg, h1, inv_pow]

private lemma norm_poly_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ r : ℕ, ((r : ℝ) + 1) ^ 2 ≤ Cp * Real.exp (ε * r) := by
  refine ⟨(2 / ε + 1) ^ 2, by positivity, fun r => ?_⟩
  have hE : (1 : ℝ) ≤ Real.exp (ε * r / 2) := Real.one_le_exp (by positivity)
  have hx : 1 + ε * r / 2 ≤ Real.exp (ε * r / 2) := by
    have h := Real.add_one_le_exp (ε * r / 2)
    linarith
  have h1 : (r : ℝ) + 1 ≤ (2 / ε + 1) * Real.exp (ε * r / 2) := by
    refine le_of_mul_le_mul_left ?_ hε
    have hεe : ε * ((2 / ε + 1) * Real.exp (ε * r / 2)) =
        2 * Real.exp (ε * r / 2) + ε * Real.exp (ε * r / 2) := by
      field_simp
    rw [hεe]
    nlinarith [hE, hx]
  calc
    ((r : ℝ) + 1) ^ 2 ≤ ((2 / ε + 1) * Real.exp (ε * r / 2)) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
      rw [pow_two, pow_two]
      exact mul_self_le_mul_self h0 h1
    _ = (2 / ε + 1) ^ 2 * Real.exp (ε * r) := by
      rw [mul_pow, sq (Real.exp (ε * r / 2)), ← Real.exp_add]
      ring_nf

/-- The depth of the column bound: `h ≥ min(β/(4C₋), c_t) r − O(1)`. -/
private lemma norm_h_lower {Cm : ℕ} (hCm : 1 ≤ Cm) {ct C0 β cH : ℝ} (hC0 : 0 ≤ C0)
    (hβ0 : 0 < β) (hcH : 0 ≤ cH) (r : ℕ) :
    min (β / (4 * Cm)) ct * r - max C0 (cH / 2 + 2) ≤ (normH Cm ct C0 β cH r : ℝ) := by
  have hCm1 : (1 : ℝ) ≤ (Cm : ℝ) := by exact_mod_cast hCm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hmβ : min (β / (4 * Cm)) ct * (4 * (Cm : ℝ)) ≤ β := by
    have h := min_le_left (β / (4 * (Cm : ℝ))) ct
    rw [le_div_iff₀ (by linarith)] at h
    exact h
  have hKK2 : cH / 2 + 2 ≤ max C0 (cH / 2 + 2) := le_max_right _ _
  rw [normH, Nat.cast_min]
  refine le_min ?_ ?_
  · have hQ : 0 < 2 * Cm := by omega
    have hmod : ⌈β * r - cH⌉₊ % (2 * Cm) < 2 * Cm := Nat.mod_lt _ hQ
    have hdm : 2 * Cm * (⌈β * r - cH⌉₊ / (2 * Cm)) + ⌈β * r - cH⌉₊ % (2 * Cm) =
        ⌈β * r - cH⌉₊ := Nat.div_add_mod _ _
    have hlt : ⌈β * r - cH⌉₊ < 2 * Cm * (⌈β * r - cH⌉₊ / (2 * Cm)) + 2 * Cm := by omega
    have h2 : ((⌈β * r - cH⌉₊ : ℕ) : ℝ) <
        2 * (Cm : ℝ) * ((⌈β * r - cH⌉₊ / (2 * Cm) : ℕ) : ℝ) + 2 * (Cm : ℝ) := by
      exact_mod_cast hlt
    have h1 : β * r - cH ≤ ((⌈β * r - cH⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hsub : ((⌈β * r - cH⌉₊ / (2 * Cm) : ℕ) : ℝ) - 1 ≤
        ((⌈β * r - cH⌉₊ / (2 * Cm) - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (⌈β * r - cH⌉₊ / (2 * Cm)) with hz | hz
      · rw [hz]
        norm_num
      · have hcast : ((⌈β * r - cH⌉₊ / (2 * Cm) - 1 : ℕ) : ℝ) =
            ((⌈β * r - cH⌉₊ / (2 * Cm) : ℕ) : ℝ) - 1 := by
          have h1' : (1 : ℕ) ≤ ⌈β * r - cH⌉₊ / (2 * Cm) := hz
          push_cast [Nat.cast_sub h1']
          ring
        rw [hcast]
    have hmain : min (β / (4 * Cm)) ct * r - max C0 (cH / 2 + 2) ≤
        ((⌈β * r - cH⌉₊ / (2 * Cm) : ℕ) : ℝ) - 1 := by
      have hP : (0 : ℝ) < 2 * (Cm : ℝ) := by linarith
      refine le_of_mul_le_mul_right ?_ hP
      nlinarith [h1, h2, hmβ, hKK2, hcH, hCm1, mul_nonneg hβ0.le hr0,
        mul_nonneg (mul_nonneg hβ0.le hr0) (by linarith : (0 : ℝ) ≤ (Cm : ℝ))]
    linarith
  · have h1 : ct * r - C0 ≤ ((⌈ct * r - C0⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : min (β / (4 * Cm)) ct * r ≤ ct * r :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hr0
    have h3 : C0 ≤ max C0 (cH / 2 + 2) := le_max_left _ _
    linarith

/-- The numerical step: the Schur constant obeys the `(N9w)` rate `c₂(β)`. -/
private lemma norm_rate_bound {d : ℕ} (hd : 2 ≤ d) {m0 C2 Cm : ℕ} {ct C0 C1 cH Ce β ε Cp : ℝ}
    (hct2 : ct ≤ 1 / 2) (hC0 : 0 ≤ C0) (hC1 : 1 ≤ C1) (hCm : 1 ≤ Cm) (hcH : 0 ≤ cH)
    (hCe : 0 ≤ Ce) (hβ0 : 0 < β) (hε0 : 0 < ε) (hCp0 : 0 ≤ Cp)
    (hCp : ∀ r : ℕ, ((r : ℝ) + 1) ^ 2 ≤ Cp * Real.exp (ε * r)) (r : ℕ) :
    4 * (((d : ℝ) + 1) / d) * (Ce * Real.exp (ε * r)) ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) *
        ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹))) ≤
      (4 * (((d : ℝ) + 1) / d) * (((d : ℝ) + 1) / d) * Ce ^ 2 * (m0 : ℝ) * ((C2 : ℝ) + 1) *
          (2 * ((C1 : ℝ) + 1) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
            1 / (1 - (d : ℝ)⁻¹)) * Cp) *
        Real.exp (-(c2N9 d ct Cm β ε) * r) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hqlt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd1
  have h1q : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by linarith
  have hA0 : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  have hL0 : 0 < Real.log d := Real.log_pos hd1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hC10 : (0 : ℝ) ≤ C1 := by linarith
  have hinv : (0 : ℝ) ≤ 1 / (1 - (d : ℝ)⁻¹) := one_div_nonneg.2 h1q.le
  have hm0 : min (β / (4 * Cm)) ct ≤ 1 := le_trans (min_le_right _ _) (by linarith)
  have hgeo : (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) =
      ((d : ℝ)⁻¹) ^ ⌈C1 * r⌉₊ := by
    rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hd0), one_pow, one_mul]
  have hqh : ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r ≤
      Real.exp (max C0 (cH / 2 + 2) * Real.log d) *
        Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) := by
    rw [norm_pow_inv_eq_exp hd, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hlow := norm_h_lower (ct := ct) (C0 := C0) (β := β) (cH := cH) hCm hC0 hβ0 hcH r
    nlinarith [mul_le_mul_of_nonneg_right hlow hL0.le]
  have hqU : ((d : ℝ)⁻¹) ^ ⌈C1 * r⌉₊ ≤
      Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) := by
    rw [norm_pow_inv_eq_exp hd]
    apply Real.exp_le_exp.2
    have hrU : (r : ℝ) ≤ ((⌈C1 * r⌉₊ : ℕ) : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil (C1 * r))
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hrU hL0.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm0 hr0) hL0.le]
  have hbr : ((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
      (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹) ≤
      (2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
          1 / (1 - (d : ℝ)⁻¹)) *
        Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) := by
    rw [hgeo]
    have hcast : ((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) = 2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    have ha := mul_le_mul_of_nonneg_left hqh
      (by positivity : (0 : ℝ) ≤ 2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ))
    have hb : ((d : ℝ)⁻¹) ^ ⌈C1 * r⌉₊ / (1 - (d : ℝ)⁻¹) ≤
        Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) * (1 / (1 - (d : ℝ)⁻¹)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hqU hinv
    calc
      2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
          ((d : ℝ)⁻¹) ^ ⌈C1 * r⌉₊ / (1 - (d : ℝ)⁻¹) ≤
          2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * (Real.exp (max C0 (cH / 2 + 2) * Real.log d) *
              Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r))) +
            Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) * (1 / (1 - (d : ℝ)⁻¹)) :=
        add_le_add ha hb
      _ = (2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
            1 / (1 - (d : ℝ)⁻¹)) *
          Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) := by ring
  have hpoly : (((C2 * r : ℕ) : ℝ) + 1) *
      (2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
        1 / (1 - (d : ℝ)⁻¹)) ≤
      (((C2 : ℝ) + 1) * (2 * ((C1 : ℝ) + 1) *
        Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹))) *
          (((r : ℝ) + 1) ^ 2) := by
    have hE := (Real.exp_pos (max C0 (cH / 2 + 2) * Real.log d)).le
    have hU : ((⌈C1 * r⌉₊ : ℕ) : ℝ) ≤ C1 * r + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h1 : (((C2 * r : ℕ) : ℝ) + 1) ≤ ((C2 : ℝ) + 1) * ((r : ℝ) + 1) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) C2, hr0]
    have h2 : 2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
        1 / (1 - (d : ℝ)⁻¹) ≤
        (2 * ((C1 : ℝ) + 1) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
          1 / (1 - (d : ℝ)⁻¹)) * ((r : ℝ) + 1) := by
      have hUr : 2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) ≤ 2 * ((C1 : ℝ) + 1) * ((r : ℝ) + 1) := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hUr hE]
    have hb0 : (0 : ℝ) ≤ 2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) *
        Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹) :=
      add_nonneg (by positivity) hinv
    have hc0 : (0 : ℝ) ≤ ((C2 : ℝ) + 1) * ((r : ℝ) + 1) := by positivity
    calc
      (((C2 * r : ℕ) : ℝ) + 1) *
          (2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
            1 / (1 - (d : ℝ)⁻¹)) ≤
          (((C2 : ℝ) + 1) * ((r : ℝ) + 1)) *
            ((2 * ((C1 : ℝ) + 1) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
              1 / (1 - (d : ℝ)⁻¹)) * ((r : ℝ) + 1)) := mul_le_mul h1 h2 hb0 hc0
      _ = (((C2 : ℝ) + 1) * (2 * ((C1 : ℝ) + 1) *
            Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹))) *
            (((r : ℝ) + 1) ^ 2) := by ring
  have hexp : Real.exp (-(c2N9 d ct Cm β ε) * r) =
      Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) * Real.exp (ε * r) *
        Real.exp (ε * r) * Real.exp (ε * r) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold c2N9
    ring
  have hXpos : (0 : ℝ) < Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) := Real.exp_pos _
  have hbr0 : (0 : ℝ) ≤ ((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
      (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹) := by
    have hpart : (0 : ℝ) ≤
        (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹) :=
      div_nonneg (by positivity) h1q.le
    have h2 : (0 : ℝ) ≤ ((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r := by
      positivity
    linarith
  have hkey : (((C2 * r : ℕ) : ℝ) + 1) *
      (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
        (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹)) ≤
      ((((C2 : ℝ) + 1) * (2 * ((C1 : ℝ) + 1) *
        Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹))) *
          (Cp * Real.exp (ε * r))) *
        Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) := by
    calc
      (((C2 * r : ℕ) : ℝ) + 1) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹)) ≤
          (((C2 * r : ℕ) : ℝ) + 1) *
            ((2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
              1 / (1 - (d : ℝ)⁻¹)) *
              Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r))) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = ((((C2 * r : ℕ) : ℝ) + 1) *
            (2 * ((⌈C1 * r⌉₊ : ℕ) : ℝ) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
              1 / (1 - (d : ℝ)⁻¹))) *
            Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) := by ring
      _ ≤ ((((C2 : ℝ) + 1) * (2 * ((C1 : ℝ) + 1) *
            Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹))) *
              (((r : ℝ) + 1) ^ 2)) *
            Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) :=
        mul_le_mul_of_nonneg_right hpoly hXpos.le
      _ ≤ ((((C2 : ℝ) + 1) * (2 * ((C1 : ℝ) + 1) *
            Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹))) *
              (Cp * Real.exp (ε * r))) *
            Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) := by
        refine mul_le_mul_of_nonneg_right ?_ hXpos.le
        refine mul_le_mul_of_nonneg_left (hCp r) ?_
        have hE := (Real.exp_pos (max C0 (cH / 2 + 2) * Real.log d)).le
        have hb1 : (0 : ℝ) ≤ 2 * ((C1 : ℝ) + 1) *
            Real.exp (max C0 (cH / 2 + 2) * Real.log d) := by positivity
        have hb2 : (0 : ℝ) ≤ 2 * ((C1 : ℝ) + 1) *
            Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹) := by linarith
        have hb3 : (0 : ℝ) ≤ (C2 : ℝ) + 1 := by positivity
        exact mul_nonneg hb3 hb2
  rw [hexp]
  have hfac : (0 : ℝ) ≤ 4 * (((d : ℝ) + 1) / d) * (Ce * Real.exp (ε * r)) ^ 2 *
      ((m0 : ℝ) * (((d : ℝ) + 1) / d)) := by positivity
  calc
    4 * (((d : ℝ) + 1) / d) * (Ce * Real.exp (ε * r)) ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) *
        ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹)))
        = (4 * (((d : ℝ) + 1) / d) * (Ce * Real.exp (ε * r)) ^ 2 *
            ((m0 : ℝ) * (((d : ℝ) + 1) / d))) *
          ((((C2 * r : ℕ) : ℝ) + 1) *
            (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
              (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹))) := by
      ring
    _ ≤ (4 * (((d : ℝ) + 1) / d) * (Ce * Real.exp (ε * r)) ^ 2 *
            ((m0 : ℝ) * (((d : ℝ) + 1) / d))) *
          (((((C2 : ℝ) + 1) * (2 * ((C1 : ℝ) + 1) *
            Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹))) *
              (Cp * Real.exp (ε * r))) *
            Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r))) :=
      mul_le_mul_of_nonneg_left hkey hfac
    _ = (4 * (((d : ℝ) + 1) / d) * (((d : ℝ) + 1) / d) * Ce ^ 2 * (m0 : ℝ) * ((C2 : ℝ) + 1) *
          (2 * ((C1 : ℝ) + 1) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
            1 / (1 - (d : ℝ)⁻¹)) * Cp) *
        (Real.exp (-(min (β / (4 * Cm)) ct * Real.log d * r)) * Real.exp (ε * r) *
          Real.exp (ε * r) * Real.exp (ε * r)) := by
      ring

/-- **[NORM]** (`levels.md:104`; `SCLevelsNodes.lean:87`). -/
theorem norm_proof {d : ℕ} (hd : 2 ≤ d) (hCol : N6ColStmt d) (hRow : N6RowStmt d) :
    NormStmt d := by
  classical
  intro K CB m0 Cm C2 ct C0 C1 cH Ce hct4 hct2 hC0 hC1 hCm hcH hCe β hβ0 hβ1 ε hε0 hεb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hqlt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd1
  have h1q : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by linarith
  have hA0 : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  have hinv : (0 : ℝ) ≤ 1 / (1 - (d : ℝ)⁻¹) := one_div_nonneg.2 h1q.le
  obtain ⟨Cp, hCp0, hCp⟩ := norm_poly_exp hε0
  refine ⟨4 * (((d : ℝ) + 1) / d) * (((d : ℝ) + 1) / d) * Ce ^ 2 * (m0 : ℝ) * ((C2 : ℝ) + 1) *
      (2 * ((C1 : ℝ) + 1) * Real.exp (max C0 (cH / 2 + 2) * Real.log d) +
        1 / (1 - (d : ℝ)⁻¹)) * Cp, ?_, ?_⟩
  · have hb1 : (0 : ℝ) ≤ 2 * ((C1 : ℝ) + 1) *
        Real.exp (max C0 (cH / 2 + 2) * Real.log d) := by
      have hE := (Real.exp_pos (max C0 (cH / 2 + 2) * Real.log d)).le
      have hC10 : (0 : ℝ) ≤ C1 := by linarith
      positivity
    have hb2 : (0 : ℝ) ≤ 2 * ((C1 : ℝ) + 1) *
        Real.exp (max C0 (cH / 2 + 2) * Real.log d) + 1 / (1 - (d : ℝ)⁻¹) := by linarith
    have hb3 : (0 : ℝ) ≤ (C2 : ℝ) + 1 := by positivity
    have h4 : (0 : ℝ) ≤ 4 * (((d : ℝ) + 1) / d) * (((d : ℝ) + 1) / d) * Ce ^ 2 * (m0 : ℝ) := by
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h4 hb3) hb2) hCp0
  · intro V _ _ G _ hdeg v N hbb ι _ _ F J g r hr hrows hcap hmult y hy
    have hu0 : ∀ i : ι, 0 < F.u i := by
      intro i
      unfold NPRows.u
      positivity
    -- the column bound of `(N6)` for the `Q`-side
    have hcolQ : ∀ z : V, ∑ i ∈ J, F.u i * (F.u i * qW d (F.a i) (F.T₁ i) (F.T₂ i) z) ≤
        2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹))) := by
      intro z
      have hcol := normQ_column hd hCol G hdeg v N hbb F J m0 Cm ct C0 C1 β cH r hCm
        (fun i hi => (hrows i hi).1) hcap hmult z
      calc
        ∑ i ∈ J, F.u i * (F.u i * qW d (F.a i) (F.T₁ i) (F.T₂ i) z) ≤
            ∑ i ∈ J, F.u i * (2 * normQ G v F i ct C0 C1 r z) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_left
            (norm_qW_le G v N K CB ct C0 C1 g r F i (hrows i hi) z) (hu0 i).le
        _ = 2 * ∑ i ∈ J, F.u i * normQ G v F i ct C0 C1 r z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
            (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
              (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹))) := by
          linarith
    have hE0 : (0 : ℝ) ≤ Ce * Real.exp (ε * r) := mul_nonneg hCe (Real.exp_pos _).le
    have hbil := norm_bilinear_le (V := V) J
      (fun i z => F.u i * (Ce * Real.exp (ε * r) *
        lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z))
      (fun i z => F.u i * (Ce * Real.exp (ε * r) * qW d (F.a i) (F.T₁ i) (F.T₂ i) z))
      F.u y
      (fun i z => mul_nonneg (hu0 i).le (mul_nonneg hE0 (lW_nonneg G d _ _ _ _ _)))
      (fun i z => mul_nonneg (hu0 i).le (mul_nonneg hE0 (qW_nonneg d _ _ _ _)))
      hu0
      (CP := Ce * Real.exp (ε * r) * (((C2 * r : ℕ) : ℝ) + 1) *
        (2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹)))))
      (CQ := Ce * Real.exp (ε * r) *
        (2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹)))))
      (RP := Ce * Real.exp (ε * r) * (((C2 * r : ℕ) : ℝ) + 1) * (2 * (((d : ℝ) + 1) / d)))
      (RQ := Ce * Real.exp (ε * r) * (2 * (((d : ℝ) + 1) / d)))
      (κ := 4 * (((d : ℝ) + 1) / d) * (Ce * Real.exp (ε * r)) ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) *
        ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹))))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine hbil.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg (y i))
      exact norm_rate_bound hd hct2 hC0 hC1 hCm hcH hCe hβ0 hε0 hCp0 hCp r
    -- `0 ≤ CP`
    · have hbr0 : (0 : ℝ) ≤ 2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹))) := by
        have hpart : (0 : ℝ) ≤
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹) :=
          div_nonneg (by positivity) h1q.le
        have h2 : (0 : ℝ) ≤ ((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) *
            ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r := by positivity
        have h3 : (0 : ℝ) ≤ (m0 : ℝ) * (((d : ℝ) + 1) / d) := by positivity
        have h4 : (0 : ℝ) ≤ ((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) *
            ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹) := by
          linarith
        have := mul_nonneg h3 h4
        linarith
      have hc1 : (0 : ℝ) ≤ (((C2 * r : ℕ) : ℝ) + 1) := by positivity
      exact mul_nonneg (mul_nonneg hE0 hc1) hbr0
    -- `0 ≤ CQ`
    · have hbr0 : (0 : ℝ) ≤ 2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹))) := by
        have hpart : (0 : ℝ) ≤
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹) :=
          div_nonneg (by positivity) h1q.le
        have h2 : (0 : ℝ) ≤ ((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) *
            ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r := by positivity
        have h3 : (0 : ℝ) ≤ (m0 : ℝ) * (((d : ℝ) + 1) / d) := by positivity
        have h4 : (0 : ℝ) ≤ ((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) *
            ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹) := by
          linarith
        have := mul_nonneg h3 h4
        linarith
      exact mul_nonneg hE0 hbr0
    -- the `L` row bound
    · intro i hi
      have hq := norm_row_qW_sum G hd hdeg v N K CB ct C0 C1 g r F i (hrows i hi)
      calc
        ∑ z, F.u i * (Ce * Real.exp (ε * r) *
              lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z)
            = F.u i * (Ce * Real.exp (ε * r)) *
              ∑ z, lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
        _ = F.u i * (Ce * Real.exp (ε * r)) * ((((C2 * r : ℕ) : ℝ) + 1) *
              ∑ w, qW d (F.a i) (F.T₁ i) (F.T₂ i) w) := by
          rw [norm_lW_sum hd hdeg]
        _ ≤ F.u i * (Ce * Real.exp (ε * r)) * ((((C2 * r : ℕ) : ℝ) + 1) *
              (2 * (((d : ℝ) + 1) / d))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hu0 i).le hE0)
          exact mul_le_mul_of_nonneg_left hq (by positivity)
        _ = Ce * Real.exp (ε * r) * (((C2 * r : ℕ) : ℝ) + 1) * (2 * (((d : ℝ) + 1) / d)) *
              F.u i := by ring
    -- the `Q` row bound
    · intro i hi
      have hq := norm_row_qW_sum G hd hdeg v N K CB ct C0 C1 g r F i (hrows i hi)
      calc
        ∑ z, F.u i * (Ce * Real.exp (ε * r) * qW d (F.a i) (F.T₁ i) (F.T₂ i) z)
            = F.u i * (Ce * Real.exp (ε * r)) * ∑ z, qW d (F.a i) (F.T₁ i) (F.T₂ i) z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
        _ ≤ F.u i * (Ce * Real.exp (ε * r)) * (2 * (((d : ℝ) + 1) / d)) :=
          mul_le_mul_of_nonneg_left hq (mul_nonneg (hu0 i).le hE0)
        _ = Ce * Real.exp (ε * r) * (2 * (((d : ℝ) + 1) / d)) * F.u i := by ring
    -- the `L` column bound
    · intro z
      have hcl := norm_colL_le hd hdeg F J (C2 * r)
        (2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
          (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
            (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) / (1 - (d : ℝ)⁻¹))))
        hcolQ z
      calc
        ∑ i ∈ J, F.u i * (F.u i * (Ce * Real.exp (ε * r) *
              lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z))
            = (Ce * Real.exp (ε * r)) *
              ∑ i ∈ J, F.u i * (F.u i * lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (Ce * Real.exp (ε * r)) * ((((C2 * r : ℕ) : ℝ) + 1) *
              (2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
                (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
                  (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) /
                    (1 - (d : ℝ)⁻¹))))) := mul_le_mul_of_nonneg_left hcl hE0
        _ = Ce * Real.exp (ε * r) * (((C2 * r : ℕ) : ℝ) + 1) *
              (2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
                (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
                  (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) /
                    (1 - (d : ℝ)⁻¹)))) := by ring
    -- the `Q` column bound
    · intro z
      calc
        ∑ i ∈ J, F.u i * (F.u i * (Ce * Real.exp (ε * r) *
              qW d (F.a i) (F.T₁ i) (F.T₂ i) z))
            = (Ce * Real.exp (ε * r)) *
              ∑ i ∈ J, F.u i * (F.u i * qW d (F.a i) (F.T₁ i) (F.T₂ i) z) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (Ce * Real.exp (ε * r)) *
              (2 * ((m0 : ℝ) * (((d : ℝ) + 1) / d) *
                (((2 * ⌈C1 * r⌉₊ : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ normH Cm ct C0 β cH r +
                  (d : ℝ) ^ ⌈C1 * r⌉₊ * ((d : ℝ)⁻¹) ^ (2 * ⌈C1 * r⌉₊) /
                    (1 - (d : ℝ)⁻¹)))) := mul_le_mul_of_nonneg_left (hcolQ z) hE0
    -- the two Schur constants
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)

end CritFPTAS.SCLevels.N
