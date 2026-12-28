import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCForestFinal

/-!
# CUTS-UL node `pathCost_to_charge` (proved leaf node)

Proves `PathCostToChargeStmt d` (`proof/cuts.md:26`): lifts any `SCTransport.IsPathCost d Zp` on
`↥P.S` to a bare-walk `SCForest.IsCharge` via `SCGreen.bare_path_mass` and `SCForest.pref_max`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Maximum degree of `indGS P` is at most `d + 1` (`proof/cuts.md:24`). -/
private lemma indGS_degree_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (v : ↥P.S) : (indGS P).degree v ≤ d + 1 := by
  have hsub : P.GS.neighborSet v.1 ⊆ (P.S : Set V) := fun _ hu => hu.2.2
  have heq : (indGS P).degree v = P.GS.degree v.1 := by
    convert SimpleGraph.degree_induce_of_neighborSet_subset (G := P.GS) (s := (P.S : Set V))
      (v := v) hsub
    · exact Finset.mem_coe.symm
    · rfl
  rw [heq]
  exact P.GS_degree_le v.1

/-- Every vertex on a `P.GS`-live list lies in `P.S` (`proof/cuts.md:24`). -/
private lemma mem_S_of_isLive_GS {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) :
    ∀ {l : List V}, Walks.IsLive P.GS P.root l → ∀ v ∈ l, v ∈ P.S
  | [], _, _, hv => by cases hv
  | [a], hl, v, hv => by
    have ha : a = P.root := by simpa [Walks.IsLive] using hl.1
    have hva : v = a := List.mem_singleton.1 hv
    rw [hva, ha]
    exact P.root_mem
  | a :: b :: rest, hl, v, hv => by
    obtain ⟨hlast, hnd, hch⟩ := hl
    have hab : P.GS.Adj a b := (List.isChain_cons_cons.1 hch).1
    have hch' : (b :: rest).IsChain P.GS.Adj := (List.isChain_cons_cons.1 hch).2
    have hlast' : (b :: rest).getLast? = some P.root := by simpa using hlast
    have hnd' : (b :: rest).Nodup := (List.nodup_cons.1 hnd).2
    rcases List.mem_cons.1 hv with rfl | hv'
    · exact hab.2.1
    · exact mem_S_of_isLive_GS P ⟨hlast', hnd', hch'⟩ v hv'

/-- Lifting a list inside `P.S` and projecting back recovers the list (`proof/cuts.md:24`). -/
private lemma map_val_liftPath {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) :
    ∀ {l : List V}, (∀ v ∈ l, v ∈ P.S) → (liftPath P l).map Subtype.val = l
  | [], _ => rfl
  | a :: t, h => by
    have ha : a ∈ P.S := h a (by simp)
    have ht : ∀ v ∈ t, v ∈ P.S := fun v hv => h v (by simp [hv])
    simp only [liftPath, List.filterMap_cons, dif_pos ha, List.map_cons]
    exact congrArg (a :: ·) (map_val_liftPath P ht)

/-- Projecting a `↥P.S`-list and lifting recovers the list (`proof/cuts.md:24`). -/
private lemma liftPath_map_val {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) :
    ∀ (l : List ↥P.S), liftPath P (l.map Subtype.val) = l
  | [] => rfl
  | a :: t => by
    simp only [liftPath, List.map_cons, List.filterMap_cons, dif_pos a.2]
    exact congrArg (a :: ·) (liftPath_map_val P t)

/-- `liftPath P` maps `P.GS`-live lists to `indGS P`-live lists (`proof/cuts.md:24`). -/
private lemma isLive_liftPath {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {l : List V} (hl : Walks.IsLive P.GS P.root l) :
    Walks.IsLive (indGS P) ⟨P.root, P.root_mem⟩ (liftPath P l) := by
  have hmap : (liftPath P l).map Subtype.val = l :=
    map_val_liftPath P (mem_S_of_isLive_GS P hl)
  refine ⟨?_, ?_, ?_⟩
  · have hlast : ((liftPath P l).map Subtype.val).getLast? = some P.root := by
      rw [hmap]; exact hl.1
    rw [List.getLast?_map] at hlast
    cases h : (liftPath P l).getLast? with
    | none => simp [h] at hlast
    | some x =>
      simp only [h, Option.map_some, Option.some.injEq] at hlast
      exact congrArg some (Subtype.ext hlast)
  · exact List.Nodup.of_map Subtype.val (hmap.symm ▸ hl.2.1)
  · exact (List.isChain_map Subtype.val).1 (hmap.symm ▸ hl.2.2)

/-- `Subtype.val` maps `indGS P`-live lists to `P.GS`-live lists (`proof/cuts.md:24`). -/
private lemma isLive_map_val {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {l' : List ↥P.S}
    (hl' : Walks.IsLive (indGS P) ⟨P.root, P.root_mem⟩ l') :
    Walks.IsLive P.GS P.root (l'.map Subtype.val) := by
  refine ⟨?_, hl'.2.1.map Subtype.val_injective, (List.isChain_map Subtype.val).2 hl'.2.2⟩
  rw [List.getLast?_map, hl'.1]
  rfl

/-- Bare-walk weight `d^{-t}` is at most `2 * liveWt d l` for `l.length = t + 1` (`proof/cuts.md:26`). -/
private lemma inv_pow_le_two_mul_liveWt {V : Type*} {d : ℕ} (hd : 2 ≤ d)
    {t : ℕ} {l : List V} (hlen : l.length = t + 1) :
    ((d : ℝ)⁻¹) ^ t ≤ 2 * Walks.liveWt d l := by
  unfold Walks.liveWt
  cases t with
  | zero =>
    rw [hlen, if_pos (by omega)]
    norm_num
  | succ k =>
    rw [hlen, if_neg (by omega), show k + 1 + 1 - 2 = k by omega, pow_succ']
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hcoeff : (d : ℝ)⁻¹ ≤ 2 * ((d : ℝ) + 1)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hd0 hd1]
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hpow : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ k := by positivity
    calc (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ k
        ≤ (2 * ((d : ℝ) + 1)⁻¹) * ((d : ℝ)⁻¹) ^ k := mul_le_mul_of_nonneg_right hcoeff hpow
      _ = 2 * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ k) := by ring

/-- Prefix-supremum conversion from `IsPathCost` on `↥P.S` to `IsCharge` (`proof/cuts.md:26`). -/
theorem pathCost_to_charge_proof {d : ℕ} (hd : 2 ≤ d) : PathCostToChargeStmt d := by
  intro Zp hZp
  obtain ⟨c, C, hc, hZ⟩ := hZp
  refine ⟨c, ((C + 1 : ℕ) : ℝ), hc, ?_⟩
  intro V _ _ P n hn N
  have hdeg : ∀ v : ↥P.S, (indGS P).degree v ≤ d + 1 := indGS_degree_le P
  obtain ⟨hZp1, hZvert, -⟩ := hZ ↥P.S (indGS P) hdeg
  let r : ↥P.S := ⟨P.root, P.root_mem⟩
  let Φ : List V → ℝ := fun l => Zp ↥P.S (indGS P) (liftPath P l).reverse
  have hΦ1 : ∀ l : List V, 1 ≤ Φ l := fun l => hZp1 (liftPath P l).reverse
  have hΦ0 : ∀ l : List V, 0 ≤ Φ l := fun l => le_trans zero_le_one (hΦ1 l)
  set K : ℝ := 2 * (2 * (Fintype.card ↥P.S : ℝ) + 2) ^ C with hKdef
  have hK : ∀ t : ℕ, ∑ w : Word d t,
      (if (P.bareRun w).isSome then mass d t * Real.exp (c * Φ (SCGreen.barePath P w)) else 0) ≤ K := by
    intro t
    rw [SCGreen.bare_path_mass P hd (fun l => Real.exp (c * Φ l)) t]
    have hbij :
        ∑ l ∈ (Walks.liveSet P.GS P.root).filter (fun l => l.length = t + 1),
          ((d : ℝ)⁻¹) ^ t * Real.exp (c * Φ l) =
        ∑ l' ∈ (Walks.liveSet (indGS P) r).filter (fun l' => l'.length = t + 1),
          ((d : ℝ)⁻¹) ^ t * Real.exp (c * Zp ↥P.S (indGS P) l'.reverse) := by
      refine Finset.sum_bij (fun l _ => liftPath P l) ?_ ?_ ?_ ?_
      · intro l hl
        obtain ⟨hlive, hlen⟩ := Finset.mem_filter.1 hl
        have hlive' := (Walks.mem_liveSet P.GS).1 hlive
        refine Finset.mem_filter.2 ⟨(Walks.mem_liveSet (indGS P)).2 (isLive_liftPath P hlive'), ?_⟩
        have hmap := map_val_liftPath P (mem_S_of_isLive_GS P hlive')
        have := congrArg List.length hmap
        simpa [List.length_map] using this.trans hlen
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 := map_val_liftPath P
          (mem_S_of_isLive_GS P ((Walks.mem_liveSet P.GS).1 (Finset.mem_filter.1 hl₁).1))
        have h2 := map_val_liftPath P
          (mem_S_of_isLive_GS P ((Walks.mem_liveSet P.GS).1 (Finset.mem_filter.1 hl₂).1))
        rw [← h1, ← h2, heq]
      · intro l' hl'
        obtain ⟨hlive', hlen'⟩ := Finset.mem_filter.1 hl'
        have hlive := isLive_map_val P ((Walks.mem_liveSet (indGS P)).1 hlive')
        refine ⟨l'.map Subtype.val, Finset.mem_filter.2 ⟨(Walks.mem_liveSet P.GS).2 hlive, ?_⟩,
          liftPath_map_val P l'⟩
        simpa [List.length_map] using hlen'
      · intro _ _
        rfl
    rw [hbij]
    calc ∑ l' ∈ (Walks.liveSet (indGS P) r).filter (fun l' => l'.length = t + 1),
            ((d : ℝ)⁻¹) ^ t * Real.exp (c * Zp ↥P.S (indGS P) l'.reverse)
        ≤ ∑ l' ∈ (Walks.liveSet (indGS P) r).filter (fun l' => l'.length = t + 1),
            (2 * Walks.liveWt d l') * Real.exp (c * Zp ↥P.S (indGS P) l'.reverse) := by
          refine Finset.sum_le_sum fun l' hl' => ?_
          exact mul_le_mul_of_nonneg_right
            (inv_pow_le_two_mul_liveWt hd (Finset.mem_filter.1 hl').2)
            (Real.exp_pos _).le
      _ = 2 * Walks.vertE (indGS P) d r t
            (fun l' => Real.exp (c * Zp ↥P.S (indGS P) l'.reverse)) := by
          unfold Walks.vertE
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 * (Fintype.card ↥P.S : ℝ) + 2) ^ C :=
          mul_le_mul_of_nonneg_left (hZvert r t) (by norm_num)
  let Z : Word d N → ℝ :=
    fun w => liveMax P.bareLiveP (fun _ w' => Φ (SCGreen.barePath P w')) N w
  have hle_Z : ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
      Φ (SCGreen.barePath P (SCGreen.wpre w t ht)) ≤ Z w := by
    intro w t ht hlive
    exact le_trans
      (le_liveMax P.bareLiveP (fun _ w' => Φ (SCGreen.barePath P w')) t (SCGreen.wpre w t ht) hlive)
      (SCForest.N.fore_liveMax_wpre P.bareLiveP (fun _ w' => Φ (SCGreen.barePath P w')) N w t ht)
  refine ⟨Z, ⟨?_, ?_⟩, hle_Z⟩
  · intro w
    have h0 : P.bareLiveP 0 (SCGreen.wpre w 0 (Nat.zero_le N)) := by
      simp [DirectedProblem.bareLiveP, DirectedProblem.bareRun]
    exact le_trans (hΦ1 _) (hle_Z w 0 (Nat.zero_le N) h0)
  · have hpm := SCForest.pref_max hd P Φ hc.le hΦ0 hK N
    have hcard : Fintype.card ↥P.S = P.S.card := Fintype.card_coe P.S
    have hSn : (P.S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hM1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hMpow1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ C := one_le_pow₀ hM1
    have hK_le : K ≤ 2 * (2 * (n : ℝ) + 2) ^ C := by
      rw [hKdef, hcard]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine pow_le_pow_left₀ (by positivity) ?_ C
      linarith
    have hK0 : 0 ≤ K := by rw [hKdef]; positivity
    calc ∑ w : Word d N, mass d N * Real.exp (c * Z w)
        ≤ 1 + (P.S.card : ℝ) * K := hpm
      _ ≤ 1 + (n : ℝ) * (2 * (2 * (n : ℝ) + 2) ^ C) := by
          have h1 : (P.S.card : ℝ) * K ≤ (n : ℝ) * K := mul_le_mul_of_nonneg_right hSn hK0
          have h2 : (n : ℝ) * K ≤ (n : ℝ) * (2 * (2 * (n : ℝ) + 2) ^ C) :=
            mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg n)
          linarith
      _ ≤ (2 * (n : ℝ) + 2) ^ C + (2 * (n : ℝ)) * (2 * (n : ℝ) + 2) ^ C := by
          linarith
      _ = (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) ^ C := by ring
      _ ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 2) ^ C := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * (n : ℝ) + 2) ^ (C + 1) := by ring
      _ = (2 * (n : ℝ) + 2) ^ (((C + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]

end CritFPTAS.SCCutsUL.N
