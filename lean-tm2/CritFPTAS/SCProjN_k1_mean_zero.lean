import CritFPTAS.SCProjDefs
import CritFPTAS.SCProjN_easy
import CritFPTAS.SCHeatFinal

set_option maxHeartbeats 400000

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj CritFPTAS.SCHeat CritFPTAS.SCHeat.H6R

variable {n : ℕ}

private def bs (u : Pos n) (h : ℕ) : Finset (Pos n) :=
  subtree (blockPos n (u.length + h)) u

private def blam (u : Pos n) (h : ℕ) (t : Pos n → ℝ) (γ : Pos n) : ℝ :=
  if γ.length = u.length + h then t γ / (1 - t γ) else lamc (n + 1)

private lemma mem_blockPos (h : ℕ) (γ : Pos n) :
    γ ∈ blockPos n h ↔ γ.length ≤ h := by
  simp only [blockPos, mem_union, mem_nodes_full, mem_leaves_full]
  omega

private lemma mem_bs (u : Pos n) (h : ℕ) (γ : Pos n) :
    γ ∈ bs u h ↔ u <+: γ ∧ γ.length ≤ u.length + h := by
  simp only [bs, subtree, mem_filter, mem_blockPos]
  tauto

private lemma bs_nil (h : ℕ) : bs ([] : Pos n) h = blockPos n h := by
  simp [bs, subtree_nil]

private lemma bs_zero (u : Pos n) : bs u 0 = {u} := by
  ext γ
  rw [mem_bs, mem_singleton]
  constructor
  · rintro ⟨hp, hl⟩
    have := hp.length_le
    exact (hp.eq_of_length (by simp at hl; omega)).symm
  · rintro rfl
    simp

private lemma bs_child (u : Pos n) (h : ℕ) (i : Fin (n + 1)) :
    subtree (bs u (h + 1)) (u ++ [i]) = bs (u ++ [i]) h := by
  ext γ
  simp only [subtree, mem_filter, mem_bs]
  constructor
  · rintro ⟨⟨hp, hl⟩, hcp⟩
    exact ⟨hcp, by simp at hl ⊢; omega⟩
  · rintro ⟨hcp, hl⟩
    exact ⟨⟨(List.prefix_append u [i]).trans hcp, by simp at hl ⊢; omega⟩, hcp⟩

private lemma bs_root_mem (u : Pos n) (h : ℕ) : u ∈ bs u h := by
  rw [mem_bs]
  simp

private lemma bs_child_not_mem (u : Pos n) (i : Fin (n + 1)) :
    u ++ [i] ∉ bs u 0 := by
  rw [mem_bs]
  intro h
  simp at h

private lemma occMsg_bs_root (u : Pos n) (h : ℕ) (lam : Pos n → ℝ) :
    occMsg (blockPos n (u.length + h)) lam u = occMsg (bs u h) lam u := by
  unfold occMsg bs
  rw [subtree_subtree]
  exact List.prefix_refl u

private lemma blam_pos (hd : 2 ≤ n + 1) (u : Pos n) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ γ : Pos n, γ.length = u.length + h → 0 < t γ ∧ t γ < 1) :
    ∀ γ ∈ bs u h, 0 < blam u h t γ := by
  intro γ hγ
  unfold blam
  split_ifs with hl
  · exact div_pos (ht γ hl).1 (sub_pos.2 (ht γ hl).2)
  · exact lamc_pos hd

private lemma blam_nonneg (hd : 2 ≤ n + 1) (u : Pos n) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ γ : Pos n, γ.length = u.length + h → 0 < t γ ∧ t γ < 1) :
    ∀ γ ∈ bs u h, 0 ≤ blam u h t γ := fun γ hγ => (blam_pos hd u h t ht γ hγ).le

private lemma occMsg_bs (hd : 2 ≤ n + 1) :
    ∀ (h : ℕ) (u : Pos n) (t : Pos n → ℝ),
      (∀ γ : Pos n, γ.length = u.length + h → 0 < t γ ∧ t γ < 1) →
      occMsg (bs u h) (blam u h t) u = fullV h (fun δ => t (u ++ δ)) := by
  intro h
  induction h with
  | zero =>
      intro u t ht
      rw [SCHeat.tree_rec _ _ (blam_nonneg hd u 0 t ht), if_pos (bs_root_mem u 0)]
      have hz : ∀ i : Fin (n + 1), occMsg (bs u 0) (blam u 0 t) (u ++ [i]) = 0 :=
        fun i => occMsg_notMem (bs_child_not_mem u i)
      simp_rw [hz]
      have hu := ht u (by simp)
      simp only [fullV, List.append_nil]
      unfold SCRP.parOcc
      simp only [prod_const_one, mul_one, blam, Nat.add_zero, if_true, sub_zero]
      have hq : 1 - t u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
      field_simp [hq] <;> ring
  | succ h ih =>
      intro u t ht
      rw [SCHeat.tree_rec _ _ (blam_nonneg hd u (h + 1) t ht), if_pos (bs_root_mem u (h + 1))]
      have hc : ∀ i : Fin (n + 1), occMsg (bs u (h + 1)) (blam u (h + 1) t) (u ++ [i]) =
          fullV h (fun δ => t ((u ++ [i]) ++ δ)) := by
        intro i
        rw [occMsg_eq_of_subtree (bs_child u h i), occMsg_bs_root]
        have he : blam u (h + 1) t = blam (u ++ [i]) h t := by
          funext γ
          unfold blam
          rw [show u.length + (h + 1) = (u ++ [i]).length + h by simp; omega]
        rw [he]
        refine ih (u ++ [i]) t ?_
        intro γ hγ
        apply ht
        rw [hγ]
        simp
        omega
      simp_rw [hc]
      have hu : blam u (h + 1) t u = lamc (n + 1) := by
        unfold blam
        rw [if_neg (by simp)]
      rw [hu]
      simp [fullV, psiK, SCRP.parOcc, List.append_assoc]

private lemma postMsg_rec_raw {S : Finset (Pos n)} {lam : Pos n → ℝ}
    (hlam : ∀ v ∈ S, 0 ≤ lam v) {l : ℕ} {β : Finset (Pos n)}
    (hβ : β ⊆ level S l) {u : Pos n} (hu : u ∈ S) (hul : u.length + 2 ≤ l) :
    postMsg S lam l β u = SCRP.parOcc (lam u) (fun i => postMsg S lam l β (u ++ [i])) := by
  have hT : truncPin S l β ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
  have huT : u ∈ truncPin S l β := by
    unfold truncPin
    refine mem_filter.2 ⟨mem_filter.2 ⟨hu, by omega⟩, fun s hs he => ?_⟩
    have hsl := (mem_filter.1 (hβ hs)).2
    have := congrArg List.length he
    rw [List.length_dropLast] at this
    omega
  unfold postMsg
  rw [if_neg (by omega), SCHeat.tree_rec _ _ (fun v hv => hlam v (hT hv)), if_pos huT]
  congr 1
  funext i
  rw [if_neg (by simp; omega)]

private lemma postMsg_full (hd : 2 ≤ n + 1) (l : ℕ) (t : Pos n → ℝ)
    (ht : ∀ γ : Pos n, γ.length = l → 0 < t γ ∧ t γ < 1)
    (β : Finset (Pos n)) (hβ : β ⊆ level (blockPos n l) l) :
    ∀ (h : ℕ) (u : Pos n), u.length + h = l →
      postMsg (blockPos n l) (blam [] l t) l β u =
        fullV h (fun δ => bK (decide (u ++ δ ∈ β))) := by
  intro h
  induction h with
  | zero =>
      intro u hu
      unfold postMsg
      rw [if_pos (by simpa using hu)]
      simp [fullV, ind, bK]
  | succ h ih =>
      intro u hu_len
      have hu : u ∈ blockPos n l := mem_blockPos l u |>.2 (by omega)
      have hlam : blam [] l t u = lamc (n + 1) := by
        unfold blam
        rw [if_neg (by simp; omega)]
      have hpos : ∀ v ∈ blockPos n l, 0 < blam [] l t v := by
        intro v hv
        exact blam_pos hd [] l t (by simpa using ht) v (by simpa only [bs_nil] using hv)
      cases h with
      | zero =>
          unfold postMsg
          rw [if_neg (by omega)]
          have hnon : ∀ v ∈ truncPin (blockPos n l) l β, 0 ≤ blam [] l t v := by
            intro v hv
            exact (hpos v ((filter_subset _ _).trans (filter_subset _ _) hv)).le
          rw [SCHeat.tree_rec _ _ hnon]
          have hz : ∀ i : Fin (n + 1),
              occMsg (truncPin (blockPos n l) l β) (blam [] l t) (u ++ [i]) = 0 := by
            intro i
            apply occMsg_notMem
            intro hm
            have := (mem_filter.1 (mem_filter.1 hm).1).2
            simp at this
            omega
          simp_rw [hz]
          have hpar : SCRP.parOcc (lamc (n + 1)) (fun _ : Fin (n + 1) => 0) =
              lamc (n + 1) / (1 + lamc (n + 1)) := by
            simp [SCRP.parOcc]
          rw [hlam, hpar]
          by_cases huT : u ∈ truncPin (blockPos n l) l β
          · rw [if_pos huT]
            have hvac : ∀ i : Fin (n + 1), u ++ [i] ∉ β := by
              intro i hi
              exact (mem_filter.1 huT).2 (u ++ [i]) hi (by simp)
            simp [fullV, psiK, bK, hvac, SCRP.parOcc]
          · rw [if_neg huT]
            have hex : ∃ s ∈ β, s.dropLast = u := by
              by_contra hn
              push_neg at hn
              exact huT (mem_filter.2 ⟨mem_filter.2 ⟨hu, by omega⟩, hn⟩)
            obtain ⟨s, hs, hsu⟩ := hex
            have hsl : s.length = l := (mem_filter.1 (hβ hs)).2
            have hls : s.length = u.length + 1 := by
              have := congrArg List.length hsu
              rw [List.length_dropLast] at this
              omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), s = u ++ [i] := by
              have hne : s ≠ [] := by
                intro e
                rw [e] at hls
                simp at hls
              refine ⟨s.getLast hne, ?_⟩
              rw [← hsu, List.dropLast_append_getLast hne]
            have hzero : ∏ i : Fin (n + 1),
                (1 - bK (decide (u ++ [i] ∈ β)) : ℝ) = 0 := by
              apply prod_eq_zero (mem_univ i)
              simp [bK, hs]
            simp [fullV, psiK, hzero]
      | succ h =>
          rw [postMsg_rec_raw (S := blockPos n l) (lam := blam [] l t)
            (fun v hv => (hpos v hv).le) hβ hu (by omega)]
          have hc : ∀ i : Fin (n + 1), postMsg (blockPos n l) (blam [] l t) l β (u ++ [i]) =
              fullV (h + 1) (fun δ => bK (decide ((u ++ [i]) ++ δ ∈ β))) := by
            intro i
            apply ih
            simp at hu_len ⊢
            omega
          simp_rw [hc]
          rw [hlam]
          simp [fullV, psiK, SCRP.parOcc, List.append_assoc]

private lemma subtree_bs (u v : Pos n) (h : ℕ) (huv : u <+: v) :
    subtree (bs u h) v = subtree (blockPos n (u.length + h)) v := by
  unfold bs
  exact subtree_subtree _ huv

private lemma blam_root (u : Pos n) (h : ℕ) (t : Pos n → ℝ) :
    blam u h t = blam [] (u.length + h) t := by
  funext γ
  simp [blam]

private lemma postMsg_bs_any (u v : Pos n) (h : ℕ) (t : Pos n → ℝ)
    (β : Finset (Pos n)) (huv : u <+: v) :
    postMsg (bs u h) (blam u h t) (u.length + h) β v =
      postMsg (blockPos n (u.length + h)) (blam [] (u.length + h) t)
        (u.length + h) β v := by
  unfold postMsg
  split_ifs with hv
  · rfl
  · unfold occMsg
    rw [h2u_subtree_truncPin, h2u_subtree_truncPin, subtree_bs u v h huv, blam_root]

private lemma postMsg_subtree (S : Finset (Pos n)) (lam : Pos n → ℝ)
    (l : ℕ) (β : Finset (Pos n)) (c : Pos n) :
    postMsg S lam l β c = postMsg (subtree S c) lam l β c := by
  unfold postMsg
  split_ifs with hc
  · rfl
  · unfold occMsg
    rw [h2u_subtree_truncPin]
    have hT : subtree (truncPin (subtree S c) l β) c = truncPin (subtree S c) l β := by
      unfold subtree
      apply filter_true_of_mem
      intro γ hγ
      exact (mem_filter.1 ((filter_subset _ _) ((filter_subset _ _) hγ))).2
    rw [hT]

private lemma occMsg_block_root (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ γ : Pos n, γ.length = h → 0 < t γ ∧ t γ < 1) :
    occMsg (blockPos n h) (blam [] h t) [] = fullV h t := by
  calc
    occMsg (blockPos n h) (blam [] h t) [] = occMsg (bs [] h) (blam [] h t) [] := by
      simpa using occMsg_bs_root ([] : Pos n) h (blam [] h t)
    _ = fullV h t := by
      simpa using occMsg_bs hd h [] t (by simpa using ht)

private lemma mem_level_bs (u : Pos n) (h : ℕ) (s : Pos n) :
    s ∈ level (bs u h) (u.length + h) ↔ u <+: s ∧ s.length = u.length + h := by
  rw [mem_level, mem_bs]
  constructor
  · rintro ⟨⟨hp, hl⟩, he⟩
    exact ⟨hp, he⟩
  · rintro ⟨hp, he⟩
    exact ⟨⟨hp, by omega⟩, he⟩

private lemma shell_decompose (u s : Pos n) (h : ℕ)
    (hs : s ∈ level (bs u (h + 1)) (u.length + h + 1)) :
    ∃ (j : Fin (n + 1)) (r : Pos n), s = (u ++ [j]) ++ r ∧ r.length = h := by
  have hs' := (mem_level_bs u (h + 1) s).1 (by simpa [Nat.add_assoc] using hs)
  rcases hs'.1 with ⟨r, hr⟩
  have hrl : r.length = h + 1 := by
    have := congrArg List.length hr
    simp at this hs'
    omega
  cases r with
  | nil => simp at hrl
  | cons j r =>
      refine ⟨j, r, ?_, by simpa using hrl⟩
      rw [← hr]
      simp

private lemma level_bs_biUnion (u : Pos n) (h : ℕ) :
    level (sub0 (bs u (h + 1)) u) (u.length + (h + 1)) =
      univ.biUnion fun j : Fin (n + 1) => level (bs (u ++ [j]) h) (u.length + (h + 1)) := by
  ext s
  simp only [mem_biUnion, mem_univ, true_and]
  constructor
  · intro hs
    have hs0 := (mem_level.1 hs)
    have hsu : s ∈ level (bs u (h + 1)) (u.length + (h + 1)) := by
      rw [mem_level_bs]
      have hp := (mem_sub0.1 hs0.1).2.1
      exact ⟨hp, hs0.2⟩
    obtain ⟨j, r, rfl, hrl⟩ := shell_decompose u s h hsu
    refine ⟨j, ?_⟩
    have hm := (mem_level_bs (u ++ [j]) h ((u ++ [j]) ++ r)).2
      ⟨List.prefix_append _ _, by simp at hrl ⊢; omega⟩
    simpa [Nat.add_assoc, Nat.add_comm h 1] using hm
  · rintro ⟨j, hj⟩
    rw [mem_level] at hj ⊢
    have hj0 : s ∈ level (bs (u ++ [j]) h) ((u ++ [j]).length + h) := by
      rw [show (u ++ [j]).length + h = u.length + (h + 1) by simp; omega]
      exact mem_level.2 hj
    have hj' := (mem_level_bs (u ++ [j]) h s).1 hj0
    refine ⟨mem_sub0.2 ⟨?_, (List.prefix_append u [j]).trans hj'.1, ?_⟩, hj.2⟩
    · exact (mem_bs u (h + 1) s).2 ⟨(List.prefix_append u [j]).trans hj'.1, by omega⟩
    · intro he
      have := hj'.1.length_le
      rw [he] at this
      simp at this

private lemma blockPos_zero : blockPos n 0 = {([] : Pos n)} := by
  ext γ
  rw [mem_blockPos, mem_singleton]
  simp

private lemma prod_telescope (H : Fin (n + 1) → ℝ) :
    ∏ i, H i = 1 + ∑ j, (∏ k ∈ univ.filter (· < j), H k) * (H j - 1) := by
  have ht := SCCube.telescope_prod (univ : Finset (Fin (n + 1))) (fun _ => 1) H
  simp only [prod_const_one, mul_one] at ht
  calc
    ∏ i, H i = 1 + (∏ i, H i - 1) := by ring
    _ = 1 + (-(1 - ∏ i, H i)) := by ring
    _ = 1 + (-(∑ q ∈ univ, (∏ p ∈ univ.filter (· < q), H p) * (1 - H q))) := by rw [ht]
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      congr 1
      apply sum_congr rfl
      intro j hj
      ring

private theorem fullV_congr_shell {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (x y : Pos n → 𝕜)
    (hxy : ∀ s, s.length = h → x s = y s) : fullV h x = fullV h y := by
  induction h generalizing x y with
  | zero => simpa only [fullV] using hxy ([] : Pos n) rfl
  | succ h ih =>
    unfold fullV
    apply congrArg (fun q : Fin (n + 1) → 𝕜 => psiK (n := n) (𝕜 := 𝕜) q)
    funext i
    apply ih
    intro s hs
    exact hxy (i :: s) (by simp [hs])

private theorem hK_congr_shell {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜)
    (u u' : Pos n → Bool) (hu : ∀ γ, γ.length = h + 1 → u γ = u' γ) (k : Fin (n + 1)) :
    hK h t u k = hK h t u' k := by
  unfold hK
  have heq : fullV h (fun δ => bK (𝕜 := 𝕜) (u (k :: δ))) =
      fullV h (fun δ => bK (𝕜 := 𝕜) (u' (k :: δ))) := by
    apply fullV_congr_shell
    intro γ hγ
    rw [hu (k :: γ) (by simp [hγ])]
  rw [heq]

private theorem blkA_congr_shell {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜)
    (τ τ' : Pos n → Bool) (hτ : ∀ s, s.length = h → τ s = τ' s) (s : Pos n) :
    blkA h t τ s = blkA h t τ' s := by
  induction h generalizing t τ τ' s with
  | zero => simp [blkA]
  | succ h ih =>
    cases s with
    | nil => simp [blkA]
    | cons j s =>
      have hbranch : ∀ γ, γ.length = h → τ (j :: γ) = τ' (j :: γ) := by
        intro γ hγ
        exact hτ (j :: γ) (by simp [hγ])
      have hu : ∀ γ, γ.length = h + 1 →
          Function.update τ (j :: s) true γ = Function.update τ' (j :: s) true γ := by
        intro γ hγ
        by_cases hks : γ = j :: s
        · simp [hks]
        · rw [Function.update_of_ne hks, Function.update_of_ne hks, hτ γ hγ]
      simp only [blkA, k2F, hK_congr_shell h t _ _ hτ,
        hK_congr_shell h t _ _ hu, ih _ _ _ hbranch]

private lemma center_H (p r : ℝ) (hp : 1 - p ≠ 0) :
    r - p = -(1 - p) * ((1 - r) / (1 - p) - 1) := by
  have he : (1 - r) / (1 - p) - 1 = (p - r) / (1 - p) := by
    rw [div_sub_one hp]
    congr 1
    ring
  rw [he]
  field_simp [hp]
  ring

private lemma block_rep (hd : 2 ≤ n + 1) :
    ∀ (h : ℕ) (u : Pos n) (t : Pos n → ℝ),
      (∀ γ : Pos n, γ.length = u.length + h → 0 < t γ ∧ t γ < 1) →
      ∀ (β : Finset (Pos n)), β ⊆ level (bs u h) (u.length + h) →
      postMsg (bs u h) (blam u h t) (u.length + h) β u - fullV h (fun δ => t (u ++ δ)) =
        ∑ s ∈ level (bs u h) (u.length + h),
          blkA h (fun δ => t (u ++ δ)) (fun δ => decide (u ++ δ ∈ β)) (s.drop u.length) *
            condLev (bs u h) (blam u h t) (u.length + h) (Ysh (bs u h) (blam u h t) s) β := by
  classical
  intro h
  induction h with
  | zero =>
      intro u t ht β hβ
      have hpos : ∀ v ∈ bs u 0, 0 < blam u 0 t v := blam_pos hd u 0 t ht
      have hs : u ∈ level (bs u 0) (u.length + 0) := by simp [level, bs_zero]
      have hocc : occMsg (bs u 0) (blam u 0 t) u = t u := by
        rw [occMsg_bs hd 0 u t ht]
        simp [fullV]
      have hY : ∀ I : Cfg (bs u 0), Ysh (bs u 0) (blam u 0 t) u I.1 =
          ind u (lev (u.length + 0) I.1) - t u := by
        intro I
        have hp : parInd u I.1 = 0 := by
          unfold parInd
          by_cases hu : u = []
          · simp [hu]
          · rw [if_neg]
            intro hm
            have hm' := cfg_sub I hm.2
            rw [bs_zero, mem_singleton] at hm'
            have := congrArg List.length hm'
            rw [List.length_dropLast] at this
            have hlen : 0 < u.length := List.length_pos_iff.mpr hu
            omega
        rw [Ysh, hocc, ind_lev (l := u.length + 0) (s := u) (by simp), hp]
        ring
      have hc : condLev (bs u 0) (blam u 0 t) (u.length + 0)
          (Ysh (bs u 0) (blam u 0 t) u) β = ind u β - t u := by
        rw [condLev_congr (Y' := fun J => ind u (lev (u.length + 0) J) - t u) hY]
        exact condLev_lev hpos (fun γ => ind u γ - t u) hβ
      rw [show level (bs u 0) (u.length + 0) = {u} by simp [level, bs_zero], sum_singleton]
      simpa [postMsg, fullV, blkA, ind] using hc.symm
  | succ h ih =>
      intro u t ht β hβ
      let S := bs u (h + 1)
      let lam := blam u (h + 1) t
      let l := u.length + (h + 1)
      have hpos : ∀ v ∈ S, 0 < lam v := blam_pos hd u (h + 1) t ht
      have hnon : ∀ v ∈ S, 0 ≤ lam v := fun v hv => (hpos v hv).le
      have hu : u ∈ S := bs_root_mem u (h + 1)
      have hul : u.length < l := by simp [l]
      have hocc : occMsg S lam u = fullV (h + 1) (fun δ => t (u ++ δ)) :=
        occMsg_bs hd (h + 1) u t ht
      have hq : 0 < 1 - fullV (h + 1) (fun δ => t (u ++ δ)) := by
        rw [← hocc]
        exact SCHeat.N.h4b_q_pos S lam hnon u
      have hβg : β ⊆ level (blockPos n l) l := by
        intro s hs
        have hs' := (mem_bs u (h + 1) s).1 (mem_level.1 (hβ hs)).1
        exact mem_level.2 ⟨(mem_blockPos l s).2 (by dsimp [l]; omega),
          mem_level.1 (hβ hs) |>.2⟩
      have hpost_child : ∀ j : Fin (n + 1),
          postMsg S lam l β (u ++ [j]) =
            fullV h (fun δ => bK (decide ((u ++ [j]) ++ δ ∈ β))) := by
        intro j
        have he : postMsg S lam l β (u ++ [j]) =
            postMsg (blockPos n l) (blam [] l t) l β (u ++ [j]) := by
          simpa [S, lam, l] using postMsg_bs_any u (u ++ [j]) (h + 1) t β
            (List.prefix_append u [j])
        rw [he]
        exact postMsg_full hd l t (by simpa [l] using ht) β hβg h (u ++ [j]) (by simp [l]; omega)
      have hocc_child : ∀ j : Fin (n + 1),
          occMsg S lam (u ++ [j]) = fullV h (fun δ => t ((u ++ [j]) ++ δ)) := by
        intro j
        have hsub : subtree S (u ++ [j]) = subtree (blockPos n l) (u ++ [j]) := by
          simpa [S, l] using subtree_bs u (u ++ [j]) (h + 1) (List.prefix_append u [j])
        have he : lam = blam [] l t := by simp [lam, l, blam_root]
        calc
          occMsg S lam (u ++ [j]) = occMsg (blockPos n l) (blam [] l t) (u ++ [j]) := by
            unfold occMsg
            rw [hsub, he]
          _ = occMsg (bs (u ++ [j]) h) (blam [] l t) (u ++ [j]) := by
            have hlen : (u ++ [j]).length + h = l := by simp [l]; omega
            rw [← hlen]
            exact occMsg_bs_root (u ++ [j]) h (blam [] ((u ++ [j]).length + h) t)
          _ = occMsg (bs (u ++ [j]) h) (blam (u ++ [j]) h t) (u ++ [j]) := by
            have hlen : (u ++ [j]).length + h = l := by simp [l]; omega
            rw [show blam [] l t = blam (u ++ [j]) h t by
              calc
                blam [] l t = blam [] ((u ++ [j]).length + h) t := congrArg (fun m => blam [] m t) hlen.symm
                _ = blam (u ++ [j]) h t := (blam_root (u ++ [j]) h t).symm]
          _ = _ := by
            apply occMsg_bs hd
            intro γ hγ
            apply ht
            simp [l] at hγ ⊢
            omega
      have hH_child : ∀ (j : Fin (n + 1)) (γ : Finset (Pos n)), γ ⊆ level S l →
          Hrat S lam l γ (u ++ [j]) = hK h (fun δ => t (u ++ δ))
            (fun δ => decide (u ++ δ ∈ γ)) j := by
        intro j γ hγ
        have hγg : γ ⊆ level (blockPos n l) l := by
          intro s hs
          have hs' := (mem_bs u (h + 1) s).1 (mem_level.1 (hγ hs)).1
          exact mem_level.2 ⟨(mem_blockPos l s).2 (by dsimp [l]; omega),
            mem_level.1 (hγ hs) |>.2⟩
        have hp : postMsg S lam l γ (u ++ [j]) =
            fullV h (fun δ => bK (decide ((u ++ [j]) ++ δ ∈ γ))) := by
          have he : postMsg S lam l γ (u ++ [j]) =
              postMsg (blockPos n l) (blam [] l t) l γ (u ++ [j]) := by
            simpa [S, lam, l] using postMsg_bs_any u (u ++ [j]) (h + 1) t γ
              (List.prefix_append u [j])
          rw [he]
          exact postMsg_full hd l t (by simpa [l] using ht) γ hγg h (u ++ [j]) (by simp [l]; omega)
        unfold Hrat hK
        rw [hp, hocc_child]
        congr 2 <;> apply congrArg (fullV h) <;> funext δ <;>
          simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hroot : postMsg S lam l β u - fullV (h + 1) (fun δ => t (u ++ δ)) =
          -(1 - fullV (h + 1) (fun δ => t (u ++ δ))) * (Hrat S lam l β u - 1) := by
        unfold Hrat
        rw [hocc]
        exact center_H _ _ hq.ne'
      have hH : Hrat S lam l β u =
          1 / (1 - fullV (h + 1) (fun δ => t (u ++ δ)) +
            fullV (h + 1) (fun δ => t (u ++ δ)) * ∏ j, Hrat S lam l β (u ++ [j])) := by
        rw [SCHeat.h3 S lam hnon l β hβ u hu hul, hocc]
      have hqc : ∀ j : Fin (n + 1), 0 < 1 - fullV h (fun δ => t ((u ++ [j]) ++ δ)) := by
        intro j
        rw [← hocc_child j]
        exact SCHeat.N.h4b_q_pos S lam hnon (u ++ [j])
      let a' : Pos n → Finset (Pos n) → ℝ := fun s γ =>
        (match s.drop u.length with
        | [] => 0
        | j :: r =>
            (-(fullV (h + 1) (fun δ => t (u ++ δ)) *
              (1 - fullV (h + 1) (fun δ => t (u ++ δ))) /
                (1 - fullV h (fun δ => t ((u ++ [j]) ++ δ))))) *
              (∏ k ∈ univ.filter (· < j), Hrat S lam l γ (u ++ [k])) *
              blkA h (fun δ => t ((u ++ [j]) ++ δ))
                (fun δ => decide ((u ++ [j]) ++ δ ∈ γ ∩ bs (u ++ [j]) h)) r)
      have hG : ∀ γ ⊆ level (sub0 S u) l,
          (postMsg S lam l γ u - fullV (h + 1) (fun δ => t (u ++ δ))) / Hrat S lam l γ u =
            ∑ s ∈ level (sub0 S u) l, a' s (γ.erase s) *
              condLev (sub0 S u) lam l (Ysh (sub0 S u) lam s) γ := by
        intro γ hγ
        have hSr : subtree S u = S := by simp [S, bs, subtree]
        have hγS : γ ⊆ level S l := by
          rw [level_sub0 hul, hSr] at hγ
          exact hγ
        have hr : postMsg S lam l γ u - fullV (h + 1) (fun δ => t (u ++ δ)) =
            -(1 - fullV (h + 1) (fun δ => t (u ++ δ))) * (Hrat S lam l γ u - 1) := by
          unfold Hrat
          rw [hocc]
          exact center_H _ _ hq.ne'
        have hHγ : Hrat S lam l γ u =
            1 / (1 - fullV (h + 1) (fun δ => t (u ++ δ)) +
              fullV (h + 1) (fun δ => t (u ++ δ)) * ∏ j, Hrat S lam l γ (u ++ [j])) := by
          rw [SCHeat.h3 S lam hnon l γ hγS u hu hul, hocc]
        have hden : 0 < 1 - fullV (h + 1) (fun δ => t (u ++ δ)) +
            fullV (h + 1) (fun δ => t (u ++ δ)) * ∏ j, Hrat S lam l γ (u ++ [j]) := by
          simpa [hocc] using h3_den_pos (S := S) (lam := lam) hpos γ hu
        have hHne : Hrat S lam l γ u ≠ 0 := by
          rw [hHγ]
          exact one_div_ne_zero hden.ne'
        have hdiv : (postMsg S lam l γ u - fullV (h + 1) (fun δ => t (u ++ δ))) /
            Hrat S lam l γ u = fullV (h + 1) (fun δ => t (u ++ δ)) *
              (1 - fullV (h + 1) (fun δ => t (u ++ δ))) *
              (∑ j, (∏ k ∈ univ.filter (· < j), Hrat S lam l γ (u ++ [k])) *
                (Hrat S lam l γ (u ++ [j]) - 1)) := by
          have htel := prod_telescope (n := n) (fun j => Hrat S lam l γ (u ++ [j]))
          calc
            (postMsg S lam l γ u - fullV (h + 1) (fun δ => t (u ++ δ))) / Hrat S lam l γ u =
                (-(1 - fullV (h + 1) (fun δ => t (u ++ δ))) *
                  (Hrat S lam l γ u - 1)) / Hrat S lam l γ u := by rw [hr]
            _ = -(1 - fullV (h + 1) (fun δ => t (u ++ δ))) *
                (1 - 1 / Hrat S lam l γ u) := by field_simp [hHne]
            _ = -(1 - fullV (h + 1) (fun δ => t (u ++ δ))) *
                (1 - (1 - fullV (h + 1) (fun δ => t (u ++ δ)) +
                  fullV (h + 1) (fun δ => t (u ++ δ)) * ∏ j, Hrat S lam l γ (u ++ [j]))) := by
                    rw [hHγ]
                    simp [hden.ne']
            _ = fullV (h + 1) (fun δ => t (u ++ δ)) *
                (1 - fullV (h + 1) (fun δ => t (u ++ δ))) * (∏ j, Hrat S lam l γ (u ++ [j]) - 1) := by ring
            _ = _ := by rw [htel]; ring
        rw [hdiv, Finset.mul_sum]
        have hdisj : ∀ j ∈ (univ : Finset (Fin (n + 1))), ∀ k ∈ univ, j ≠ k →
            Disjoint (level (bs (u ++ [j]) h) l) (level (bs (u ++ [k]) h) l) := by
          intro j _ k _ hjk
          rw [disjoint_left]
          intro s hsj hsk
          have hsj' : s ∈ level (bs (u ++ [j]) h) ((u ++ [j]).length + h) := by
            have hlen : (u ++ [j]).length + h = l := by simp [l]; omega
            rwa [hlen]
          have hsk' : s ∈ level (bs (u ++ [k]) h) ((u ++ [k]).length + h) := by
            have hlen : (u ++ [k]).length + h = l := by simp [l]; omega
            rwa [hlen]
          have hpj := (mem_level_bs (u ++ [j]) h s).1 hsj' |>.1
          have hpk := (mem_level_bs (u ++ [k]) h s).1 hsk' |>.1
          exact hjk (pre_child_eq hpj hpk)
        rw [show level (sub0 S u) l = univ.biUnion
            (fun j : Fin (n + 1) => level (bs (u ++ [j]) h) l) by
              simpa [S, l] using level_bs_biUnion u h]
        rw [sum_biUnion hdisj]
        apply sum_congr rfl
        intro j hj
        let T := bs (u ++ [j]) h
        let γj := γ ∩ T
        have hlen : (u ++ [j]).length + h = l := by simp [l]; omega
        have hsub : subtree S (u ++ [j]) = T := by simp [S, T, bs_child]
        have hlam : lam = blam (u ++ [j]) h t := by
          calc
            lam = blam [] l t := by simp [lam, l, blam_root]
            _ = blam [] ((u ++ [j]).length + h) t := congrArg (fun m => blam [] m t) hlen.symm
            _ = blam (u ++ [j]) h t := (blam_root (u ++ [j]) h t).symm
        have htj : ∀ z : Pos n, z.length = (u ++ [j]).length + h → 0 < t z ∧ t z < 1 := by
          intro z hz
          apply ht
          rw [hlen] at hz
          exact hz
        have hγj : γj ⊆ level T ((u ++ [j]).length + h) := by
          intro s hs
          have hsγ := (mem_inter.1 hs).1
          have hsT := (mem_inter.1 hs).2
          exact mem_level.2 ⟨hsT, by
            have hsl := mem_level.1 (hγS hsγ) |>.2
            rw [hlen]
            exact hsl⟩
        have hI := ih (u ++ [j]) t htj γj hγj
        rw [hlen] at hI
        have hloc : postMsg T lam l γ (u ++ [j]) = postMsg T lam l γj (u ++ [j]) := by
          apply postMsg_local
          intro s hcs
          constructor
          · intro hs
            refine mem_inter.2 ⟨hs, (mem_bs (u ++ [j]) h s).2 ⟨hcs, ?_⟩⟩
            have hsl := mem_level.1 (hγS hs) |>.2
            omega
          · intro hs
            exact (mem_inter.1 hs).1
        have hps := postMsg_subtree S lam l γ (u ++ [j])
        rw [hsub] at hps
        have hprel : postMsg T (blam (u ++ [j]) h t) l γj (u ++ [j]) =
            postMsg S lam l γ (u ++ [j]) := by
          rw [← hlam, ← hloc]
          exact hps.symm
        rw [hprel, ← hlam] at hI
        have hrchild : postMsg S lam l γ (u ++ [j]) - fullV h (fun δ => t ((u ++ [j]) ++ δ)) =
            -(1 - fullV h (fun δ => t ((u ++ [j]) ++ δ))) * (Hrat S lam l γ (u ++ [j]) - 1) := by
          unfold Hrat
          rw [hocc_child]
          exact center_H _ _ (hqc j).ne'
        have hdiff : Hrat S lam l γ (u ++ [j]) - 1 =
            -(postMsg S lam l γ (u ++ [j]) - fullV h (fun δ => t ((u ++ [j]) ++ δ))) /
              (1 - fullV h (fun δ => t ((u ++ [j]) ++ δ))) := by
          unfold Hrat
          rw [hocc_child, div_sub_one (hqc j).ne']
          ring
        calc
          fullV (h + 1) (fun δ => t (u ++ δ)) * (1 - fullV (h + 1) (fun δ => t (u ++ δ))) *
              ((∏ k ∈ univ.filter (· < j), Hrat S lam l γ (u ++ [k])) *
                (Hrat S lam l γ (u ++ [j]) - 1)) =
            (-(fullV (h + 1) (fun δ => t (u ++ δ)) *
              (1 - fullV (h + 1) (fun δ => t (u ++ δ))) /
                (1 - fullV h (fun δ => t ((u ++ [j]) ++ δ))))) *
              (∏ k ∈ univ.filter (· < j), Hrat S lam l γ (u ++ [k])) *
                (postMsg S lam l γ (u ++ [j]) - fullV h (fun δ => t ((u ++ [j]) ++ δ))) := by
                  rw [hdiff]
                  field_simp [(hqc j).ne']
          _ = (-(fullV (h + 1) (fun δ => t (u ++ δ)) *
              (1 - fullV (h + 1) (fun δ => t (u ++ δ))) /
                (1 - fullV h (fun δ => t ((u ++ [j]) ++ δ))))) *
              (∏ k ∈ univ.filter (· < j), Hrat S lam l γ (u ++ [k])) *
                (∑ s ∈ level T l, blkA h (fun δ => t ((u ++ [j]) ++ δ))
                  (fun δ => decide ((u ++ [j]) ++ δ ∈ γj)) (s.drop (u ++ [j]).length) *
                    condLev T lam l (Ysh T lam s) γj) := by rw [hI]
          _ = ∑ s ∈ level T l, a' s (γ.erase s) *
              condLev (sub0 S u) lam l (Ysh (sub0 S u) lam s) γ := by
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro s hs
            have hs0 : s ∈ level T ((u ++ [j]).length + h) := by rwa [hlen]
            have hspre := (mem_bs (u ++ [j]) h s).1 (mem_level.1 hs0).1 |>.1
            obtain ⟨r, rfl⟩ := hspre
            have hrl : r.length = h := by
              have hsl := mem_level.1 hs0 |>.2
              simp at hsl
              omega
            have hsT : (u ++ [j]) ++ r ∈ subtree (sub0 S u) (u ++ [j]) := by
              rw [subtree_sub0 S (List.prefix_append u [j]) (by simp), hsub]
              exact mem_level.1 hs |>.1
            have hcond := condLev_T (X := sub0 S u) (lam := lam) (v := u)
              (fun X μ v F => SCHeat.N.cfg_split X μ v F) j
              (sub0_strict S u) (fun x hx => hpos x (mem_sub0.1 hx).1) l hsT hγ
            rw [show subtree (sub0 S u) (u ++ [j]) = T by
              rw [subtree_sub0 S (List.prefix_append u [j]) (by simp), hsub]] at hcond
            change condLev (sub0 S u) lam l (Ysh (sub0 S u) lam ((u ++ [j]) ++ r)) γ =
              condLev T lam l (Ysh T lam ((u ++ [j]) ++ r)) γj at hcond
            rw [hcond]
            have hprev : (∏ k ∈ univ.filter (· < j), Hrat S lam l (γ.erase ((u ++ [j]) ++ r)) (u ++ [k])) =
                ∏ k ∈ univ.filter (· < j), Hrat S lam l γ (u ++ [k]) := by
              apply prod_congr rfl
              intro k hk
              apply Hrat_local
              intro z hz
              by_cases hzr : z = (u ++ [j]) ++ r
              · subst z
                have hkj : k = j := pre_child_eq hz (List.prefix_append _ _)
                exact absurd hkj (ne_of_lt (mem_filter.1 hk).2)
              · have hzr' : z ≠ u ++ j :: r := by simpa using hzr
                simp [hzr, hzr']
            have hset : (γ.erase ((u ++ [j]) ++ r)) ∩ T = γj.erase ((u ++ [j]) ++ r) := by
              simp [γj, erase_inter]
            have hupd : (fun δ => decide ((u ++ [j]) ++ δ ∈ γj.erase ((u ++ [j]) ++ r))) =
                Function.update (fun δ => decide ((u ++ [j]) ++ δ ∈ γj)) r false := by
              funext δ
              by_cases hdr : δ = r
              · subst δ
                simp
              · simp [Function.update_of_ne, hdr]
            have hdropU : List.drop u.length ((u ++ [j]) ++ r) = j :: r := by simp
            have hdropC : List.drop (u ++ [j]).length ((u ++ [j]) ++ r) = r := by simp
            rw [hdropC]
            have hcoef : blkA h (fun δ => t ((u ++ [j]) ++ δ))
                (fun δ => decide ((u ++ [j]) ++ δ ∈ γ.erase ((u ++ [j]) ++ r) ∩ bs (u ++ [j]) h)) r =
                blkA h (fun δ => t ((u ++ [j]) ++ δ))
                  (fun δ => decide ((u ++ [j]) ++ δ ∈ γj)) r := by
              rw [show (γ.erase ((u ++ [j]) ++ r)) ∩ bs (u ++ [j]) h =
                γj.erase ((u ++ [j]) ++ r) by simpa [T] using hset]
              rw [hupd, N.blkA_omit]
            simp only [a', hdropU, hprev]
            rw [hcoef]
            ring
      have htr := H6R.transfer (S := S) (lam := lam) (l := l)
        (fun X μ v F => SCHeat.N.cfg_split X μ v F)
        (fun X μ hμ l' γ hγ v hv hvl => SCHeat.h3 X μ hμ l' γ hγ v hv hvl)
        (fun X μ hμ l' s hs A g => SCHeat.h5_ident X μ hμ l' s hs A g)
        hpos hu hul (fun γ => postMsg S lam l γ u - fullV (h + 1) (fun δ => t (u ++ δ)))
        a' hG β (by
          have hSr : subtree S u = S := by simp [S, bs, subtree]
          simpa [S, l, hSr] using hβ)
      have hSr : subtree S u = S := by simp [S, bs, subtree]
      rw [hSr] at htr
      rw [htr]
      apply sum_congr rfl
      intro s hs
      obtain ⟨j, r, rfl, hrl⟩ := shell_decompose u s h (by simpa [S, l, Nat.add_assoc] using hs)
      let T := bs (u ++ [j]) h
      have hsS : (u ++ [j]) ++ r ∈ level S l := by simpa [S, l] using hs
      have hprev : (∏ k ∈ univ.filter (· < j),
          Hrat S lam l (β.erase ((u ++ [j]) ++ r)) (u ++ [k])) =
          ∏ k ∈ univ.filter (· < j), hK h (fun δ => t (u ++ δ))
            (fun δ => decide (u ++ δ ∈ β)) k := by
        apply prod_congr rfl
        intro k hk
        rw [← hH_child k β hβ]
        apply Hrat_local
        intro z hz
        by_cases hzr : z = (u ++ [j]) ++ r
        · subst z
          have hkj : k = j := pre_child_eq hz (List.prefix_append _ _)
          exact absurd hkj (ne_of_lt (mem_filter.1 hk).2)
        · have hzr' : z ≠ u ++ j :: r := by simpa using hzr
          simp [hzr, hzr']
      let γins := insert ((u ++ [j]) ++ r) (β.erase ((u ++ [j]) ++ r))
      have hγins : γins ⊆ level S l := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hsS
        · exact hβ (mem_of_mem_erase hz)
      have hτins : (fun δ => decide (u ++ δ ∈ γins)) =
          Function.update (fun δ => decide (u ++ δ ∈ β)) (j :: r) true := by
        funext δ
        by_cases hd : δ = j :: r
        · subst δ
          simp [γins]
        · have hne : u ++ δ ≠ (u ++ [j]) ++ r := by
            intro he
            apply hd
            have he' := congrArg (fun z => z.drop u.length) he
            simpa using he'
          simp [γins, Function.update_of_ne, hd, hne]
      have hHins : Hrat S lam l γins u =
          1 / ((1 - fullV (h + 1) (fun δ => t (u ++ δ))) +
            fullV (h + 1) (fun δ => t (u ++ δ)) *
              ∏ k, hK h (fun δ => t (u ++ δ))
                (Function.update (fun δ => decide (u ++ δ ∈ β)) (j :: r) true) k) := by
        rw [SCHeat.h3 S lam hnon l γins hγins u hu hul, hocc]
        have hprod : (∏ k, Hrat S lam l γins (u ++ [k])) =
            ∏ k, hK h (fun δ => t (u ++ δ))
              (Function.update (fun δ => decide (u ++ δ ∈ β)) (j :: r) true) k := by
          apply prod_congr rfl
          intro k hk
          rw [hH_child k γins hγins, hτins]
        rw [hprod]
      have hset : (β.erase ((u ++ [j]) ++ r)) ∩ T = (β ∩ T).erase ((u ++ [j]) ++ r) := by
        simp [erase_inter]
      have hupd : (fun δ => decide ((u ++ [j]) ++ δ ∈ (β ∩ T).erase ((u ++ [j]) ++ r))) =
          Function.update (fun δ => decide ((u ++ [j]) ++ δ ∈ β ∩ T)) r false := by
        funext δ
        by_cases hdr : δ = r
        · subst δ
          simp
        · simp [Function.update_of_ne, hdr]
      have hfun : (fun δ => decide ((u ++ [j]) ++ δ ∈ β ∩ T)) =
          (fun δ => decide ((u ++ [j]) ++ δ ∈ β)) := by
        funext δ
        refine decide_eq_decide.2 ⟨fun hm => (mem_inter.1 hm).1, fun hm => mem_inter.2 ⟨hm, ?_⟩⟩
        have hsl := mem_level.1 (hβ hm) |>.2
        exact (mem_bs (u ++ [j]) h _).2
          ⟨List.prefix_append _ _, by simp at hsl ⊢; omega⟩
      have hdropU : List.drop u.length ((u ++ [j]) ++ r) = j :: r := by simp
      have hcoef : blkA h (fun δ => t ((u ++ [j]) ++ δ))
          (fun δ => decide ((u ++ [j]) ++ δ ∈ β.erase ((u ++ [j]) ++ r) ∩ bs (u ++ [j]) h)) r =
          blkA h (fun δ => t ((u ++ [j]) ++ δ))
            (fun δ => decide ((u ++ [j]) ++ δ ∈ β)) r := by
        rw [show (β.erase ((u ++ [j]) ++ r)) ∩ bs (u ++ [j]) h =
          (β ∩ T).erase ((u ++ [j]) ++ r) by simpa [T] using hset]
        rw [hupd, N.blkA_omit, hfun]
      simp only [a', hdropU, hprev]
      rw [hcoef]
      rw [show insert ((u ++ [j]) ++ r) (β.erase ((u ++ [j]) ++ r)) = γins from rfl, hHins]
      simp only [blkA, k2F, S, lam, l, List.append_assoc, List.singleton_append]
      ring

private lemma hcE_congr_lam (S : Finset (Pos n)) {lam₁ lam₂ : Pos n → ℝ}
    (h : ∀ w ∈ S, lam₁ w = lam₂ w) (f : Finset (Pos n) → ℝ) :
    hcE S lam₁ f = hcE S lam₂ f := by
  have hwt : ∀ I : Cfg S, wt S lam₁ I = wt S lam₂ I := fun I => by
    unfold wt hcWt
    have hsub : I.1 ⊆ S := (mem_indepSets_iff (treeG (Fin (n + 1)))).1 I.2 |>.1
    exact prod_congr rfl fun w hw => h w (hsub hw)
  unfold hcE hcZ
  simp only [hwt]

private lemma condLev_congr_fiber {S : Finset (Pos n)} {lam : Pos n → ℝ} {l : ℕ}
    {β : Finset (Pos n)} {Y Y' : Finset (Pos n) → ℝ}
    (h : ∀ I : Cfg S, lev l I.1 = β → Y I.1 = Y' I.1) :
    condLev S lam l Y β = condLev S lam l Y' β := by
  unfold condLev
  congr 1
  apply sum_congr rfl
  intro I hI
  by_cases hlev : lev l I.1 = β
  · rw [if_pos hlev, if_pos hlev, h I hlev]
  · rw [if_neg hlev, if_neg hlev]

private lemma level_blockPos (h : ℕ) :
    level (blockPos n h) h = leaves (full h : PTree n) := by
  ext s
  simp only [level, mem_filter, mem_blockPos, mem_leaves_full]
  omega

private lemma truncPin_block (h : ℕ) (τ : Pos n → Bool) :
    truncPin (blockPos n h) h ((leaves (full h : PTree n)).filter fun s => τ s = true) =
      blkFree h τ := by
  ext γ
  simp only [truncPin, mem_filter, mem_blockPos, blkFree, mem_nodes_full]
  constructor
  · rintro ⟨⟨hle, hlt⟩, hp⟩
    refine ⟨hlt, fun i => ?_⟩
    intro hi
    exact hp (γ ++ [i]) hi (by simp)
  · rintro ⟨hlt, hf⟩
    refine ⟨⟨by omega, hlt⟩, fun s hs hsp => ?_⟩
    have hs' := hs
    have hne : s ≠ [] := by
      intro he
      subst s
      simp at hsp hs'
      subst γ
      have := (mem_leaves_full h ([] : Pos n)).1 hs'.1
      omega
    let i : Fin (n + 1) := s.getLast hne
    have hsi : s = γ ++ [i] := by
      rw [← hsp, List.dropLast_append_getLast hne]
    apply hf i
    constructor
    · rw [← hsi]
      exact hs'.1
    · rw [← hsi]
      exact hs'.2

private lemma occMsg_shell (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ γ : Pos n, γ.length = h → 0 < t γ ∧ t γ < 1)
    (s : Pos n) (hs : s.length = h) :
    occMsg (blockPos n h) (blam [] h t) s = t s := by
  have hsub : subtree (blockPos n h) s = bs s 0 := by simp [bs, hs]
  have hlam : blam [] h t = blam s 0 t := by
    calc
      blam [] h t = blam [] (s.length + 0) t := by simp [hs]
      _ = blam s 0 t := (blam_root s 0 t).symm
  unfold occMsg
  rw [hsub, hlam]
  have hsubself : subtree ({s} : Finset (Pos n)) s = {s} := by
    unfold subtree
    apply filter_true_of_mem
    intro γ hγ
    rw [mem_singleton] at hγ
    subst γ
    exact List.prefix_refl s
  have ho := occMsg_bs hd 0 s t (by simpa [hs] using ht)
  unfold occMsg at ho
  rw [bs_zero, hsubself] at ho
  rw [bs_zero]
  simpa [fullV] using ho

/-- Frozen K1-MEAN statement, proved in this module. -/
theorem k1_mean_zero_proof (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ s ∈ leaves (full h : PTree n), 0 < t s ∧ t s < 1) (τ : Pos n → Bool) :
    ∑ I : hcΩ (tG n) (blkFree h τ),
      hcWt (tG n) (blkFree h τ) (fun _ => lamc (n + 1)) I * blkW (𝕜 := ℝ) h t τ I.1 = 0 := by
  classical
  cases h with
  | zero =>
      simp [blkW, blkFree, nodes, full, blkSpin, leaves, blkA, parS, bK, fullV]
  | succ h =>
      let H := h + 1
      let S := blockPos n H
      let β := (leaves (full H : PTree n)).filter fun s => τ s = true
      have ht' : ∀ γ : Pos n, γ.length = H → 0 < t γ ∧ t γ < 1 := by
        intro γ hγ
        exact ht γ ((mem_leaves_full H γ).2 hγ)
      have hβ : β ⊆ level S H := by
        intro s hs
        rw [level_blockPos]
        exact (mem_filter.1 hs).1
      have hrep := block_rep hd H [] t (by simpa using ht') β (by simpa [S, bs_nil] using hβ)
      simp only [bs_nil, List.length_nil, zero_add, List.drop_zero, List.nil_append] at hrep
      have hA : ∀ s, blkA H t (fun δ => decide (δ ∈ β)) s = blkA H t τ s := by
        intro s
        apply blkA_congr_shell
        intro z hz
        cases hzt : τ z <;> simp [β, mem_leaves_full, hz, hzt]
      simp_rw [hA] at hrep
      have hpos : ∀ v ∈ S, 0 < blam [] H t v := by
        intro v hv
        exact blam_pos hd [] H t (by simpa using ht') v (by simpa only [bs_nil] using hv)
      have hcroot : condLev S (blam [] H t) H (fun J => ind [] J - fullV H t) β =
          postMsg S (blam [] H t) H β [] - fullV H t := by
        rw [h2u_condLev_sub_const hpos hβ, h2u_condLev_root hpos (by omega) hβ]
      rw [← hcroot] at hrep
      let T := truncPin S H β
      have hup := h2u_condLev_upper hpos hβ (fun K => ind [] K - fullV H t)
      have hrootUp : condLev S (blam [] H t) H (fun J => ind [] J - fullV H t) β =
          hcE T (blam [] H t) (fun K => ind [] K - fullV H t) := by
        calc
          condLev S (blam [] H t) H (fun J => ind [] J - fullV H t) β =
              condLev S (blam [] H t) H
                (fun J => ind [] (J.filter fun γ => γ.length < H) - fullV H t) β := by
                  apply condLev_congr
                  intro I
                  unfold ind
                  simp [show 0 < H by omega]
          _ = _ := hup
      rw [hrootUp] at hrep
      have hsUp : ∀ s ∈ level S H,
          condLev S (blam [] H t) H (Ysh S (blam [] H t) s) β =
            hcE T (blam [] H t) (fun K => ind s β - t s * (1 - parInd s K)) := by
        intro s hs
        have hsl := mem_level.1 hs |>.2
        have hsne : s ≠ [] := by
          intro he
          subst s
          simp at hsl
        have hocc : occMsg S (blam [] H t) s = t s := by
          exact occMsg_shell hd H t ht' s hsl
        have hu := h2u_condLev_upper hpos hβ (fun K => ind s β - t s * (1 - parInd s K))
        calc
          condLev S (blam [] H t) H (Ysh S (blam [] H t) s) β =
              condLev S (blam [] H t) H
                (fun J => ind s β - t s * (1 - parInd s (J.filter fun γ => γ.length < H))) β := by
                  apply condLev_congr_fiber
                  intro I hI
                  rw [Ysh, hocc, ind_lev hsl, hI]
                  congr 2
                  unfold parInd
                  have hpl : s.dropLast.length < H := by
                    rw [List.length_dropLast]
                    omega
                  have hpl' : s.length - 1 < H := by
                    rwa [← List.length_dropLast]
                  simp [hsne, hpl']
          _ = _ := hu
      have hsum : ∑ s ∈ level S H, blkA H t τ s *
          condLev S (blam [] H t) H (Ysh S (blam [] H t) s) β =
          ∑ s ∈ level S H, blkA H t τ s *
            hcE T (blam [] H t) (fun K => ind s β - t s * (1 - parInd s K)) := by
        apply sum_congr rfl
        intro s hs
        rw [hsUp s hs]
      rw [hsum] at hrep
      let F : Finset (Pos n) → ℝ := fun K =>
        (ind [] K - fullV H t) - ∑ s ∈ level S H,
          blkA H t τ s * (ind s β - t s * (1 - parInd s K))
      have hsumE : ∑ s ∈ level S H, blkA H t τ s *
          hcE T (blam [] H t) (fun K => ind s β - t s * (1 - parInd s K)) =
          hcE T (blam [] H t) (fun K => ∑ s ∈ level S H,
            blkA H t τ s * (ind s β - t s * (1 - parInd s K))) := by
        symm
        calc
          hcE T (blam [] H t) (fun K => ∑ s ∈ level S H,
              blkA H t τ s * (ind s β - t s * (1 - parInd s K))) =
              ∑ s ∈ level S H, hcE T (blam [] H t) (fun K =>
                blkA H t τ s * (ind s β - t s * (1 - parInd s K))) := hcE_sum _ _
          _ = _ := by
            apply sum_congr rfl
            intro s hs
            rw [hcE_mul_left]
      have hF : hcE T (blam [] H t) F = 0 := by
        unfold F
        rw [hcE_sub, hrep, hsumE, sub_self]
      have hT : T = blkFree H τ := by
        simpa [T, S, β] using truncPin_block H τ
      rw [hT] at hF
      have hlam : ∀ w ∈ blkFree H τ, blam [] H t w = lamc (n + 1) := by
        intro w hw
        unfold blam
        rw [if_neg]
        have hw' := (mem_nodes_full H w).1 (mem_filter.1 hw).1
        simp
        omega
      rw [hcE_congr_lam _ hlam] at hF
      have hZ : 0 < hcZ (blkFree H τ) (fun _ => lamc (n + 1)) :=
        h2u_hcZ_pos (fun _ _ => lamc_pos hd)
      have hnum : ∑ I : Cfg (blkFree H τ),
          wt (blkFree H τ) (fun _ => lamc (n + 1)) I * F I.1 = 0 := by
        unfold hcE at hF
        rcases div_eq_zero_iff.1 hF with hn | hz
        · exact hn
        · exact (hZ.ne' hz).elim
      calc
        ∑ I : hcΩ (tG n) (blkFree H τ),
            hcWt (tG n) (blkFree H τ) (fun _ => lamc (n + 1)) I * blkW (𝕜 := ℝ) H t τ I.1 =
            -(∑ I : Cfg (blkFree H τ),
              wt (blkFree H τ) (fun _ => lamc (n + 1)) I * F I.1) := by
                rw [← sum_neg_distrib]
                apply sum_congr rfl
                intro I hI
                have hrootSpin : ind ([] : Pos n) I.1 = bK (blkSpin H τ I.1 []) := by
                  have hnl : ([] : Pos n) ∉ leaves (full H : PTree n) := by
                    rw [mem_leaves_full]
                    simp
                  simp [ind, blkSpin, bK, hnl]
                have hspins : ∀ s ∈ level S H, ind s β = bK (τ s) := by
                  intro s hs
                  have hsL : s ∈ leaves (full H : PTree n) := by
                    rwa [← level_blockPos H, ← show level S H = level (blockPos n H) H from rfl]
                  simp [ind, β, bK, hsL]
                have hpars : ∀ s ∈ level S H,
                    parInd s I.1 = bK (parS false (blkSpin H τ I.1) s) := by
                  intro s hs
                  have hsL : s ∈ leaves (full H : PTree n) := by
                    rwa [← level_blockPos H, ← show level S H = level (blockPos n H) H from rfl]
                  have hsl := (mem_leaves_full H s).1 hsL
                  have hsne : s ≠ [] := by
                    intro he
                    subst s
                    simp at hsl
                  have hpn : s.dropLast ∉ leaves (full H : PTree n) := by
                    rw [mem_leaves_full, List.length_dropLast]
                    omega
                  by_cases hp : s.dropLast ∈ I.1 <;>
                    simp [parInd, parS, blkSpin, bK, hsne, hp, hpn]
                have hsumPoint : ∑ s ∈ level S H,
                    blkA H t τ s * (ind s β - t s * (1 - parInd s I.1)) =
                    -∑ s ∈ leaves (full H : PTree n), blkA H t τ s *
                      (t s * (1 - bK (parS false (blkSpin H τ I.1) s)) - bK (τ s)) := by
                  rw [← level_blockPos H, ← show level S H = level (blockPos n H) H from rfl]
                  rw [← sum_neg_distrib]
                  apply sum_congr rfl
                  intro s hs
                  rw [hspins s hs, hpars s hs]
                  ring
                unfold F blkW
                rw [hrootSpin, hsumPoint]
                unfold wt
                ring
        _ = 0 := by rw [hnum, neg_zero]

end CritFPTAS.SC.Proj.N
