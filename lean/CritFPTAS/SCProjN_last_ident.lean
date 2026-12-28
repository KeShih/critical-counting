import CritFPTAS.SCProjDefs
import CritFPTAS.SCHeatFinal

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj CritFPTAS.SCHeat

variable {n : ℕ}

private def lastOcc (s : PTree n) (σ : Pos n → Bool) : Finset (Pos n) :=
  (nodes s).filter fun γ => σ γ = true

private lemma mem_nodes_cons {c : Fin (n + 1) → PTree n} (i : Fin (n + 1)) (γ : Pos n) :
    i :: γ ∈ nodes (node c) ↔ γ ∈ nodes (c i) := by
  simp only [nodes, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
  constructor
  · rintro ⟨j, δ, hδ, rfl, rfl⟩
    exact hδ
  · intro h
    exact ⟨i, γ, h, rfl, rfl⟩

private lemma mem_leaves_cons {c : Fin (n + 1) → PTree n} (i : Fin (n + 1)) (γ : Pos n) :
    i :: γ ∈ leaves (node c) ↔ γ ∈ leaves (c i) := by
  simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    List.cons.injEq]
  constructor
  · rintro ⟨j, δ, hδ, rfl, rfl⟩
    exact hδ
  · intro h
    exact ⟨i, γ, h, rfl, rfl⟩

private lemma root_mem_nodes {s : PTree n} : ([] : Pos n) ∈ nodes s ↔ ∃ c, s = node c := by
  cases s <;> simp [nodes]

private lemma parent_mem_nodes {s : PTree n} {z : Pos n} (hz : z ∈ nodes s) (hz0 : z ≠ []) :
    z.dropLast ∈ nodes s := by
  induction s generalizing z with
  | leaf => simp [nodes] at hz
  | node c ih =>
      cases z with
      | nil => exact absurd rfl hz0
      | cons i γ =>
          rw [mem_nodes_cons] at hz
          cases γ with
          | nil => simpa using root_mem_nodes.2 ⟨c, rfl⟩
          | cons j δ =>
              rw [List.dropLast_cons_cons]
              exact (mem_nodes_cons i _).2 (ih i hz (by simp))

private lemma child_mem_positions {s : PTree n} {z : Pos n} (hz : z ∈ nodes s)
    (i : Fin (n + 1)) : z ++ [i] ∈ nodes s ∪ leaves s := by
  induction s generalizing z with
  | leaf => simp [nodes] at hz
  | node c ih =>
      cases z with
      | nil =>
          cases hci : c i with
          | leaf => simp [nodes, leaves, hci]
          | node d =>
              apply Finset.mem_union_left
              simp only [List.nil_append, mem_nodes_cons]
              rw [hci]
              exact root_mem_nodes.2 ⟨d, rfl⟩
      | cons j γ =>
          rw [mem_nodes_cons] at hz
          have h := ih j hz
          simp only [List.cons_append] at h ⊢
          rcases Finset.mem_union.1 h with h | h
          · exact Finset.mem_union_left _ ((mem_nodes_cons j _).2 h)
          · exact Finset.mem_union_right _ ((mem_leaves_cons j _).2 h)

private lemma lastOcc_cfg (s : PTree n) (σ : Pos n → Bool) (hσ : TFeas s false σ) :
    lastOcc s σ ∈ CritFPTAS.indepSets (tG n) (lastFree s σ) := by
  rw [mem_indepSets_iff]
  constructor
  · intro γ hγ
    simp only [lastOcc, Finset.mem_filter] at hγ
    simp only [lastFree, Finset.mem_filter]
    refine ⟨hγ.1, fun i ⟨_, hi⟩ => ?_⟩
    have := hσ.2 γ hγ.1 i hγ.2
    rw [this] at hi
    exact Bool.false_ne_true hi
  · intro x hx y hy hxy
    simp only [lastOcc, Finset.mem_filter] at hx hy
    rcases hxy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := hσ.2 x hx.1 i hx.2
      rw [this] at hy
      exact Bool.false_ne_true hy.2
    · have := hσ.2 y hy.1 i hy.2
      rw [this] at hx
      exact Bool.false_ne_true hx.2

private lemma lastW_occ (s : PTree n) (σ : Pos n → Bool) :
    lastW s σ (lastOcc s σ) = Bridge.val s (sp σ) - sp σ [] := by
  unfold lastW
  congr 1
  cases s with
  | leaf => simp [lastSpin, leaves, sp, bv]
  | node c =>
      have hn : ([] : Pos n) ∉ leaves (node c) := by simp [leaves]
      have hr : ([] : Pos n) ∈ nodes (node c) := root_mem_nodes.2 ⟨c, rfl⟩
      simp [lastSpin, lastOcc, hn, hr, sp, bv]

private lemma last_trD_bridge (s : PTree n) (σ : Pos n → Bool) (hσ : TFeas s false σ)
    (c : Pos n → ℝ) :
    ∑ z ∈ lastFree s σ, hcD (tG n) (fun _ => lamc (n + 1)) z (lastOcc s σ) * c z =
      ∑ z ∈ nodes s, trD false σ z * c z := by
  have hsub : lastFree s σ ⊆ nodes s := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun z hz => ?_
    congr 1
    have hzn : z ∈ nodes s := hsub hz
    simp only [lastFree, Finset.mem_filter] at hz
    unfold hcD trD sp bv betaC parS
    have hocc : ∀ w : Pos n, w ∈ lastOcc s σ ↔ (w ∈ nodes s ∧ σ w = true) := by
      intro w
      simp only [lastOcc, Finset.mem_filter]
    have hzI : (z ∈ lastOcc s σ) ↔ σ z = true := by
      rw [hocc]
      exact ⟨fun h => h.2, fun h => ⟨hzn, h⟩⟩
    have hA : (∀ w ∈ lastOcc s σ, ¬ (tG n).Adj z w) ↔
        ((z ≠ [] → σ z.dropLast = false) ∧ ∀ i : Fin (n + 1), σ (z ++ [i]) = false) := by
      constructor
      · intro hno
        refine ⟨fun hz0 => ?_, fun i => ?_⟩
        · cases hw : σ z.dropLast
          · rfl
          · exfalso
            apply hno z.dropLast ((hocc _).2 ⟨parent_mem_nodes hzn hz0, hw⟩)
            right
            exact ⟨z.getLast hz0, (List.dropLast_append_getLast hz0).symm⟩
        · cases hw : σ (z ++ [i])
          · rfl
          · exfalso
            by_cases hn : z ++ [i] ∈ nodes s
            · exact hno (z ++ [i]) ((hocc _).2 ⟨hn, hw⟩) (Or.inl ⟨i, rfl⟩)
            · have hp := child_mem_positions hzn i
              have hleaf : z ++ [i] ∈ leaves s := (Finset.mem_union.1 hp).resolve_left hn
              exact hz.2 i ⟨hleaf, hw⟩
      · rintro ⟨hp, hc⟩ w hw hadj
        rw [hocc] at hw
        rcases hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [hc i] at hw
          exact Bool.false_ne_true hw.2
        · have := hp (by simp)
          rw [List.dropLast_concat] at this
          rw [this] at hw
          exact Bool.false_ne_true hw.2
    have hprod : ∏ i : Fin (n + 1), (1 - (if σ (z ++ [i]) = true then (1 : ℝ) else 0)) =
        if ∀ i : Fin (n + 1), σ (z ++ [i]) = false then 1 else 0 := by
      split_ifs with hall
      · exact Finset.prod_eq_one fun i _ => by simp [hall i]
      · push_neg at hall
        obtain ⟨i, hi⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp at hi; simp [hi])
    rw [hprod]
    have hpar' : (1 - (if (if z = [] then false else σ z.dropLast) = true then (1 : ℝ) else 0)) =
        if (z ≠ [] → σ z.dropLast = false) then 1 else 0 := by
      by_cases hz0 : z = []
      · simp [hz0]
      · cases hd : σ z.dropLast <;> simp [hz0, hd]
    rw [hpar']
    have hdec : (if ∀ w ∈ lastOcc s σ, ¬ (tG n).Adj z w then (1 : ℝ) else 0) =
        if ((z ≠ [] → σ z.dropLast = false) ∧ ∀ i : Fin (n + 1), σ (z ++ [i]) = false) then 1 else 0 :=
      if_congr hA rfl rfl
    rw [hdec]
    have hzI' : (if z ∈ lastOcc s σ then (1 : ℝ) else 0) = if σ z = true then 1 else 0 :=
      if_congr hzI rfl rfl
    rw [hzI']
    split_ifs <;> simp_all
  · intro z hzn hzf
    have hz' : ¬ ∀ i : Fin (n + 1), ¬ (z ++ [i] ∈ leaves s ∧ σ (z ++ [i]) = true) := by
      intro hh
      exact hzf (Finset.mem_filter.2 ⟨hzn, hh⟩)
    push_neg at hz'
    obtain ⟨i, _, hi⟩ := hz'
    have hσz : σ z = false := by
      cases hc : σ z
      · rfl
      · have := hσ.2 z hzn i hc
        rw [this] at hi
        exact absurd hi (by simp)
    have hprod : ∏ j : Fin (n + 1), (1 - sp σ (z ++ [j])) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sp, bv, hi])
    unfold trD
    rw [hprod]
    simp [sp, bv, hσz]

private lemma shiftS_lastFree_node (c : Fin (n + 1) → PTree n) (pin : Pos n → Bool)
    (i : Fin (n + 1)) :
    shiftS (lastFree (node c) pin) [i] = lastFree (c i) (fun δ => pin (i :: δ)) := by
  ext γ
  rw [N.reroot_mem_shiftS]
  simp only [lastFree, Finset.mem_filter, List.singleton_append, mem_nodes_cons]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro j
  rw [show (i :: γ) ++ [j] = i :: (γ ++ [j]) by simp, mem_leaves_cons]

private lemma occMsg_lastFree (hd : 2 ≤ n + 1) :
    ∀ (s : PTree n) (pin : Pos n → Bool), (∃ c, s = node c) →
      occMsg (lastFree s pin) (fun _ => lamc (n + 1)) [] = Bridge.val s (sp pin) := by
  intro s
  induction s with
  | leaf =>
      intro pin h
      rcases h with ⟨c, h⟩
      contradiction
  | node c ih =>
      intro pin _
      have hnon : ∀ v ∈ lastFree (node c) pin, 0 ≤ (fun _ : Pos n => lamc (n + 1)) v :=
        fun _ _ => (lamc_pos hd).le
      rw [SCHeat.tree_rec _ _ hnon]
      split_ifs with hr
      · have hr' := hr
        simp only [lastFree, Finset.mem_filter] at hr'
        have hchild : ∀ i : Fin (n + 1),
            occMsg (lastFree (node c) pin) (fun _ => lamc (n + 1)) [i] =
              Bridge.val (c i) (fun δ => sp pin (i :: δ)) := by
          intro i
          rw [show ([i] : Pos n) = [i] ++ [] by simp,
            (SCHeat.reroot (lastFree (node c) pin) (fun _ => lamc (n + 1)) [i]).2.2.1 [],
            shiftS_lastFree_node]
          cases hci : c i with
          | leaf =>
              have hp : pin [i] = false := by
                cases hp : pin [i]
                · rfl
                · exfalso
                  apply hr'.2 i
                  exact ⟨by simp [leaves, hci], hp⟩
              have he : lastFree (leaf : PTree n) (fun δ => pin (i :: δ)) = ∅ := by
                simp [lastFree, nodes]
              rw [he]
              have hzero := SCHeat.tree_rec (∅ : Finset (Pos n)) (fun _ => lamc (n + 1))
                (fun _ h => by simp at h) []
              simp only [Finset.notMem_empty, if_false] at hzero
              change occMsg ∅ (fun _ : Pos n => lamc (n + 1)) [] = _
              rw [hzero]
              simp [Bridge.val, hci, sp, bv, hp]
          | node d =>
              have h := ih i (fun δ => pin (i :: δ)) ⟨d, hci⟩
              change occMsg (lastFree (node d) (fun δ => pin (i :: δ)))
                (fun _ : Pos n => lamc (n + 1)) [] = _
              have hsp : sp (fun δ => pin (i :: δ)) = (fun δ => sp pin (i :: δ)) := by
                funext δ
                rfl
              rw [← hsp]
              rw [hci] at h
              exact h
        simp only [Bridge.val]
        unfold SCAng.fwdV SCRP.parOcc
        have hp : ∏ i : Fin (n + 1),
            (1 - occMsg (lastFree (node c) pin) (fun _ => lamc (n + 1)) ([] ++ [i])) =
            ∏ i : Fin (n + 1), (1 - Bridge.val (c i) (fun δ => sp pin (i :: δ))) := by
          apply Finset.prod_congr rfl
          intro i _
          simp only [List.nil_append]
          rw [hchild i]
        rw [hp]
      · simp only [Bridge.val]
        have hex : ∃ i : Fin (n + 1), [i] ∈ leaves (node c) ∧ pin [i] = true := by
          by_contra hn
          push_neg at hn
          apply hr
          simp only [lastFree, Finset.mem_filter]
          exact ⟨root_mem_nodes.2 ⟨c, rfl⟩, fun i hi => hn i hi.1 hi.2⟩
        obtain ⟨i, hleaf, hpi⟩ := hex
        have hprod : ∏ j : Fin (n + 1), (1 - Bridge.val (c j) (fun δ => sp pin (j :: δ))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          have hcleaf : c i = leaf := by
            cases hci : c i with
            | leaf => rfl
            | node d =>
                exfalso
                have hh := (mem_leaves_cons i ([] : Pos n)).1 hleaf
                rw [hci] at hh
                simp [leaves] at hh
          rw [hcleaf]
          simp [Bridge.val, sp, bv, hpi]
        unfold SCAng.fwdV
        rw [hprod]
        simp

private lemma last_mean_zero (hd : 2 ≤ n + 1) (s : PTree n) (pin : Pos n → Bool) :
    ∑ I : hcΩ (tG n) (lastFree s pin),
      hcWt (tG n) (lastFree s pin) (fun _ => lamc (n + 1)) I * lastW s pin I.1 = 0 := by
  cases s with
  | leaf =>
      apply Finset.sum_eq_zero
      intro I _
      simp [lastW, lastSpin, leaves, Bridge.val, sp, bv]
  | node c =>
      have hrec := occMsg_lastFree hd (node c) pin ⟨c, rfl⟩
      rw [occMsg_nil] at hrec
      unfold marg hcE at hrec
      have hpos : ∀ v ∈ lastFree (node c) pin, 0 < (fun _ : Pos n => lamc (n + 1)) v :=
        fun _ _ => lamc_pos hd
      have hZ := SCHeat.H6R.hcZ_pos (X := lastFree (node c) pin)
        (lam := fun _ : Pos n => lamc (n + 1)) hpos
      have hsum : ∑ I : Cfg (lastFree (node c) pin),
          wt (lastFree (node c) pin) (fun _ => lamc (n + 1)) I * ind [] I.1 =
            Bridge.val (node c) (sp pin) * hcZ (lastFree (node c) pin) (fun _ => lamc (n + 1)) :=
        (div_eq_iff hZ.ne').1 hrec
      have hspin : ∀ I : hcΩ (tG n) (lastFree (node c) pin),
          bv (lastSpin (node c) pin I.1 []) = ind [] I.1 := by
        intro I
        have hn : ([] : Pos n) ∉ leaves (node c) := by simp [leaves]
        simp [lastSpin, hn, ind, bv]
      change ∑ I : Cfg (lastFree (node c) pin),
        wt (lastFree (node c) pin) (fun _ => lamc (n + 1)) I * lastW (node c) pin I.1 = 0
      calc
        ∑ I : Cfg (lastFree (node c) pin),
            wt (lastFree (node c) pin) (fun _ => lamc (n + 1)) I * lastW (node c) pin I.1 =
            (∑ I : Cfg (lastFree (node c) pin),
              wt (lastFree (node c) pin) (fun _ => lamc (n + 1)) I * Bridge.val (node c) (sp pin)) -
            ∑ I : Cfg (lastFree (node c) pin),
              wt (lastFree (node c) pin) (fun _ => lamc (n + 1)) I * ind [] I.1 := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro I _
                rw [← hspin I]
                unfold lastW
                ring
        _ = Bridge.val (node c) (sp pin) * hcZ (lastFree (node c) pin) (fun _ => lamc (n + 1)) -
            ∑ I : Cfg (lastFree (node c) pin),
              wt (lastFree (node c) pin) (fun _ => lamc (n + 1)) I * ind [] I.1 := by
                rw [hcZ, Finset.mul_sum]
                congr 1
                apply Finset.sum_congr rfl
                intro I _
                ring
        _ = 0 := by rw [← hsum, sub_self]

/-- Frozen LAST statement (`projection.md:46`). -/
theorem last_ident_proof (hd : 2 ≤ n + 1) (s : PTree n) (σ : Pos n → Bool) (hσ : TFeas s false σ) :
    Bridge.val s (sp σ) - sp σ [] = ∑ z ∈ nodes s, lastC s σ z * trD false σ z := by
  have hlam : ∀ v ∈ lastFree s σ, 0 < (fun _ : Pos n => lamc (n + 1)) v :=
    fun _ _ => lamc_pos hd
  have hW := last_mean_zero hd s σ
  have hexp := hc_poisson_expansion (𝕜 := ℝ) (tG n) hlam (fun I => lastW s σ I.1)
    (by simpa using hW) ⟨lastOcc s σ, lastOcc_cfg s σ hσ⟩
  have h1 : lastW s σ (lastOcc s σ) =
      ∑ z ∈ lastFree s σ, hcD (tG n) (fun _ => lamc (n + 1)) z (lastOcc s σ) * lastC s σ z := by
    simpa [lastC, lastOcc, poisC] using hexp
  rw [last_trD_bridge s σ hσ, lastW_occ] at h1
  have h2 : ∑ z ∈ nodes s, lastC s σ z * trD false σ z =
      ∑ z ∈ nodes s, trD false σ z * lastC s σ z :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2]
  exact h1

end CritFPTAS.SC.Proj.N
