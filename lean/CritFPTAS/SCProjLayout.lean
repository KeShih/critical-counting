import CritFPTAS.SCProjBridge

-- PROMOTED (SC-PROJECTION, obligation scproj, 2026-12-23): the LAYOUT adjudicator's controls and
-- post-shortening side lemma, copied verbatim from the scratch file
-- `scratch/probe2/LAYOUT-adj/AdjLayout.lean`
-- (sha256 e93d8a1c1ed6a4785912e486c7e0d598d65d8bb8dd5b2cb236b996031cbfdbe7; LAYOUT-VERDICT §4 "My additions",
-- §6.1 "Controls: `unbalanced_last_unbounded`, `optional_last_unbounded`, `prom_flips_test`";
-- LAYOUT-K5 "Base it on `post_short_side`"), namespace changed to `CritFPTAS.SC.Proj.Layout`.
-- Proof bodies unchanged; the import `Probe2LAYOUTOrder` (unused here) is dropped.

/-! # SC-PROJECTION.LAYOUT: controls and the post-shortening side lemma (sorry-free, PROVED) -/

namespace CritFPTAS.SC.Proj.Layout
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS CritFPTAS.SCAng CritFPTAS.SC.Proj.Bridge

/-- Control for LA-1/LA-5: without the balance hypothesis a last piece (`¬ IsRegular`) can have
arbitrary depth (here `d ≥ 2`). -/
theorem unbalanced_last_unbounded {n : ℕ} (L b H : ℕ) :
    ∃ t : PTree (n + 1), ¬ PTree.IsRegular L b t ∧ H + 1 ≤ mx t := by
  let c : Fin (n + 2) → PTree (n + 1) := fun i => if i = 0 then leaf else full H
  refine ⟨node c, ?_, ?_⟩
  · unfold PTree.IsRegular
    have h1 := mn_node_le c 0
    have h2 : c 0 = leaf := by simp [c]
    rw [h2, mn_leaf] at h1
    omega
  · have h10 : (1 : Fin (n + 2)) ≠ 0 := by rw [Ne, Fin.one_eq_zero_iff]; omega
    have h2 : c 1 = full H := by simp only [c, if_neg h10]
    have h1 := mx_node_ge c 1
    have h3 := mn_le_mx (full H : PTree (n + 1))
    rw [mn_full] at h3
    rw [h2] at h1
    omega

/-- Control for LR4 (deterministic rule): a `4`-balanced tree that passes the regular test, if it
were optionally declared a last piece, has depth `H`, unbounded in `L+b`. -/
theorem optional_last_unbounded {n : ℕ} (L b H : ℕ) (hH : L + b + 2 ≤ H) :
    Balanced 4 (balance (full H : PTree n)) ∧ PTree.IsRegular L b (balance (full H : PTree n)) ∧
      H ≤ mx (balance (full H : PTree n)) := by
  refine ⟨balance_balanced _, ?_, ?_⟩
  · unfold PTree.IsRegular; rw [mn_balance, mn_full]; exact hH
  · have := mn_le_mx (balance (full H : PTree n))
    rw [mn_balance, mn_full] at this; exact this

/-- Control for LR2/LA-2 (measurability): if promoted cuts were inputs of the regular-block test,
one status draw would flip a regular root to a last piece. -/
theorem prom_flips_test {n : ℕ} (L b : ℕ) :
    ∃ t t' : PTree n, PTree.IsRegular L b t ∧ Prom t t' ∧ ¬ PTree.IsRegular L b t' := by
  set H := L + b + 2
  have e := spine_full (n := n) (L + b + 1) H (by omega)
  rw [show H - (L + b + 1) = 1 by omega] at e
  have hp : Prom (full 1 : PTree n) leaf := Prom.cut (fun _ => leaf) 0 rfl
  refine ⟨full H, spine (L + b + 1) H leaf, ?_, ?_, ?_⟩
  · unfold PTree.IsRegular; rw [mn_full]
  · rw [← e]; exact prom_spine hp (L + b + 1) H
  · unfold PTree.IsRegular
    have hs := sub_spine (n := n) leaf (L + b + 1) H
    have := mn_sub_le _ hs
    simp only [List.length_replicate, mn_leaf] at this
    omega

/-- Post-shortening side hypothesis of K5 (LA-3/LR3 consumer): below a regular root of `T⁰`,
after shortening at relative depth `≥ L` and promotions, every vertex at relative depth `≤ L`
(route-block sides and shell sites, including stopped ones) has `b` complete levels, hence its
forward values form an `IsCritOccTree d b`. -/
theorem post_short_side {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} {t t₁ t₂ : PTree n}
    (h : PTree.IsRegular L b t) (hs : Short b L t t₁) (hp : Prom t₁ t₂)
    (p : List (Fin (n + 1))) (hpL : p.length ≤ L) {s : PTree n} (hsub : sub t₂ p = some s)
    {σ : List (Fin (n + 1)) → ℝ} (hσ : ∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) :
    NoPinBelow b s ∧ IsCritOccTree (n + 1) b (occ s σ) := by
  have h1 := regular_after_short_prom h hs hp
  have h2 := mn_sub_le p hsub
  have hnb : NoPinBelow b s := (noPinBelow_iff _ _).2 (by omega)
  exact ⟨hnb, isCritOccTree_of_noPinBelow hd hnb hσ⟩

/-- The sharp form: `b` cannot be raised to `b+1` at a stopped shell site (from `off_by_one`). -/
theorem post_short_sharp {n : ℕ} (L b : ℕ) :
    ∃ t t₁ t₂ : PTree n, PTree.IsRegular L b t ∧ Short b L t t₁ ∧ Prom t₁ t₂ ∧
      ¬ NoPinBelow (L + b + 1) t₂ := by
  obtain ⟨t, t₁, t₂, h1, h2, h3, _, h5⟩ := off_by_one (n := n) L b
  exact ⟨t, t₁, t₂, h1, h2, h3, h5⟩

end CritFPTAS.SC.Proj.Layout
