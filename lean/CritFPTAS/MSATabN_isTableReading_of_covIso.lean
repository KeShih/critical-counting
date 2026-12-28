import CritFPTAS.MSATabDefs

/-! Node TC-4a `isTableReading_of_covIso` (`MSATabNodes.lean`), proof.

Runs visit only covered darts (`msatab_covCtx_of_run`). At a covered context the matrices of the
new reading are those of the old one composed with the report relabelling `ρ` built from the trial
bijection `σ` and the per-trial reorderings `F i` of `CovIso` (`msatab_rho_report`); the draw sums
agree by the bijection `Φ` of joint tuples (`Finset.sum_bij`). -/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset
open scoped RealInnerProductSpace

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **Every dart of a run is covered.** -/
theorem msatab_covCtx_of_run (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (st : WalkState V), P.run w = some st → CovCtx P st.pred st.cur
  | 0, w, st, h => by
    simp only [DirectedProblem.run, Option.some.injEq] at h
    subst h
    exact ⟨P.root_mem, fun _ => rfl, fun y hy => by cases hy⟩
  | t + 1, w, st, h => by
    have I := P.run_inv w st h
    refine ⟨I.sub I.cur_mem, I.root, fun y hy => ⟨?_, I.adj y hy⟩⟩
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    rw [hw, DirectedProblem.run_ext] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
    simp only [Option.some.injEq] at hy
    subst hy
    have I0 := P.run_inv (Fin.tail w) st0 h0
    exact I0.sub I0.cur_mem

/-- Relabelling one trial report by a tuple map `f`: the reordered addresses with their recorded
past types. -/
def msatabRelabel (f : List V → List V) (o : TrialReport V d) : TrialReport V d :=
  (f (o.map Prod.fst)).map fun a => (a, (o.lookup a).getD none)

theorem msatab_lookup_map (g : V → Option (MoveType V d)) :
    ∀ (T : List V) (a : V), a ∈ T → (T.map fun b => (b, g b)).lookup a = some (g a)
  | [], a, h => by simp at h
  | b :: T, a, h => by
    by_cases hab : a = b
    · subst hab
      simp [List.lookup]
    · have ha : a ∈ T := by simpa [hab] using h
      have hba : (a == b) = false := by simpa using hab
      simp only [List.map_cons, List.lookup, hba]
      exact msatab_lookup_map g T a ha

theorem msatab_relabel_report (g : V → Option (MoveType V d)) (f : List V → List V) (T : List V)
    (hf : (f T).Perm T) :
    msatabRelabel f (T.map fun b => (b, g b)) = (f T).map fun b => (b, g b) := by
  unfold msatabRelabel
  have h1 : (T.map fun b => (b, g b)).map Prod.fst = T := by
    rw [List.map_map]; exact List.map_id' _ |>.trans rfl
  rw [h1]
  refine List.map_congr_left fun a ha => ?_
  rw [msatab_lookup_map g T a (hf.subset ha)]
  rfl

theorem isTableReading_of_covIso_proof (P : DirectedProblem V d) {𝔗 𝔗' : PublicTable V d}
    (h : CovIso P 𝔗 𝔗') {g : Fn d} (hg : IsTableReading P 𝔗 g) : IsTableReading P 𝔗' g := by
  classical
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hgv⟩ := hg
  -- the per-trial maps, at covered contexts
  let F : ∀ (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d), CovCtx P p c → Fin 𝔗'.k →
      List V → List V := fun t p c ℓ hc i => Classical.choose (hσ t p c ℓ hc i)
  have hF : ∀ t p c ℓ (hc : CovCtx P p c) i,
      Set.BijOn (F t p c ℓ hc i) (𝔗'.supp i t p c ℓ : Set (List V))
        (𝔗.supp (σ i) t p c ℓ : Set (List V)) ∧
      ∀ T ∈ 𝔗'.supp i t p c ℓ, 𝔗'.law i t p c ℓ T = 𝔗.law (σ i) t p c ℓ (F t p c ℓ hc i T) ∧
        (F t p c ℓ hc i T).Perm T :=
    fun t p c ℓ hc i => Classical.choose_spec (hσ t p c ℓ hc i)
  -- the report relabelling and the new matrices
  let ρ : ∀ (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d), CovCtx P p c →
      (Fin 𝔗'.k → TrialReport V d) → Fin 𝔗.k → TrialReport V d :=
    fun t p c ℓ hc o j => msatabRelabel (F t p c ℓ hc (σ.symm j)) (o (σ.symm j))
  let M' : TableMats V d 𝔗'.k E := fun t p c ℓ o =>
    if hc : CovCtx P p c then M t p c ℓ (ρ t p c ℓ hc o) else 0
  have hM' : ∀ t p c ℓ o, ‖M' t p c ℓ o‖ ≤ 1 := by
    intro t p c ℓ o
    simp only [M']
    split_ifs
    · exact hM _ _ _ _ _
    · simp
  -- one step agrees
  have hstep : ∀ {t : ℕ} (w : Word d t) (ℓ : Letter d),
      tableStep P 𝔗' M' w ℓ = tableStep P 𝔗 M w ℓ := by
    intro t w ℓ
    unfold tableStep
    rcases hst : P.run w with _ | st
    · rfl
    · simp only
      have hc := msatab_covCtx_of_run P w st hst
      set p := st.pred
      set c := st.cur
      let Φ : (Fin 𝔗'.k → List V) → Fin 𝔗.k → List V :=
        fun T j => F t p c ℓ hc (σ.symm j) (T (σ.symm j))
      have hmaps : ∀ T ∈ Fintype.piFinset (fun i => 𝔗'.supp i t p c ℓ),
          ∀ i, F t p c ℓ hc i (T i) ∈ 𝔗.supp (σ i) t p c ℓ := by
        intro T hT i
        exact (hF t p c ℓ hc i).1.mapsTo (Fintype.mem_piFinset.1 hT i)
      refine Finset.sum_bij (fun T _ => Φ T) ?_ ?_ ?_ ?_
      · intro T hT
        refine Fintype.mem_piFinset.2 fun j => ?_
        have := hmaps T hT (σ.symm j)
        rwa [σ.apply_symm_apply] at this
      · intro T₁ h₁ T₂ h₂ he
        funext i
        have hj := congrFun he (σ i)
        simp only [Φ, σ.symm_apply_apply] at hj
        exact (hF t p c ℓ hc i).1.injOn (Fintype.mem_piFinset.1 h₁ i)
          (Fintype.mem_piFinset.1 h₂ i) hj
      · intro T hT
        have hs : ∀ i, ∃ T' ∈ 𝔗'.supp i t p c ℓ, F t p c ℓ hc i T' = T (σ i) := by
          intro i
          obtain ⟨T', h1, h2⟩ := (hF t p c ℓ hc i).1.surjOn (Fintype.mem_piFinset.1 hT (σ i))
          exact ⟨T', h1, h2⟩
        choose T' hT'1 hT'2 using hs
        refine ⟨T', Fintype.mem_piFinset.2 hT'1, ?_⟩
        funext j
        simp only [Φ]
        rw [hT'2, σ.apply_symm_apply]
      · intro T hT
        have hprod : (∏ i, (𝔗'.law i t p c ℓ (T i) : ℝ)) =
            ∏ j, (𝔗.law j t p c ℓ (Φ T j) : ℝ) := by
          rw [← σ.prod_comp (fun j => (𝔗.law j t p c ℓ (Φ T j) : ℝ))]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [Φ, σ.symm_apply_apply]
          rw [((hF t p c ℓ hc i).2 (T i) (Fintype.mem_piFinset.1 hT i)).1]
        have hrep : ρ t p c ℓ hc (P.report w T) = P.report w (Φ T) := by
          funext j
          simp only [ρ, DirectedProblem.report, Φ]
          exact msatab_relabel_report (P.pastType w) _ _
            ((hF t p c ℓ hc (σ.symm j)).2 _ (Fintype.mem_piFinset.1 hT _)).2
        simp only [M', dif_pos hc, hprod, hrep]
  have hagg : ∀ t (w : Word d t), tableAgg P 𝔗' u M' t w = tableAgg P 𝔗 u M t w := by
    intro t
    induction t with
    | zero => intro w; rfl
    | succ t ih => intro w; rw [tableAgg, tableAgg, ih, hstep]
  exact ⟨E, i1, i2, u, v, M', hu, hv, hM', fun t w => by rw [hgv t w, hagg]⟩

end CritFPTAS.MSATab
