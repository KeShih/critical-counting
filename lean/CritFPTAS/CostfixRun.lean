import CritFPTAS.MSARunN_algParM_val

namespace CritFPTAS.MSARun
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CritFPTAS.MSA (MSAConsts)

variable {d : ℕ}

/-- Expose the paid run with the same proof-side enumeration as the step and iteration nodes.
Keep the symbolic parameters abstract during the stored-row rewrites. -/
theorem costfix_run (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (vs : List V) (cover : ∀ v, v ∈ vs) (n sc : ℕ) (s R γ ηL ηC : ℚ) (steps : ℕ) :
    let st := matTabsM K.tp P vs n s (K.r + 2)
    let price := ceKM d n st.val.1.1 st.val.1.2
    let it := repIterM K.p n price.val (locC K.tab) K.hd sc P
      (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) n s t).tab)
      (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) n s t).enum)
      (MSATab.tabLawM K.tp P n s) n R γ ηL ηC steps
    let rv := rootValLM it.val.2
    let run := runCoreM K V P vs cover n sc s R γ ηL ηC steps
    run.time = st.time + (price.time + (it.time + (rv.time + (mulQ R rv.val).time))) ∧
      run.val = (mulQ R rv.val).val := by
  simp only [runCoreM, time_bind, val_bind, time_certify, val_certify, prepare, storedEnum_eq, storedBalls_eq]
  exact ⟨rfl, rfl⟩

theorem costfix_zhat (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (vs : List V) (cover : ∀ v, v ∈ vs) (n sc : ℕ) (ε : ℚ) :
    let b := runCoreM K V P vs cover n sc (K.c.s d n ε) (K.c.R d n ε) (K.c.gamma d n ε)
      (K.c.etaLT d n ε) (K.c.etaCT d n ε) (K.c.steps d n ε)
    let a := zhatRunM K V P vs cover n sc ε
    a.time = (algParM K.c d n ε).time + b.time ∧ a.val = b.val := by
  simp only [zhatRunM, time_bind, val_bind]
  rw [algParM_val_proof]
  exact ⟨rfl, rfl⟩

end CritFPTAS.MSARun
