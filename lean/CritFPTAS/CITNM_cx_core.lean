import CritFPTAS.CITNM_cx_tables
import CritFPTAS.CITNM_cx_gamma
import CritFPTAS.CITNM_cx_costs

/-! CN-M2. Compose the two core tables with the common prefix of coreM (CITNMDefs.lean:504).
Each continuation has a bound with its exponent chosen before the graph and the tables. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem time_if {α : Type} {S a b : ℕ} {p : Prop} [Decidable p] {m n : TimeM α}
    (hm : Bd S m.time a) (hn : Bd S n.time b) : Bd S (if p then m else n).time (a + b) := by
  split
  · exact hm.up (Nat.le_add_right _ _)
  · exact hn.up (Nat.le_add_left _ _)

theorem core_tail (d kθ a b c rE w : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (kp kc h : ℕ) (η : ℚ) {S r t nK : ℕ} (last : Bool) (κ : TKey V d)
    {ca cb : CutDM V d} {wa : ℚ},
    let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
    Bd S (Fintype.card V) 1 → ParBd S q a → Bd S (Xb (Fintype.card V) h η) 10 →
    Bd S h 1 → Bd S t 1 → Bd S nK c → Bd S r rE → KeyBd S 𝔗 lawM κ →
    CutBd S ca b → CutBd S cb b → NormBd S wa w →
    Bd S (wNormM cb).time w → NormBd S (wNormM cb).val w →
    Bd S ((do
      let wb ← wNormM cb
      let MA3 ← MA3M q (nK : ℚ) wa wb
      let N ← NrM q (nK : ℚ) r
      if last then do
        let g ← tabF (s := cb.cs.length) fun i' => do
          let c' ← readF cb.cs.get i'
          gamTM P lawM q.θ q.B q.J MA3 t true κ ⟨.dart none P.root, [], [], 1⟩ c'
        tabF fun k => tabF fun i => do
          let k0 ← eqN k.val 0
          let _ ← ltN i.val cb.cs.length
          if hi : i.val < cb.cs.length then
            if k0 then do
              let sm ← sumF (s := cb.cs.length) fun i' => do
                let gi ← readF g i'
                let w ← readM cb.W ⟨i.val, hi⟩ i'
                mulQ gi w
              rndCM N sm
            else pure 0
          else pure 0
      else do
        let Ga ← tabF (s := ca.cs.length) fun a => tabF (s := cb.cs.length) fun b => do
          let x ← readF ca.cs.get a
          let y ← readF cb.cs.get b
          gamTM P lawM q.θ q.B q.J MA3 t false κ x y
        tabF fun k => tabF fun i => do
          let _ ← ltN k.val ca.cs.length
          let _ ← ltN i.val cb.cs.length
          if hk : k.val < ca.cs.length then
            if hi : i.val < cb.cs.length then do
              let sm ← sumF (s := ca.cs.length) fun k' => sumF (s := cb.cs.length) fun i' => do
                let w1 ← readM ca.W ⟨k.val, hk⟩ k'
                let g ← readM Ga k' i'
                let w2 ← readM cb.W ⟨i.val, hi⟩ i'
                let x ← mulQ w1 g
                mulQ x w2
              rndCM N sm
            else pure 0
          else pure 0) : TimeM (Fin r → Fin r → ℚ)).time e := by
  obtain ⟨u, hu⟩ := sample_bound a w c rE
  obtain ⟨g, hg⟩ := gam_bound d kθ a b u
  obtain ⟨l, hl⟩ := last_table b g u rE
  obtain ⟨m, hm⟩ := mid_table b g u rE
  refine ⟨w + (u + (u + (l + m) + 1) + 1) + 1, ?_⟩
  intro V _ _ P 𝔗 lawM kp kc h η S r t nK last κ ca cb wa q hn hq hx hh ht hk hr hκ ha hb hwa hwb hvb
  obtain ⟨htM,hM,htN,hN⟩ := hu ⟨kθ,kp,kc⟩ (Fintype.card V) h η hq hx hh hk hr hwa hvb
  let M := (MA3M q (nK : ℚ) wa (wNormM cb).val).val
  apply Bd.bind hwb
  apply Bd.bind htM
  apply Bd.bind htN
  apply time_if
  · refine hl (gamTM P lawM q.θ q.B q.J M t true κ ⟨.dart none P.root, [], [], 1⟩) hb hr hN ?_
    intro i
    exact hg P lawM kp kc (Fintype.card V) h η true κ _ _ hn hq hκ
      ⟨hn.two, Nat.zero_le _⟩ (hb.dep i) ht hM
  · refine hm (gamTM P lawM q.θ q.B q.J M t false κ) ha hb hr hN ?_
    intro k i
    exact hg P lawM kp kc (Fintype.card V) h η false κ _ _ hn hq hκ (ha.dep k) (hb.dep i) ht hM

theorem core_at (d kθ kp a c rE : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (kc h : ℕ) (η : ℚ) {S r t nK : ℕ} (κ : TKey V d),
    let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
    Bd S (Fintype.card V) 1 → ParBd S q a → Bd S (Xb (Fintype.card V) h η) 10 →
    Bd S h 1 → Bd S t 1 → Bd S nK c → Bd S r rE → KeyBd S 𝔗 lawM κ →
    Bd S (coreM P lawM q h (citCutsM P q h).val r t nK κ).time e := by
  obtain ⟨b, hb⟩ := cut_bound d kθ a
  obtain ⟨u, hu⟩ := norm_bound b
  obtain ⟨v, hv⟩ := norm_value kp a
  obtain ⟨e, he⟩ := core_tail d kθ a b c rE (u + v + 2)
  apply Exists.intro
  intro V _ _ P 𝔗 lawM kc h η S r t nK κ q hn hq hx hh ht hk hr hκ
  let cu := (citCutsM P q h).val
  let last := (eqN (t + 1) h).val
  have hd : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) κ.2.2.2.1.2.isLt
  have hcut (j : ℕ) := hb P kp kc h η j hd hq hh hn
  have hnorm (j : ℕ) : NormBd S (wNormM (cutAtM P cu j).val).val (u + v + 2) := by
    have hvj := hv P kθ kc h η j hn hx hq
    exact ⟨hvj.1, (hu (hcut j)).sz.up (by omega), hvj.2.up (by omega)⟩
  have hw1 : NormBd S 1 (u + v + 2) :=
    ⟨zero_le_one, (oneQ hn.two).up (by omega), by rw [Nat.ceil_one]; exact (num hn.two 1).up (by omega)⟩
  have hwb := (hu (hcut t)).tm.up (show u ≤ u + v + 2 by omega)
  have tail {wa : ℚ} (hw : NormBd S wa (u + v + 2)) :=
    he P lawM kp kc h η last κ hn hq hx hh ht hk hr hκ (hcut (t+1)) (hcut t) hw hwb (hnorm t)
  unfold coreM
  simp only [Costfix.checkedM_eq, cutBoundsM_eq]
  apply Bd.bind
  · exact ht.ncmp (num hn.two 1)
  apply Bd.bind
  · exact (ht.plus 1).ncmp hh
  apply Bd.bind
  · exact (ht.plus 1).plus 1
  apply Bd.bind
  · exact ht.plus 1
  apply Bd.bind
  · exact hk.bits.plus 1
  apply time_if
  · apply Bd.bind
    · exact num hn.two 0
    exact tail hw1
  · apply Bd.bind
    · exact (hu (hcut (t + 1))).tm
    exact tail (hnorm (t + 1))

end CritFPTAS.CITNM.cx
