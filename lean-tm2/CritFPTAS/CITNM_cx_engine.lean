import CritFPTAS.CITNM_cx_fin

/-! CN-M2. Charge engCM on the request actually constructed by gamTM (CITNMDefs.lean:420). -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}


theorem eng_size (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ)
    (f : CSt V cs.J K → ℚ) (fm : CSt V cs.J K → TimeM ℚ) (M : ℕ) :
    let m := engCM P cs K s f fm M [cStart P cs.J K]
    sizeQ m.val ≤ 2 * m.time + 1 :=
  DampQ.N.sizeQ_engAM_val_le (cInst P cs K s f) (cNextM P cs K) (cArrM P cs K)
    (cErsM P cs K) (fun _ => cWtM P cs K) fm (ceS V d cs.J K) (gT V d) M _

theorem step_bound (d a b : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    {S : ℕ} {cs : CSpec V d}, Bd S (Fintype.card V) 1 → Bd S cs.J a →
    Bd S cs.req.length 1 → Bd S cs.Da.length b → Bd S cs.Db.length b →
    Bd S (CS.cStepB V d cs cs.req.length) e := by
  apply Exists.intro
  intro V _ _ S cs hv hj hk ha hb
  have hg := graph_price d hv
  have hd := num hv.two d
  have hw := (hg.times 2).plus 1
  have ht := (hg.times 3).plus 1
  have h1 := ((hd.mul ((hd.times 2).plus 2)).plus 1).add ((hd.mul (hg.plus 1)).plus 1)
  have h2 := ((hk.mul (hg.plus 1)).plus 1).add (hw.add ((hk.times 3).plus 8))
  have h3 := ((hd.plus 1).mul (hg.plus 1)).plus 1
  have h4 := (ha.mul (ht.plus 1)).plus 1
  have h5 := (hb.mul (ht.plus 1)).plus 1
  exact ((((((hg.times 2).add h1).add h2).add h3).add h4).add h5).add (((hj.times 3).plus 8).times 2)

theorem engine_bound (d kθ a b c : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (kp kc n h : ℕ) (η : ℚ) {S t MA : ℕ} (last : Bool)
    (κ : TKey V d) (ca cb : HRec V d) (y : V) (R : List (V × Option (MoveType V d))),
    let q := mkPar ⟨kθ,kp,kc⟩ n h η
    Bd S (Fintype.card V) 1 → ParBd S q a → Bd S R.length 1 → Bd S ca.D.length b →
    Bd S cb.D.length b → Bd S t 1 → Bd S MA c →
    QB S (engCM P ⟨q.J, ca.D, cb.D, R, some y⟩ R.length t
      (gamFin q.θ q.B q.J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D cb.u.toDart
        (nReqM R).val)
      (gamFinM q.θ q.B q.J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D cb.u.toDart
        (nReqM R).val) MA [cStart P q.J R.length]) e := by
  obtain ⟨u, hu⟩ := gamFin_bound d a 1 b
  obtain ⟨v, hv⟩ := step_bound d a b
  obtain ⟨C, hc⟩ := CS.engCM_time_le
  apply Exists.intro
  intro V _ _ P kp kc n h η S t MA last κ ca cb y R q hn hq hr ha hb ht hm
  let cs : CSpec V d := ⟨q.J,ca.D,cb.D,R,some y⟩
  let f := gamFin q.θ q.B q.J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D
    cb.u.toDart (nReqM R).val
  let fm := gamFinM q.θ q.B q.J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D
    cb.u.toDart (nReqM R).val
  let D := (kθ + 2) ^ q.J * (kθ + 2) ^ q.J
  have hd : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) κ.2.2.2.1.2.isLt
  have hD : 0 < D := by unfold D; positivity
  have hg : ∀ z, OnGrid D 1 (f z) :=
    CITN.N.cuts_core_gamFin_grid kθ q.J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart
      ca.D cb.u.toDart (nReqM R).val
  have hnR : (nReqM R).val ≤ R.length := by
    rw [NV.nReqM_val]
    exact List.length_filter_le _ _
  have hf : ∀ z, (fm z).val = f z ∧ (fm z).time ≤ S ^ u := fun z =>
    ⟨NV.gamFinM_val _ _ _ _ _ _ _ _ _ _ _ _ _ z,
      (hu _ _ _ _ _ _ _ _ _ z hn hq hr hnR ha).tm.le⟩
  have hc' := hc hd P cs R.length t f fm (S ^ u) D MA hD hg hf
  have hs := hv (cs := cs) hn hq.j hr ha hb
  have hL := num hn.two (CITN.nL d)
  have hdg := (num hn.two (kθ + 2)).bits.bpow hq.j
  have hj := hq.j.plus 2
  have hcard := (card_bound hn).mul (hj.mul (hj.mul (hr.plus 2)))
  have hp := graph_price d hn
  have he := ((hp.times 2).add (((hq.j.add hr).plus 4).times 3)).plus 1
  have h0 := (((((ht.add hL).add hm).add hcard).add (num hn.two (d+1))).plus 1).add
    (hdg.bmul hdg)
  have h1 := ((((h0.add ((hL.add hs).add (pwr hn.two u))).add he).add hp).plus 2).pow C
  simp only [CSt, Fintype.card_prod, Fintype.card_fin] at hc'
  have htime := h1.sub hc'
  exact htime.add (((htime.times 2).plus 1).sub (eng_size P cs R.length t f fm MA))

end CritFPTAS.CITNM.cx
