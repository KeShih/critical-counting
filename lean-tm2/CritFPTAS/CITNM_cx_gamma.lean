import CritFPTAS.CITNM_cx_engine
import CritFPTAS.CITNM_citKsM_time_tab

/-! CN-M2, the time and result size of gamTM (CITNMDefs.lean:420).
Use only the report lengths of an enumerated key and the final weights of its counter instance. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

variable {S a b : ℕ} {𝔗 : PublicTable V d}

structure KeyBd (S : ℕ) (𝔗 : PublicTable V d)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (κ : TKey V d) : Prop where
  k : Bd S 𝔗.k 1
  len : κ.2.2.2.2.length = 𝔗.k
  sum : Bd S (κ.2.2.2.2.map List.length).sum 1
  honest : LawHonest 𝔗 lawM S
  law : ∀ i j p c ℓ T, sizeQ (lawM i j p c ℓ T).val ≤ S ^ 7

theorem key_bound (P : DirectedProblem V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    {K Ns mm B cL N t : ℕ} {κ : TKey V d}
    (hL : LawHonest 𝔗 lawM cL) (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N)
    (hT : TabBound 𝔗 K Ns mm B) (hκ : κ ∈ citKs P sE t)
    (hw : tabW d K Ns mm B ≤ S) (hpow : (N + 1) ^ 𝔗.k ≤ S) (hcl : cL ≤ S) (hS : 2 ≤ S) :
    KeyBd S 𝔗 lawM κ := by
  have hd : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) κ.2.2.2.1.2.isLt
  obtain ⟨ht, hlen⟩ := CITN.N.cuts_core_key_facts P sE hκ
  refine ⟨base hS ?_, hlen, base hS ?_, fun i j p c ℓ T =>
    ⟨(hL i j p c ℓ T).1, (hL i j p c ℓ T).2.trans hcl⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos 𝔗.k with hk | hk
    · omega
    have hp := (ctx_pos hd P sE hN hT.2.1 hk).1
    exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by omega : 2 ≤ N + 1) _).trans hpow)
  · have h := CITN.N.citN_size_key_size_le P sE hT hκ
    rw [TKey.size, ht] at h
    omega
  · intro i j p c ℓ T
    rw [(hL i j p c ℓ T).1]
    obtain ⟨hnum,hden⟩ := hT.2.2.2 i j p c ℓ T
    have hb := (base hS (show B ≤ S by unfold tabW at hw; omega)).plus 1
    exact (hb.add hb).sub (by
      simpa only [sizeQ, Nat.size_pow] using Nat.add_le_add (size_mono hnum) (size_mono hden)) |>.le

theorem report_le {α : Type} {l : List (List α)} (h : Bd S (l.map List.length).sum 1)
    {x : List α} (hx : x ∈ l) : x.length ≤ S := by
  have h1 := h.le
  rw [pow_one] at h1
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hx)).trans h1

theorem law_bound : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {d S : ℕ}
    {𝔗 : PublicTable V d} {lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ}
    {κ : TKey V d} (t : ℕ), KeyBd S 𝔗 lawM κ → QB S (lawProdM lawM t κ) e := by
  apply Exists.intro
  intro V _ _ d S 𝔗 lawM κ t h
  have hl (i : Fin 𝔗.k) : (κ.2.2.2.2.getD i.val []).length ≤ S := by
    have hi : i.val < κ.2.2.2.2.length := h.len.symm ▸ i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact report_le h.sum (List.getElem_mem hi)
  have hk := h.k
  have hS := base hk.two (le_refl S)
  have hB := pwr hk.two 7
  have ht1 := (hk.mul (((hk.add (hS.plus 1)).add hS).plus 1)).plus 1
  have ht2 := ((hk.mul (((((num hk.two 2).add (hk.mul hB)).add hB).plus 2).pow 2)).add hk).plus 1
  have ht := (ht1.add ht2).sub (lawProdM_time_le lawM h.honest t κ hl h.law)
  exact ht.add (((hk.mul hB).plus 2).sub (lawProdM_size_le lawM t κ h.law))

theorem flat_bound {α : Type} (l : List (List α)) (hl : Bd S l.length 1)
    (hs : Bd S (l.map List.length).sum 1) :
    let f := flatMapL (fun r => mapL (fun x => pure x) r) l
    Bd S f.time 8 ∧ Bd S f.val.length 1 := by
  intro f
  constructor
  · unfold f
    rw [flatMapL_time]
    have h := hc_sum_map_le_mul l (fun r => (mapL (fun x => pure x) r).time) (c := S + 1)
      (fun r hr => by simpa [mapL_time] using report_le hs hr)
    exact (((hl.mul ((base hl.two (le_refl S)).plus 1)).sub h).add hl).plus 1
  · have heq : f.val = l.flatten := by
      rw [List.flatten_eq_flatMap]
      simp only [f, flatMapL_val, mapL_val, val_pure, List.map_id']
      rfl
    rw [heq, List.length_flatten]
    exact hs

theorem req_length {l R : List (V × Option (MoveType V d))} (h : (mkReqM l).val = some R) :
    R.length ≤ l.length := by
  rw [NV.mkReqM_val] at h
  simp only [mkReq] at h
  split at h
  · rw [← Option.some.inj h]
    exact (List.dedup_sublist l).length_le
  · contradiction

theorem req_bound (d : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {S : ℕ}
    (l : List (V × Option (MoveType V d))), Bd S (Fintype.card V) 1 → Bd S l.length 1 →
    Bd S (mkReqM l).time e := by
  apply Exists.intro
  intro V _ _ S l hv hl
  have hg := graph_price d hv
  have ht := (hg.times 3).plus 1
  have h1 := ((hl.plus 1).pow 2).mul (ht.plus 2)
  have h2 := (hl.mul (((hl.mul ((hg.add ht).plus 1)).plus 1).plus 1)).plus 1
  exact (h1.add h2).sub (mkReqM_time_le l)

/-- Arithmetic suffix including the engine invocation, with its two rational subcalls abstract. -/
theorem gam_suffix (d a b c : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {S : ℕ}
    (R : List (V × Option (MoveType V d))) (B : ℚ) (lp eng : TimeM ℚ),
    Bd S R.length 1 → Bd S (sizeQ B) a → QB S lp b → QB S eng c →
    QB S (do
      let nl ← castQ (CITN.nL d)
      let z ← divQ 1 nl
      let l ← lp
      let v ← mulQ z l
      let B2 ← mulQ B B
      let w ← mulQ v B2
      let _ ← nReqM R
      let _ ← lengthL R
      let x ← eng
      mulQ w x) e := by
  apply Exists.intro
  intro V _ _ S R B lp eng hr hb hl he
  have hn := num hr.two (CITN.nL d)
  have h1 := oneQ hr.two
  have hz := h1.qdiv hn.cast
  have hv := hz.qmul hl.sz
  have hB2 := hb.qmul hb
  apply Bd.qbind
  · exact hn.bits.plus 1
  apply Bd.qbind
  · exact h1.arith hn.cast
  apply Bd.qbind
  · exact hl.tm
  apply Bd.qbind
  · exact hz.arith hl.sz
  apply Bd.qbind
  · exact hb.arith hb
  apply Bd.qbind
  · exact hv.arith hB2
  apply Bd.qbind
  · exact ((hr.plus 1).add (hr.plus 1)).sub (nReqM_time_le R)
  apply Bd.qbind
  · exact hr.plus 1
  apply Bd.qbind
  · exact he.tm
  exact (hv.qmul hB2).product he.sz

theorem gam_bound (d kθ a b c : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (kp kc n h : ℕ) (η : ℚ) {S t MA : ℕ} (last : Bool) (κ : TKey V d) (ca cb : HRec V d),
    let q := mkPar ⟨kθ,kp,kc⟩ n h η
    Bd S (Fintype.card V) 1 → ParBd S q a → KeyBd S 𝔗 lawM κ →
    Bd S ca.D.length b → Bd S cb.D.length b → Bd S t 1 → Bd S MA c →
    QB S (gamTM P lawM q.θ q.B q.J MA t last κ ca cb) e := by
  obtain ⟨r, hr⟩ := req_bound d
  obtain ⟨l, hl⟩ := law_bound
  obtain ⟨u, hu⟩ := engine_bound d kθ a b c
  obtain ⟨v, hv⟩ := gam_suffix d a l u
  apply Exists.intro
  intro V _ _ P 𝔗 lawM kp kc n h η S t MA last κ ca cb q hn hq hk ha hb ht hm
  have hg := graph_price d hn
  have hf := flat_bound κ.2.2.2.2 (hk.len.symm ▸ hk.k) hk.sum
  let fl := (flatMapL (fun l => mapL (fun x => pure x) l) κ.2.2.2.2).val
  unfold gamTM
  apply Bd.qbind
  · exact hg
  cases (slotM P κ.2.2.1 κ.2.1 (κ.2.2.2.1.1 κ.2.2.2.1.2)).val with
  | some y =>
    apply Bd.qbind
    · exact hg
    apply qif0
    apply Bd.qbind
    · exact hf.1
    apply Bd.qbind
    · exact hr fl hn hf.2
    cases hR : (mkReqM (flatMapL (fun l => mapL (fun x => pure x) l) κ.2.2.2.2).val).val with
    | some R =>
      have hlen := hf.2.sub (req_length hR)
      exact hv R q.B _ _ hlen hq.bs (hl t hk)
        (hu P kp kc n h η last κ ca cb y R hn hq hlen ha hb ht hm)
    | none => exact qzero hn.two _
  | none => exact qzero hn.two _

end CritFPTAS.CITNM.cx
