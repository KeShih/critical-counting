import CritFPTAS.CA1V2_P7K_S1_1b_Cut
import CritFPTAS.CA1V2_P7K_S3w

/-!
# CA-1 v2, P7K, Step 1, piece 1c: the demand rows of a frame (arms, sites, slots)

For piece 1c (`P7K.Piece1c`, CA1V2_P7K_S1_I.lean). A demand row of `D4.atSlot` carries one leg,
the arm `path` of `D4.arms` from its issuer `v i` through the slot root `y`, and its heat-bath
site is the last vertex of that arm (CA1V2_D4.lean:262–296). The arm is a simple path starting
`v i, y`, so the site is not the issuer (cover.md:60: "the endpoint cannot be the issuer itself").
A natural run of length at least one forces `y = v (i+1)`, hence the successor slot
(`slot_of_root`), which no side slot of an `O, P` word is (`sideSlot_ne`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.C1c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## Arms -/

section Arms
variable (x : Instc d)

theorem routes_spec : ∀ (n : ℕ) (pre : List x.V) (z : x.V), (pre ++ [z]).Nodup →
    ∀ path ∈ D4.routes x false n pre z, (pre ++ [z]) <+: path ∧ path.Nodup
  | 0, pre, z, hnd, path, hp => by
    simp only [D4.routes, List.mem_singleton] at hp
    subst hp
    exact ⟨List.prefix_refl _, hnd⟩
  | n + 1, pre, z, hnd, path, hp => by
    simp only [D4.routes] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨List.prefix_refl _, hnd⟩
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hp
      split at hy
      · simp at hy
      · rename_i hyn
        have hnd' : (pre ++ [z] ++ [y]).Nodup := by
          rw [← List.concat_eq_append]
          exact hnd.concat hyn
        obtain ⟨h1, h2⟩ := routes_spec n (pre ++ [z]) y hnd' path hy
        exact ⟨(List.prefix_append _ _).trans h1, h2⟩

variable (w : Word d x.t)

theorem slotRoot_some {i : ℕ} {s : Fin d} {y : x.V} (h : D4.slotRoot x w i s = some y) :
    x.P.slots (SCB25.bareVtx x.P w i)
      (if i = 0 then none else some (SCB25.bareVtx x.P w (i - 1))) s = some y ∧ y ∈ x.P.S := by
  unfold D4.slotRoot at h
  obtain ⟨y', hy', hyy⟩ := Option.bind_eq_some_iff.mp h
  split at hyy
  · cases hyy
    exact ⟨hy', by assumption⟩
  · cases hyy

theorem slotRoot_ne {i : ℕ} {s : Fin d} {y : x.V} (h : D4.slotRoot x w i s = some y) :
    SCB25.bareVtx x.P w i ≠ y :=
  x.P.G.ne_of_adj (x.P.slot_adj _ _ _ _ (slotRoot_some x w h).1).1

theorem slotRoot_inj {i : ℕ} {s s' : Fin d} {y : x.V} (h : D4.slotRoot x w i s = some y)
    (h' : D4.slotRoot x w i s' = some y) : s = s' :=
  x.P.slot_inj _ _ _ _ _ (slotRoot_some x w h).1 (slotRoot_some x w h').1

/-- **An arm** starts at the issuer and its slot root and is a simple path. -/
theorem arms_spec {i : ℕ} {s : Fin d} {path : List x.V} (hp : path ∈ D4.arms x w i s false) :
    ∃ y rest, D4.slotRoot x w i s = some y ∧ path = SCB25.bareVtx x.P w i :: y :: rest ∧
      path.Nodup := by
  unfold D4.arms at hp
  cases hr : D4.slotRoot x w i s with
  | none => rw [hr] at hp; simp at hp
  | some y =>
    rw [hr] at hp
    have hne := slotRoot_ne x w hr
    obtain ⟨hpre, hnd⟩ := routes_spec x _ [SCB25.bareVtx x.P w i] y (by simp [hne]) path hp
    obtain ⟨rest, rfl⟩ := hpre
    exact ⟨y, rest, rfl, by simp, hnd⟩

/-- The heat-bath endpoint of an arm is not its issuer. -/
theorem arm_last_ne {i : ℕ} {s : Fin d} {path : List x.V} (hp : path ∈ D4.arms x w i s false) :
    path.getLast?.getD x.P.root ≠ SCB25.bareVtx x.P w i := by
  obtain ⟨y, rest, -, rfl, hnd⟩ := arms_spec x w hp
  intro he
  have hmem : (SCB25.bareVtx x.P w i :: y :: rest).getLast (by simp) ∈ y :: rest := by
    rw [List.getLast_cons (by simp)]
    exact List.getLast_mem _
  have hl : (SCB25.bareVtx x.P w i :: y :: rest).getLast (by simp) = SCB25.bareVtx x.P w i := by
    rw [List.getLast?_eq_some_getLast (by simp)] at he
    exact he
  rw [hl] at hmem
  exact (List.nodup_cons.mp hnd).1 hmem

/-- A natural run of length at least one of an arm passes to `v (i+1)`. -/
theorem arm_natural_pos {i : ℕ} {s : Fin d} {path : List x.V}
    (hp : path ∈ D4.arms x w i s false)
    (hn : 1 ≤ D4.natural x w i (path.map ConcreteC.vEnc)) :
    D4.slotRoot x w i s = some (SCB25.bareVtx x.P w (i + 1)) ∧ i < x.t := by
  obtain ⟨y, rest, hr, rfl, -⟩ := arms_spec x w hp
  rw [Cut.natural_map_vEnc] at hn
  simp only [SC.Phi.Filter.natRun] at hn
  split_ifs at hn with hc
  · obtain ⟨rfl, hi⟩ := hc
    exact ⟨hr, by omega⟩
  · simp at hn

/-- The successor slot of a live path leads to the next backbone vertex (as in
CA1V2_P7K_S1_1d_Succ.lean, `succ_slot`). -/
theorem succ_slot (hw : (x.P.bareRun w).isSome) {j : ℕ} (hj : j < x.t) :
    D4.slotRoot x w j (AH.N.RD8S.slotL (letterAt w ⟨j, hj⟩)) = some (D6.vertex x w (j + 1)) := by
  have hp : (x.P.bareRun (SCB25.wordPref w (j+1) hj)).isSome :=
    SCStatic.Tr.bareRun_wpre_isSome x.P w hw (j+1) hj
  obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp hp
  have he := hb
  rw [SCB25.wordPref_succ, x.P.bareRun_ext] at he
  obtain ⟨bs₀, hb₀, hs⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v, hv, hvS, _, rfl⟩ := x.P.bdc_step hs
  have hpred : D6.previous x w j = bs₀.pred := by
    cases j with
    | zero =>
      rw [SCB25.wordPref_zero] at hb₀
      cases hb₀
      rfl
    | succ j =>
      rw [SCB25.wordPref_succ, x.P.bareRun_ext] at hb₀
      obtain ⟨bs₁, hb₁, hs₁⟩ := Option.bind_eq_some_iff.mp hb₀
      obtain ⟨_, _, _, _, rfl⟩ := x.P.bdc_step hs₁
      rw [D6.previous, if_neg (Nat.succ_ne_zero j)]
      change some (D6.vertex x w j) = some bs₁.cur
      rw [D6.vertex, SCB25.bareVtx, dif_pos (by omega), hb₁]
  have hcur : D6.vertex x w j = bs₀.cur := by
    simp only [D6.vertex, SCB25.bareVtx, dif_pos hj.le, hb₀]
  have hnext : D6.vertex x w (j + 1) = v := by
    simp only [D6.vertex, SCB25.bareVtx, dif_pos (show j+1 ≤ x.t from hj), hb]
  have hprev' : (if j = 0 then none else some (SCB25.bareVtx x.P w (j - 1))) = bs₀.pred := by
    rw [← hpred]; rfl
  unfold D4.slotRoot
  dsimp only
  rw [hprev', show SCB25.bareVtx x.P w j = bs₀.cur from hcur]
  simp only [AH.N.RD8S.slotL]
  rw [hv, hnext]
  simp [hvS]

/-- **A slot whose root is the next backbone vertex is the successor slot.** -/
theorem slot_of_root (hw : x.P.live w) {i : ℕ} {s : Fin d} (hi : i < x.t)
    (h : D4.slotRoot x w i s = some (SCB25.bareVtx x.P w (i + 1))) :
    s = AH.N.RD8S.slotL (letterAt w ⟨i, hi⟩) :=
  slotRoot_inj x w h (succ_slot x w ((SC.KID.bare_path_simple x.P w).1 hw) hi)

end Arms

/-- A side slot is never the slot it is a side of. -/
theorem sideSlot_ne {n : ℕ} (J : Fin n) (l : Fin (n - 1)) : D2.sideSlot J l ≠ J := by
  cases n with
  | zero => exact Fin.elim0 J
  | succ n => exact Fin.succAbove_ne J l

/-! ## Demand rows of `D4.atSlot` -/

section Rows
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem outputs_demand {i : ℕ} {s : Fin d} {r : RowD} (h : r ∈ D4.outputs x w i s)
    (hd : D4.demand r = true) :
    ∃ path ∈ D4.arms x w i s false, r.legs = [path.map ConcreteC.vEnc] ∧
      r.site = some (ConcreteC.vEnc (path.getLast?.getD x.P.root)) ∧ r.slot = some s.val ∧
      (r.ch = .aux → r.phase.isSome) := by
  obtain ⟨path, hpath, ha⟩ := List.mem_flatMap.mp h
  refine ⟨path, hpath, ?_⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨rfl, rfl, rfl, fun h => by cases h⟩
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨⟨e, tst⟩, _, he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  simp [D4.demand] at hd

/-- **A demand row of `D4.atSlot`** carries one leg, the arm of its slot, and the arm's last
vertex as its site. -/
theorem atSlot_demand {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (h : q ∈ D4.atSlot L x w wd i name s) (hd : D4.demand q.1 = true) :
    ∃ path ∈ D4.arms x w i s false, q.1.legs = [path.map ConcreteC.vEnc] ∧
      q.1.site = some (ConcreteC.vEnc (path.getLast?.getD x.P.root)) ∧ q.1.slot = some s.val ∧
      (q.1.ch = .aux → q.1.phase.isSome) ∧ q.1.pos = i ∧ q.2.nm = name ∧ q.2.wd = wd := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨v, hv, hrv⟩ := List.mem_flatMap.mp hr
  obtain ⟨u, hu, hvu⟩ := List.mem_flatMap.mp hv
  obtain ⟨tm, rh, qr, rfl⟩ := S3w.terms_form hrv
  have hv' : v.legs = u.legs ∧ v.site = u.site ∧ v.slot = u.slot ∧ v.ch = u.ch ∧
      v.phase = u.phase ∧ v.pos = u.pos := by
    rcases S3w.alternatives_form hvu with rfl | ⟨k, b, -, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hl, hsi, hsl, hc, hph, hpo⟩ := hv'
  have hd' : D4.demand u = true := by
    have : D4.demand (D4.annotate wd name
        { v with traj := legsEdgeCount v, term := tm, rho := rh, qry := qr }).1 = D4.demand v := rfl
    rw [this] at hd
    unfold D4.demand at hd ⊢
    rw [← hc]
    exact hd
  rcases List.mem_cons.mp hu with rfl | hu
  · simp [D4.demand, D4.vacant] at hd'
  obtain ⟨path, hpath, h1, h2, h3, h4⟩ := outputs_demand hu hd'
  have hpos : u.pos = i := (S3w.outputs_facts hu).1
  refine ⟨path, hpath, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · change v.legs = _; rw [hl, h1]
  · change v.site = _; rw [hsi, h2]
  · change v.slot = _; rw [hsl, h3]
  · intro hch
    change v.phase.isSome = true
    rw [hph]
    apply h4
    change v.ch = _ at hch
    rw [← hc]
    exact hch
  · change v.pos = i; rw [hpo, hpos]

/-- The tag of a demand row is physical exactly for a physical demand. -/
theorem tagOf_demand {r : RowD} {a : Key x.V} (ht : D4.tagOf x r = some a)
    (_hph : r.ch = .aux → r.phase.isSome) :
    (r.ch = .phys ∧ ∃ n, r.site = some n ∧ a = D4.physical (ConcreteC.vDec x.P n)) ∨
      (r.ch = .aux ∧ a.2 ≠ []) := by
  unfold D4.tagOf at ht
  split at ht
  · rename_i hc
    left
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨hc, n, hn, rfl⟩
  · rename_i hc
    right
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨hc, by simp [D4.phase]⟩
  · cases ht

end Rows

/-! ## Terminal rows: positions and slots -/

section Terminal
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

/-- **The terminal rows sit at or after the terminal mark**, and a named row is on a side slot. -/
theorem back_rows {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {u : WWord d} (ht : D4.terminal h = .wd u)
    (hu : u.StPos) {q : D4.Inc d} (hq : q ∈ back) :
    D4.mark (D4.terminal h) ≤ q.1.pos ∧ q.1.pos ≤ u.e ∧
      ∃ wd name s', q ∈ D4.atSlot L x w wd q.1.pos name s' ∧
        (name.isSome → ∃ (hi : q.1.pos < x.t) (l : Fin (d - 1)),
          s' = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hi⟩)) l) := by
  have hmk : D4.mark (D4.terminal h) = u.st.cdPiv.getD u.s := by rw [ht]; rfl
  have side : ∀ (role : Role) (a : Side d) (v : D4.Inc d), v ∈ D4.sideMenu L x w h u role a →
      v.1.pos = a.piv ∧ ∃ wd name s', v ∈ D4.atSlot L x w wd v.1.pos name s' ∧
        (name.isSome → ∃ (hi : v.1.pos < x.t) (l : Fin (d - 1)),
          s' = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨v.1.pos, hi⟩)) l) := by
    intro role a v hv
    unfold D4.sideMenu at hv
    split at hv
    · rename_i hi
      obtain ⟨l, -, hl⟩ := List.mem_flatMap.mp hv
      have hpos := (S3w.atSlot_facts hl).2.2.1
      refine ⟨hpos, ?_⟩
      rw [hpos]
      exact ⟨_, _, _, hl, fun _ => ⟨hi, l, rfl⟩⟩
    · simp at hv
  unfold D4.terminalRows at hb
  rw [ht] at hb
  dsimp only at hb
  split at hb
  · rename_i i hst
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_singleton.mp hq with rfl
    have hpos := (S3w.atSlot_facts hr).2.2.1
    unfold WWord.StPos at hu
    rw [hst] at hu
    refine ⟨by rw [hmk, hst, hpos]; rfl, by rw [hpos]; exact hu.2, _, _, _, by rw [hpos]; exact hr, ?_⟩
    intro hn; simp at hn
  · rename_i a hst
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_singleton.mp hq with rfl
    obtain ⟨hpos, rest⟩ := side _ _ _ hr
    unfold WWord.StPos at hu
    rw [hst] at hu
    refine ⟨by rw [hmk, hst, hpos]; exact hu.1, by rw [hpos]; exact hu.2, rest⟩
  · rename_i a b hst
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨q', hq', he⟩ := List.mem_filterMap.mp hm
    split at he
    · cases he
      unfold WWord.StPos at hu
      rw [hst] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · obtain ⟨hpos, rest⟩ := side _ _ _ hr
        refine ⟨by rw [hmk, hst, hpos]; exact hu.2.1, by rw [hpos]; exact hu.2.2.1, rest⟩
      · obtain ⟨hpos, rest⟩ := side _ _ _ hq'
        refine ⟨by rw [hmk, hst, hpos]; exact hu.2.2.2.1, by rw [hpos]; exact hu.2.2.2.2, rest⟩
    · cases he
  · simp at hb

end Terminal

end CritFPTAS.CA1V2J.P7K.S1.C1c
end
