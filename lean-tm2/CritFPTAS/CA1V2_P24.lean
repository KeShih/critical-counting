import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D12
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P17
import CritFPTAS.CA1V2_P20
import CritFPTAS.ahm2bN_revLab_law

/-!
# CA-1 v2, P24. Realization of the private readout

Each supported nonempty trial reports the addresses of all its pieces.
The report fixes every priority used by a matching row, even if a different
live path realizes that row. Empty trials only take the unselected branch.

For the matrix product we weight each state by the attenuation raised to
its spelling grade. The terminal functional cancels this weight at every
blank bank. P20 then identifies the result with the private polynomial.
The scalar summand supplies the constant term (CA1V2JSelected.lean:169).
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open AH CA2 ReadoutAsm Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace P24

/-! ## Positive past reports at real and terminal trials (packets.md:3–15) -/

section Paths
open D10 (Code Trial)

variable {d m : ℕ} (p : Par) (x : Instc d) (w : Word d x.t)

theorem simple (hw : x.P.live w) (i j : ℕ) (hi : i ≤ x.t) (hj : j ≤ x.t)
    (e : D6.vertex x w i = D6.vertex x w j) : i = j :=
  (SCB25.bare_path_props x.P w (x.P.sdl_bareLive_of_live w hw)).2.2.1 i j hi hj e

theorem hist (j : Fin x.t) :
    stepHist x.t w j = ⟨j.rev.val, SCB25.wordPref w j.rev.val j.rev.isLt.le⟩ := by
  have he : (stepHist x.t w j).1 = j.rev.val := stepHist_fst _ _ _
  have hle := he.le.trans j.rev.isLt.le
  have h : (stepHist x.t w j).2 = SCB25.wordPref w _ hle := by
    funext i
    refine (stepHist_snd _ _ _ _ i.isLt).trans ?_
    unfold SCB25.wordPref
    congr 1
    apply Fin.ext
    simp only [stepHist_fst]
    omega
  refine (congrArg (Sigma.mk _) h).trans ?_
  exact congrArg (fun n : Fin (x.t+1) => (⟨n.val, SCB25.wordPref w _ (Nat.le_of_lt_succ n.isLt)⟩ :
    Σ t, Word d t)) (show (⟨_,Nat.lt_succ_of_le hle⟩ : Fin (x.t+1)) =
      ⟨_,Nat.lt_succ_of_le j.rev.isLt.le⟩ from Fin.ext he)

theorem livePref (hw : x.P.live w) (i : ℕ) (hi : i ≤ x.t) :
    x.P.live (SCB25.wordPref w i hi) := by
  rcases hi.eq_or_lt with rfl | hi
  · rwa [SCB25.wordPref_self]
  · let j := (⟨i,hi⟩ : Fin x.t).rev
    obtain ⟨st,_,hr,_⟩ := AH.N.revLab_law_live_step x.P w hw j
    rw [hist, show j.rev = ⟨i,hi⟩ from Fin.rev_rev _] at hr
    exact Option.isSome_iff_exists.mpr ⟨_,hr⟩

theorem arrival (hw : x.P.live w) (i : ℕ) (hi : i ≤ x.t) :
    trace x w i = some (D6.vertex x w i) := by
  obtain ⟨st,hr⟩ := Option.isSome_iff_exists.mp (livePref x w hw i hi)
  obtain ⟨bs,hb,_⟩ := x.P.live_bare _ st hr
  simp only [trace,D6.vertex,SCB25.bareVtx,dif_pos hi,hb,Option.map_some]

theorem cur (i : ℕ) (hi : i ≤ x.t) {st : WalkState x.V}
    (hr : x.P.run (SCB25.wordPref w i hi) = some st) :
    st.cur = D6.vertex x w i := by
  obtain ⟨bs,hb,hc,_⟩ := x.P.live_bare _ st hr
  simpa only [D6.vertex,SCB25.bareVtx,dif_pos hi,hb] using hc.symm

theorem pred (i : ℕ) (hi : i ≤ x.t) {st : WalkState x.V}
    (hr : x.P.run (SCB25.wordPref w i hi) = some st) :
    st.pred = D6.previous x w i := by
  cases i with
  | zero =>
    simp only [DirectedProblem.run,Option.some.injEq] at hr
    subst st
    rfl
  | succ n =>
    rw [SCB25.wordPref_succ,DirectedProblem.run_ext] at hr
    obtain ⟨st₀,h₀,h₁⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨u,_,_,rfl⟩ := x.P.step_eq_some h₁
    exact congrArg some (cur x w n _ h₀)

theorem key (hw : x.P.live w) (j : Fin x.t) :
    depKey x.P w j = (D6.vertex x w j.rev.val,D6.previous x w j.rev.val,w j) := by
  obtain ⟨st,hr⟩ := Option.isSome_iff_exists.mp (livePref x w hw _ j.rev.isLt.le)
  unfold depKey
  rw [hist]
  simp only [hr,cur x w _ _ hr,pred x w _ _ hr]

def raw (i : ℕ) : D11.Raw x :=
  (D6.vertex x w i, D6.previous x w i, if h : i < x.t then some (w (Fin.rev ⟨i,h⟩)) else none)

theorem past (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t) (v : x.V) (a : MoveType x.V d) :
    x.P.pastType (SCB25.wordPref w n hn) v = some a ↔
      ∃ i < n, raw x w i = (v,a.1,some a.2) := by
  induction n with
  | zero => simp [DirectedProblem.pastType]
  | succ n ih =>
    obtain ⟨st,hr⟩ := Option.isSome_iff_exists.mp (livePref x w hw n (by omega))
    rw [SCB25.wordPref_succ, DirectedProblem.pastType_succ_of_run _ _ (st0 := st)
      (by simpa [ext] using hr)]
    simp only [ext,Fin.cons_zero,Fin.tail_cons,cur x w _ _ hr,pred x w _ _ hr]
    split
    · next he =>
      constructor
      · intro ha
        cases Option.some.inj ha
        exact ⟨n,by omega,by simp [raw,he,show n < x.t from hn,letterAt]⟩
      · rintro ⟨i,hi,h⟩
        have ei : i = n := simple x w hw i n (by omega) (by omega)
          ((congrArg Prod.fst h).trans he.symm)
        subst i
        simpa [raw,show n < x.t from hn,he,letterAt,Prod.ext_iff] using h
    · next he =>
      rw [ih (by omega)]
      constructor
      · rintro ⟨i,hi,h⟩
        exact ⟨i,by omega,h⟩
      · rintro ⟨i,hi,h⟩
        have : i ≠ n := by rintro rfl; exact he (congrArg Prod.fst h)
        exact ⟨i,by omega,h⟩

/-- The complete local context of a replayed trial, including the address
of the issuer even for a zero length string. -/
def snap (n : ℕ) (hn : n ≤ x.t) (s : Code d) : D11.Context x :=
  ⟨n,D6.vertex x w n,D6.previous x w n,(raw x w n).2.2,
    (AH.decode x.P (D6.vertex x w n) s).map fun v =>
      (v,x.P.pastType (SCB25.wordPref w n hn) v)⟩

private theorem asks_here (u : x.V) (s : Code d) : u ∈ D10.asks x u s := by
  unfold D10.asks
  split <;> simp [AH.decode]

private theorem asks_subset (u : x.V) (s : Code d) :
    ∀ v ∈ D10.asks x u s, v ∈ AH.decode x.P u s := by
  intro v hv
  unfold D10.asks at hv
  split at hv
  · exact List.mem_toFinset.mp hv
  · exact List.mem_toFinset.mp (mem_inter.mp hv).1

private theorem decoded_append (u : x.V) (s t : Code d) (v : x.V) :
    AH.decodeFrom x.P u v (s ++ Fin.last (d+1) :: t) =
      AH.decodeFrom x.P u v s ++ AH.decodeFrom x.P u u t := by
  induction s generalizing v with
  | nil => simp [AH.decodeFrom]
  | cons a s ih =>
    simp only [List.cons_append,AH.decodeFrom]
    split
    · exact ih u
    · split <;> simp [ih]

private theorem pieces_le (u : x.V) (ss : List (Code d)) (t : Code d) (ht : t ∈ ss) :
    let s := List.intercalate [Fin.last (d+1)] ss
    t.length ≤ s.length ∧ AH.decodeFrom x.P u u t ⊆ AH.decodeFrom x.P u u s := by
  induction ss with
  | nil => simp at ht
  | cons a ss ih =>
    cases ss with
    | nil => simp at ht; subst t; simp
    | cons b bs =>
      let r := List.intercalate [Fin.last (d+1)] (b :: bs)
      dsimp only [List.intercalate_cons_cons,List.singleton_append]
      change t.length ≤ (a ++ Fin.last (d+1) :: r).length ∧
        AH.decodeFrom x.P u u t ⊆ AH.decodeFrom x.P u u (a ++ Fin.last (d+1) :: r)
      rw [decoded_append,List.length_append,List.length_cons]
      rcases List.mem_cons.mp ht with rfl | h
      · exact ⟨by omega, List.subset_append_left _ _⟩
      · obtain ⟨h₁,h₂⟩ := ih h
        exact ⟨h₁.trans (by change r.length ≤ _; omega),
          fun _ hz => List.mem_append_right _ (h₂ hz)⟩

theorem piece_le (u : x.V) {s t : Code d} (ht : t ∈ D11.pieces s) :
    t.length ≤ s.length ∧ AH.decode x.P u t ⊆ AH.decode x.P u s := by
  have h := pieces_le x u (D11.pieces s) t ht
  simp only [D11.pieces,List.intercalate_splitOn] at h
  exact ⟨h.1,List.cons_subset_cons _ h.2⟩

private theorem proj_seen {β : Type} [DecidableEq β] (f : Letter d → β)
    (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ D11.pieces s) :
    let g := snap x w n hn s
    let labels := g.past.filterMap fun (v,mv) => mv.map fun a => (v,a.1,some (f a.2))
    let atTime := fun i => (D6.vertex x w i,D6.previous x w i,(raw x w i).2.2.map f)
    insert (g.site,g.pre,g.current.map f)
        (labels.toFinset.filter fun z => z.1 ∈ D10.asks x g.site t) =
      ((range (n+1)).image atTime).filter fun z => z.1 ∈ D10.asks x g.site t := by
  let u := D6.vertex x w n
  apply Finset.ext
  intro z
  rw [Finset.mem_insert,Finset.mem_filter,Finset.mem_filter,Finset.mem_image]
  simp only [snap,List.mem_toFinset,List.mem_filterMap,
    List.mem_map,Option.map_eq_some_iff,mem_range]
  constructor
  · rintro (rfl | ⟨⟨_,⟨v,_,rfl⟩,a,ha,rfl⟩,hz⟩)
    · exact ⟨⟨n,by omega,rfl⟩,asks_here x _ _⟩
    · obtain ⟨i,hi,he⟩ := (past x w hw n hn v a).mp ha
      refine ⟨⟨i,by omega,?_⟩,hz⟩
      exact congrArg (fun q : D11.Raw x => (q.1,q.2.1,q.2.2.map f)) he
  · rintro ⟨⟨i,hi,rfl⟩,hz⟩
    by_cases e : i = n
    · subst i; exact Or.inl rfl
    have hi' : i < n := by omega
    have hi'' : i < x.t := by omega
    let a : MoveType x.V d := (D6.previous x w i,w (Fin.rev ⟨i,hi''⟩))
    have ha := (past x w hw n hn (D6.vertex x w i) a).mpr
      ⟨i,hi',by simp only [raw,dif_pos hi'']; rfl⟩
    refine Or.inr ⟨⟨_,⟨_,(piece_le x u ht).2 (asks_subset x u t _ hz),rfl⟩,a,ha,?_⟩,hz⟩
    simp [raw,hi'',a]

theorem seen_sub (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t)
    (s t : Code d) (ht : t ∈ D11.pieces s) :
    D11.seen x (snap x w n hn s) t ⊆ D11.known x w n := by
  have h := proj_seen x w id hw n hn s t ht
  simp only [Option.map_id_fun,id_eq] at h
  exact h.subset.trans (filter_subset _ _)

theorem view_eq (hw : x.P.live w) (j : Fin x.t) (b : Trial) (hn : D10.time j b ≤ x.t)
    (s t : Code d) (ht : t ∈ D11.pieces s) :
    D11.view x (snap x w (D10.time j b) hn s) b t = D10.view x w j b t := by
  have h := proj_seen x w (fun ℓ => ℓ.1 ℓ.2) hw _ hn s t ht
  have eq (i : ℕ) : (raw x w i).2.2.map (fun ℓ => ℓ.1 ℓ.2) = slotChron w i := by
    unfold raw slotChron
    dsimp only
    split <;> rfl
  dsimp only at h
  simp only [eq] at h
  exact congrArg (D10.View.mk (D10.time j b) (D6.vertex x w (D10.time j b)) b t) h

abbrev Draw := Fin (D12.Table p x).k → List x.V
abbrev kernel := readLabKernel x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁
def obs (j : Fin x.t) (T : Draw p x) : D11.Reports x :=
  D11.tableReports p x (x.P.report (stepHist x.t w j).2 T)

private theorem addresses (n : ℕ) (pre : Option x.V) (u : x.V) (ℓ : Letter d)
    (T : List x.V) (X : ReqLab (cutL p.CQ x.n x.s) d)
    (hX : rdReqW x.P p.B _ n pre u ℓ T X ≠ 0) (hne : List.ofFn X.2 ≠ []) :
    T = AH.decode x.P u (List.ofFn X.2) := by
  unfold rdReqW condW at hX
  split at hX
  · next h =>
    have h0 : X.1.val ≠ 0 := by simpa using hne
    have he : (if X.1.val = 0 then [] else AH.decode x.P u (List.ofFn X.2)) = T := h (0 : Fin 1)
    rwa [if_neg h0,eq_comm] at he
  · exact (hX rfl).elim

theorem report_eq (hw : x.P.live w) (j : Fin x.t) (T : Draw p x) (X : D11.Letters p x)
    (hX : labStepW x.P (kernel p x) (stepHist x.t w j).2 (w j) T X ≠ 0)
    (b : Trial) (hne : List.ofFn (X b).2 ≠ []) :
    obs p x w j T b = D11.replayReports p x w j X b := by
  obtain ⟨st,st',hr,hr'⟩ := AH.N.revLab_law_live_step x.P w hw j
  simp only [labStepW,hr] at hX
  change (∏ b : Trial, rdLabW x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁
    (stepHist x.t w j).1 st.pred st.cur (w j) T b (X b)) ≠ 0 at hX
  have hs (b : Trial) :
      rdLabW x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁
        (stepHist x.t w j).1 st.pred st.cur (w j) T b (X b) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hX) b (mem_univ _)
  have ht := AH.N.revLab_law_dummyTarget x.P _ hr _ hr'
  unfold obs D11.tableReports D11.replayReports
  simp only [depKey,hr,ht,Option.getD_some,DirectedProblem.report]
  revert hne
  refine Fin.addCases (fun i => ?_) (fun i => ?_) b
  · intro hne
    have hi := hs (Fin.castAdd 4 i)
    rw [rdLabW,Fin.addCases_left] at hi
    have he : (⟨i.val % 4,by omega⟩ : Fin 4) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [he,Fin.val_castAdd,if_pos i.isLt,addresses p x _ _ _ _ _ _ hi hne]
  · intro hne
    have hi := hs (Fin.natAdd 4 i)
    rw [rdLabW,Fin.addCases_right,rdDumReqW,ht] at hi
    have he : (⟨(Fin.natAdd 4 i).val % 4,by omega⟩ : Fin 4) = i :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have hge : ¬ (Fin.natAdd 4 i).val < 4 := by rw [Fin.val_natAdd]; omega
    simp only [he,if_neg hge,addresses p x _ _ _ _ _ _ hi hne]

theorem time_le (j : Fin x.t) (b : Trial) : D10.time j b ≤ x.t := by
  unfold D10.time
  split
  · exact j.rev.isLt.le
  · exact le_rfl

def ctx (j : Fin x.t) (o : D11.Reports x) (b : Trial) :=
  D11.context x j.rev.val (depKey x.P w j).2.1 (depKey x.P w j).1 (w j) o b

private theorem patch_last {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (u : Word d t) (j : Fin t) (hj : j.val = 0) (hu : P.live u) (vs : List V) :
    let k := depKey P u j
    patchReport k.2.1 k.1 (u j) (vs.map fun v => (v,P.pastType (stepHist t u j).2 v)) =
      vs.map fun v => (v,P.pastType u v) := by
  cases t with
  | zero => exact j.elim0
  | succ t =>
    have hj' : j = 0 := Fin.ext hj
    subst j
    obtain ⟨st,hr⟩ := Option.isSome_iff_exists.mp (live_tail P hu)
    simp only [depKey,stepHist_zero,hr,patchReport,List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply,P.pastType_succ_of_run u hr]
    by_cases h : v = st.cur
    · simp [h]
    · simp [h,Ne.symm h]

private theorem target_last (hw : x.P.live w) (j : Fin x.t) (hj : j.val = 0) :
    dummyTarget x.P (depKey x.P w j).2.1 (depKey x.P w j).1 (w j) =
      some (D6.vertex x w x.t) := by
  obtain ⟨st,st',hr,hr'⟩ := AH.N.revLab_law_live_step x.P w hw j
  have e : ∀ {t : ℕ} (u : Word d t) (j : Fin t), j.val = 0 →
      (⟨_,ext (stepHist t u j).2 (u j)⟩ : Σ n, Word d n) = ⟨_,u⟩ := by
    intro t u j hj
    cases t with
    | zero => exact j.elim0
    | succ t =>
      have : j = 0 := Fin.ext hj
      subst j
      simp [ext,Fin.cons_self_tail]
  have hrw : x.P.run w = some st' :=
    (congrArg (fun z : Σ n, Word d n => x.P.run z.2) (e w j hj)).symm.trans hr'
  have he := cur x w x.t le_rfl (st := st') (by rwa [SCB25.wordPref_self])
  simp only [depKey,hr,AH.N.revLab_law_dummyTarget x.P _ hr _ hr',he]

theorem replay_ctx (hw : x.P.live w) (j : Fin x.t) (X : D11.Letters p x) (b : Trial) :
    ctx x w j (D11.replayReports p x w j X) b =
      if b.val < 4 ∨ j.val = 0 then
        some (snap x w _ (time_le x j b) (List.ofFn (X b).2))
      else none := by
  have eq (n : ℕ) (hn : n ≤ x.t) (e : D10.time j b = n) (s : Code d) :
      snap x w _ (time_le x j b) s = snap x w n hn s := by subst n; rfl
  unfold ctx D11.context D11.replayReports
  by_cases h : b.val < 4
  · rw [eq _ j.rev.isLt.le (if_pos h)]
    simp only [if_pos h,if_pos (Or.inl h : b.val < 4 ∨ j.val = 0),snap,
      key x w hw,raw,dif_pos j.rev.isLt,Fin.eta,Fin.rev_rev]
    rw [hist]
  · have hc : j.rev.val + 1 = x.t ↔ j.val = 0 := by rw [Fin.val_rev]; omega
    by_cases hj : j.val = 0
    · rw [eq _ le_rfl (if_neg h)]
      simp only [if_neg h,if_pos (hc.mpr hj),target_last x w hw j hj,Option.map_some,
        Option.getD_some,patch_last x.P w j hj hw,
        if_pos (Or.inr hj : b.val < 4 ∨ j.val = 0),snap,SCB25.wordPref_self,raw,
        dif_neg (lt_irrefl _)]
      rw [key x w hw]
      simp only [show j.rev.val = x.t-1 by rw [Fin.val_rev,hj],
          D6.previous,if_neg (show x.t ≠ 0 by omega)]
    · simp only [if_neg h,if_neg (mt hc.mp hj),if_neg (not_or.mpr ⟨h,hj⟩)]

end Paths

/-! ## Local register values on supported labels (CA1V2-design.md:93) -/

section Local
open D10 (Trial Code)

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : Ω L p x) (Hh : D11.Priorities x m)

def prior (j : Fin x.t) :=
  D11.byKey x w (fun i => Hh (depKey x.P w i)) j

theorem prior_actual (j i : Fin x.t) :
    prior x w Hh j (depKey x.P w i) = Hh (depKey x.P w i) := by
  let f := fun u => depKey x.P w u == depKey x.P w i
  have hh : ((List.finRange x.t).find? f).isSome :=
    List.find?_isSome.mpr ⟨i,by simp,beq_iff_eq.mpr rfl⟩
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hh
  have htest : (depKey x.P w u == depKey x.P w i) = true := List.find?_some (p := f) hu
  have he := beq_iff_eq.mp htest
  change Hh (depKey x.P w (((List.finRange x.t).find? f).getD j)) = _
  rw [hu,Option.getD_some,he]

private theorem shared_key (hw : x.P.live w) (w' : Word d x.t) (hw' : x.P.live w')
    (n : ℕ) (hn : n ≤ x.t) (z : D11.Raw x)
    (hz : z ∈ D11.known x w n) (hz' : z ∈ D11.known x w' n)
    (i : Fin x.t) (he : z.1 = (depKey x.P w' i).1) :
    ∃ u, depKey x.P w u = depKey x.P w' i := by
  obtain ⟨a,ha,ea⟩ := mem_image.mp hz
  obtain ⟨b,hb,eb⟩ := mem_image.mp hz'
  change raw x w a = z at ea
  change raw x w' b = z at eb
  have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
  have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
  rw [key x w' hw'] at he
  have hbi := simple x w' hw' b i.rev.val (hb'.trans hn) i.rev.isLt.le
    ((congrArg Prod.fst eb).trans he)
  subst b
  have ha'' : a < x.t := by
    by_contra h
    have e := congrArg (fun q : D11.Raw x => q.2.2) (ea.trans eb.symm)
    simp only [raw,dif_neg h,dif_pos i.rev.isLt] at e
    contradiction
  refine ⟨(⟨a,ha''⟩ : Fin x.t).rev,?_⟩
  have e := ea.trans eb.symm
  simp only [raw,dif_pos ha'',dif_pos i.rev.isLt,Fin.eta,Fin.rev_rev,
    Prod.mk.injEq,Option.some.injEq] at e
  rw [key x w hw,key x w' hw',Fin.rev_rev]
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

/-- Only the priority keys explicitly present in the observed row can
enter the lookup, including when the row was built from a different path. -/
private theorem designate_eq (hw : x.P.live w) (j : Fin x.t)
    (w' : Word d x.t) (hw' : x.P.live w') (g : D11.Context x) (hg : g.clock ≤ x.t)
    (t : Code d) (hs : D11.seen x g t ⊆ D11.known x w g.clock)
    (r : D11.Record L p x) (hr : D11.matchesReport L p x w' g t r) :
    D11.designate Q L p x w' η Hh r = D11.designate Q L p x w' η (prior x w Hh j) r := by
  let U := D11.required L p x w' r.parts r.neg
  let table (H : D11.Priorities x m) (i : Fin x.t) :=
    let k := depKey x.P w' i
    if k.1 ∈ U then H k else (⟨0,Nat.zero_lt_of_lt (H k).isLt⟩ : Fin m)
  have he : table Hh = table (prior x w Hh j) := by
    funext i
    dsimp only [table]
    split
    · next hi =>
      obtain ⟨_,_,hU,hA,_⟩ := hr
      change (depKey x.P w' i).1 ∈ D11.required L p x w' r.parts r.neg at hi
      rw [← hU] at hi
      obtain ⟨z,hz,he⟩ := mem_image.mp hi
      obtain ⟨u,hu⟩ := shared_key x w hw w' hw' g.clock hg z (hs hz) (hA hz) i he
      rw [← hu,prior_actual]
    · rfl
  have ev : D11.value Q L p x w' η Hh r = D11.value Q L p x w' η (prior x w Hh j) r :=
    congrArg (fun f => MvPolynomial.C (D11.collisionFactor L p x w' η r) *
      (r.parts.map (jet Q L p x w' f η)).prod) he
  unfold D11.designate
  rw [ev]

private theorem lookup_eq (hw : x.P.live w) (j : Fin x.t) (g : D11.Context x)
    (hg : g.clock ≤ x.t) (t : Code d) (hs : D11.seen x g t ⊆ D11.known x w g.clock) :
    D11.lookupRecords Q L p x η Hh g t = D11.lookupRecords Q L p x η (prior x w Hh j) g t := by
  classical
  simp only [D11.lookupRecords]
  split
  · rfl
  · next w' rs he =>
    obtain ⟨v,hv,hvr⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    cases hvr
    have hvl : x.P.live w' := (mem_filter.mp (mem_toList.mp hv)).2
    refine List.flatMap_congr ?_
    intro r hr
    unfold D11.matching at hr
    exact designate_eq Q L p x w η Hh hw j w' hvl g hg t hs r
      (of_decide_eq_true (List.mem_filter.mp hr).2)

private theorem selected_eq (hw : x.P.live w) (j : Fin x.t) (b : Trial)
    (n : ℕ) (hn : n ≤ x.t) (s : Code d) :
    D11.selected Q L p x η Hh (snap x w n hn s) b s =
      D11.selected Q L p x η (prior x w Hh j) (snap x w n hn s) b s := by
  have he : (D11.pieces s).map (D11.menu Q L p x η Hh (snap x w n hn s) b) =
      (D11.pieces s).map (D11.menu Q L p x η (prior x w Hh j) (snap x w n hn s) b) := by
    apply List.map_congr_left
    intro t ht
    unfold D11.menu
    split
    · exact lookup_eq Q L p x w η Hh hw j _ hn t (seen_sub x w hw n hn s t ht)
    · rfl
  unfold D11.selected
  rw [he]

/-- Only the trial being processed can affect the context. -/
theorem ctx_eq (j : Fin x.t) (o o' : D11.Reports x) (b : Trial) (h : o b = o' b) :
    ctx x w j o b = ctx x w j o' b := by
  unfold ctx D11.context
  rw [h]

private theorem empty_trial (g : D11.Context x) (b : Trial) (z : D11.State L p x) :
    D11.trial Q L p x η 1 Hh g b [] z =
      (D11.shift L p x 1 (SC.Phi.trialKind b) g.site 0 z ⟨[],1⟩).toList := by
  simp [D11.trial,D11.selected,D11.hit,firstPiece]

private theorem step_block (hw : x.P.live w) (j : Fin x.t) (T : Draw p x) (X : D11.Letters p x)
    (hX : labStepW x.P (kernel p x) (stepHist x.t w j).2 (w j) T X ≠ 0)
    (zs : D11.Column L p x) (b : Trial) :
    D11.block Q L p x η 1 Hh j.rev.val (depKey x.P w j).2.1 (depKey x.P w j).1
        (w j) X (obs p x w j T) zs b =
      D11.block Q L p x η 1 (prior x w Hh j) j.rev.val (depKey x.P w j).2.1
        (depKey x.P w j).1 (w j) X (D11.replayReports p x w j X) zs b := by
  unfold D11.block
  by_cases he : List.ofFn (X b).2 = []
  · by_cases h : b.val < 4
    · simp only [he,D11.context,if_pos h,D11.advance,empty_trial]
    · by_cases hj : j.rev.val + 1 = x.t
      · cases hd : dummyTarget x.P (depKey x.P w j).2.1 (depKey x.P w j).1 (w j) <;>
          simp only [he,D11.context,if_neg h,if_pos hj,hd,Option.map_none,Option.map_some,
            D11.advance,empty_trial]
      · simp only [D11.context,if_neg h,if_neg hj]
  · have hc := ctx_eq x w j _ _ b (report_eq p x w hw j T X hX b he)
    have hr := replay_ctx p x w hw j X b
    unfold ctx at hc hr
    rw [hc,hr]
    by_cases ha : b.val < 4 ∨ j.val = 0
    · simp only [if_pos ha,D11.advance,D11.trial,selected_eq Q L p x w η Hh hw j b]
    · simp only [if_neg ha]

theorem local_step (hw : x.P.live w) (j : Fin x.t) (T : Draw p x) (X : D11.Letters p x)
    (hX : labStepW x.P (kernel p x) (stepHist x.t w j).2 (w j) T X ≠ 0)
    (z : D11.State L p x) :
    D11.localStep Q L p x η 1 Hh j.rev.val (depKey x.P w j).2.1 (depKey x.P w j).1
      (w j) X (obs p x w j T) z =
      D11.replay Q L p x w η (fun i => Hh (depKey x.P w i)) j X z := by
  unfold D11.replay D11.localStep
  rw [show D11.block Q L p x η 1 Hh j.rev.val (depKey x.P w j).2.1 (depKey x.P w j).1
        (w j) X (obs p x w j T) =
      D11.block Q L p x η 1 (prior x w Hh j) j.rev.val (depKey x.P w j).2.1
        (depKey x.P w j).1 (w j) X (D11.replayReports p x w j X) from
      funext fun zs => funext (step_block Q L p x w η Hh hw j T X hX zs)]
  rfl

end Local

/-! ## From issued pieces to the disjunction of eight local trials (CA1V2-design.md:93) -/

section Hits
open D10 (Trial Code)

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : Ω L p x) (ρ : Fin x.t → Fin m)

private theorem first_mem (s : Code d) : firstPiece s ∈ D11.pieces s := by
  let f := fun a : Fin (d+2) => a == Fin.last (d+1)
  suffices ∃ rest, s.splitOnP f = s.takeWhile (fun a => !(f a)) :: rest by
    obtain ⟨r,hr⟩ := this
    change s.takeWhile (fun a => !(f a)) ∈ s.splitOnP f
    rw [hr]
    exact List.mem_cons_self
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons a s ih =>
    obtain ⟨r,hr⟩ := ih
    rw [List.splitOnP_cons_eq_if_modifyHead,List.takeWhile_cons]
    cases he : f a <;> simp [hr]

def issued : Prop :=
  ∀ j b t, succ L p x w ρ η j b t ↔
    ∃ i ∈ requests L p x w ρ η,
      (if i.trial.val < 4 then trace x w j.rev.val = some i.site
       else j.val = 0 ∧ trace x w x.t = some i.site) ∧ i.trial = b ∧ i.code = t

private theorem trial_site (hw : x.P.live w) (j i : Fin x.t) (b : Trial)
    (hi : b.val < 4 ∨ i.val = 0)
    (he : if b.val < 4 then trace x w j.rev.val = some (D6.vertex x w (D10.time i b))
          else j.val = 0 ∧ trace x w x.t = some (D6.vertex x w (D10.time i b))) :
    i = j := by
  by_cases hb : b.val < 4
  · rw [if_pos hb,D10.time,if_pos hb,arrival x w hw _ j.rev.isLt.le] at he
    have h := simple x w hw _ _ j.rev.isLt.le i.rev.isLt.le (Option.some.inj he)
    exact Fin.rev_injective (Fin.ext h.symm)
  · rw [if_neg hb] at he
    exact Fin.ext ((hi.resolve_left hb).trans he.1.symm)

private theorem attempt_fields (v : D10.View x.V d) (i : Request x.V d)
    (h : D10.attempt L p x v (D10.observe L p x η) = some i) :
    i.site = v.site ∧ i.trial = v.trial ∧ i.code = v.code := by
  simp only [D10.attempt,Option.ite_none_right_eq_some,Option.map_eq_some_iff] at h
  obtain ⟨_,r,_,rfl⟩ := h
  exact ⟨rfl,rfl,rfl⟩

theorem success_iff (hw : x.P.live w) (hi : issued L p x w η ρ)
    (j : Fin x.t) (b : Trial) (s : Code d) (hs : s.length ≤ cutL p.CQ x.n x.s)
    (t : Code d) (ht : t ∈ D11.pieces s) :
    succ L p x w ρ η j b t ↔ (b.val < 4 ∨ j.val = 0) ∧
      D11.success L p x η (snap x w _ (time_le x j b) s) b t = true := by
  rw [hi,D11.success,view_eq x w hw j b _ s t ht]
  constructor
  · rintro ⟨i,hm,he,rfl,rfl⟩
    obtain ⟨⟨j',b',X⟩,_,hy⟩ := List.mem_filterMap.mp hm
    simp only [D10.issue,Option.ite_none_right_eq_some] at hy
    obtain ⟨⟨ha,_⟩,hy⟩ := hy
    obtain ⟨hu,hb,ht'⟩ := attempt_fields L p x η _ _ hy
    change i.site = D6.vertex x w (D10.time j' b') at hu
    change i.trial = b' at hb
    change i.code = List.ofFn X.2 at ht'
    rw [hb,hu] at he
    have ej := trial_site x w hw j j' b' ha he
    subst j'
    rw [hb,ht']
    exact ⟨ha,Option.isSome_iff_exists.mpr ⟨_,hy⟩⟩
  · rintro ⟨ha,h⟩
    obtain ⟨i,hy⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hu,hb,hc⟩ := attempt_fields L p x η _ _ hy
    change i.site = D6.vertex x w (D10.time j b) at hu
    change i.trial = b at hb
    change i.code = t at hc
    refine ⟨i,?_,?_,hb,hc⟩
    · have hlen := (piece_le x x.P.root ht).1.trans hs
      let y : Idx p x := (j,b,⟨⟨t.length,Nat.lt_succ_of_le hlen⟩,t.get⟩)
      refine List.mem_filterMap.mpr ⟨y,mem_toList.mpr (mem_univ _),?_⟩
      change (if (b.val < 4 ∨ j.val = 0) ∧ trace x w (D10.time j b) =
          some (D10.view x w j b (List.ofFn t.get)).site then
        D10.attempt L p x (D10.view x w j b (List.ofFn t.get)) (D10.observe L p x η)
          else none) = _
      rw [List.ofFn_get,if_pos ⟨ha,arrival x w hw _ (time_le x j b)⟩]
      exact hy
    · rw [hb,hu]
      by_cases h : b.val < 4
      · rw [if_pos h,D10.time,if_pos h]
        exact arrival x w hw _ j.rev.isLt.le
      · rw [if_neg h,D10.time,if_neg h]
        exact ⟨ha.resolve_left h,arrival x w hw _ le_rfl⟩

private theorem trial_iff (hw : x.P.live w) (hi : issued L p x w η ρ) (j : Fin x.t)
    (T : Draw p x) (X : D11.Letters p x)
    (hX : labStepW x.P (kernel p x) (stepHist x.t w j).2 (w j) T X ≠ 0) (b : Trial) :
    (match ctx x w j (obs p x w j T) b with
    | none => false
    | some g => D11.hit L p x η g b (List.ofFn (X b).2)) = true ↔
    (kit Q L p x).trial w ρ η j b (X b) := by
  let s := List.ofFn (X b).2
  change _ ↔ firstPiece s ≠ [] ∧ succ L p x w ρ η j b (firstPiece s) ∧
    ∀ t ∈ D11.pieces s, t ≠ [] → succ L p x w ρ η j b t
  by_cases hs : List.ofFn (X b).2 = []
  · cases ctx x w j (obs p x w j T) b <;> simp [s,hs,D11.hit,firstPiece]
  have hlen : s.length ≤ cutL p.CQ x.n x.s := by
    dsimp [s]
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ (X b).1.isLt
  have he := success_iff L p x w η ρ hw hi j b s hlen
  rw [he _ (first_mem s)]
  have eq := ctx_eq x w j _ _ b (report_eq p x w hw j T X hX b hs)
  rw [eq,replay_ctx p x w hw j X b]
  by_cases ha : b.val < 4 ∨ j.val = 0
  · rw [if_pos ha]
    simp only [D11.hit,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
      List.all_eq_true,Bool.or_eq_true,List.isEmpty_iff]
    constructor
    · rintro ⟨⟨hn,hf⟩,hp⟩
      exact ⟨hn,⟨ha,hf⟩,fun t ht hne => (he t ht).mpr ⟨ha,(hp t ht).resolve_left hne⟩⟩
    · rintro ⟨hn,⟨_,hf⟩,hp⟩
      refine ⟨⟨hn,hf⟩,fun t ht => or_iff_not_imp_left.mpr fun hne => ?_⟩
      exact ((he t ht).mp (hp t ht hne)).2
  · simp [ha]

theorem hit_iff (hw : x.P.live w) (hi : issued L p x w η ρ)
    (Hh : D11.Priorities x m) (h : D12.Hd L p x) (j : Fin x.t)
    (T : Draw p x) (X : D11.Letters p x)
    (hX : labStepW x.P (kernel p x) (stepHist x.t w j).2 (w j) T X ≠ 0) :
    labStepHit x.P (mark L p x η Hh h) (stepHist x.t w j).2 (w j) T X = true ↔
      ∃ i, (kit Q L p x).trial w ρ η j i (X i) := by
  obtain ⟨st,_,hr,_⟩ := AH.N.revLab_law_live_step x.P w hw j
  simp only [labStepHit,hr,mark,D11.localHit,List.any_eq_true,List.mem_finRange,true_and]
  apply exists_congr
  intro b
  have he := trial_iff Q L p x w η ρ hw hi j T X hX b
  simp only [ctx,depKey,hr,obs] at he
  rw [← show (stepHist x.t w j).1 = j.rev.val from stepHist_fst _ _ _] at he
  exact he

end Hits

/-! ## Attenuation and the sparse column product (packets.md:27–29) -/

section Grade
open SC.Phi
open D11 (State Column)

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (η : Ω L p x) (α : ℂ) (Hh : D11.Priorities x m)

def weighted (a : State L p x → ℂ) (r : State L p x × RPol) : State L p x × RPol :=
  (r.1, MvPolynomial.C (a r.1) * r.2)

def damp (z : State L p x) : ℂ := α ^ z.1.val

private theorem shift_eq (β : ℂ) (a : State L p x → ℂ)
    (ha : ∀ z z' : State L p x, ∀ q : ℕ, z'.1.val = z.1.val + q →
      a z * α^q = a z' * β^q)
    (k : ReqKind) (v : x.V) (q : ℕ) (z : State L p x) (b : D11.Act L p x) (c : RPol) :
    (D11.shift L p x α k v q z b).map (fun r => (r.1,MvPolynomial.C (a z) * c * r.2)) =
      (D11.shift L p x β k v q z b).map (fun r => (r.1,MvPolynomial.C (a r.1) * (c * r.2))) := by
  unfold D11.shift
  split
  · next h =>
    cases hact : D11.applyAction L p x k v b z.2 with
    | none => rfl
    | some r =>
      let z' : State L p x := (⟨z.1.val+q,Nat.lt_succ_of_le h⟩,r.1)
      have he : a z * ((p.B : ℂ)*α)^q = a z' * ((p.B : ℂ)*β)^q := by
        rw [mul_pow,mul_pow,mul_left_comm,ha z z' q rfl,mul_left_comm]
      change some (z',MvPolynomial.C (a z) * c * (MvPolynomial.C (((p.B : ℂ)*α)^q) * r.2)) =
        some (z',MvPolynomial.C (a z') * (c * (MvPolynomial.C (((p.B : ℂ)*β)^q) * r.2)))
      have hh := congrArg (MvPolynomial.C (σ := Fin 6)) he
      rw [map_mul,map_mul] at hh
      congr 2
      linear_combination (c*r.2) * hh
  · rfl

private theorem block_eq (β : ℂ) (a : State L p x → ℂ)
    (ha : ∀ z z' : State L p x, ∀ q : ℕ, z'.1.val = z.1.val + q →
      a z * α^q = a z' * β^q)
    (n : ℕ) (pre : Option x.V) (v : x.V) (ℓ : Letter d) (X : D11.Letters p x)
    (o : D11.Reports x) (zs : Column L p x) (b : D10.Trial) :
    D11.block Q L p x η α Hh n pre v ℓ X o (zs.map (weighted L p x a)) b =
      (D11.block Q L p x η β Hh n pre v ℓ X o zs b).map (weighted L p x a) := by
  unfold D11.block
  split
  · rfl
  · next g =>
    simp only [D11.advance,List.flatMap_map,List.map_flatMap]
    apply congrArg (fun f => zs.flatMap f)
    funext z
    simp only [List.map_map,Function.comp_def,weighted]
    simp only [D11.trial,List.map_append,List.map_filterMap,← Option.toList_map]
    simp only [shift_eq L p x α β a ha]

private theorem local_eq (β : ℂ) (a : State L p x → ℂ)
    (ha : ∀ z z' : State L p x, ∀ q : ℕ, z'.1.val = z.1.val + q →
      a z * α^q = a z' * β^q)
    (n : ℕ) (pre : Option x.V) (v : x.V) (ℓ : Letter d) (X : D11.Letters p x)
    (o : D11.Reports x) (z : State L p x) :
    ((List.finRange (4+4)).foldl (D11.block Q L p x η α Hh n pre v ℓ X o)
      [(z,MvPolynomial.C (a z))]).map (fun r => (r.1,AH.setE1 r.2)) =
    (D11.localStep Q L p x η β Hh n pre v ℓ X o z).map (weighted L p x a) := by
  have hh := List.foldl_hom (fun zs : Column L p x => zs.map (weighted L p x a))
    (init := [(z,1)]) (l := List.finRange (4+4)) (block_eq Q L p x η α Hh β a ha n pre v ℓ X o)
  simp only [List.map_cons,List.map_nil,weighted,mul_one] at hh
  rw [hh]
  simp only [D11.localStep,List.map_map,Function.comp_def,weighted,map_mul,AH.N.rd5i_setE1_C]

theorem damp_local (n : ℕ) (pre : Option x.V) (v : x.V) (ℓ : Letter d)
    (X : D11.Letters p x) (o : D11.Reports x) (z : State L p x) :
    (D11.localStep Q L p x η α Hh n pre v ℓ X o z).map
        (weighted L p x (fun _ => damp L p x α z)) =
      (D11.localStep Q L p x η 1 Hh n pre v ℓ X o z).map
        (weighted L p x (damp L p x α)) := by
  rw [← local_eq Q L p x η α Hh α _ (by intros; rfl),
      ← local_eq Q L p x η α Hh 1 _ (by
        intro z z' q he
        simp only [damp,he,pow_add,one_pow,mul_one])]

variable (y : Fin 6 → ℂ)

def unitVec (z : State L p x) : D12.Register L p x :=
  EuclideanSpace.single z 1

def scaled (z : State L p x) : D12.Register L p x :=
  damp L p x α z • unitVec L p x z

theorem vector_damp (n : ℕ) (pre : Option x.V) (v : x.V) (ℓ : Letter d)
    (X : D11.Letters p x) (o : D11.Reports x) (z : State L p x) :
    D12.matrix y (D11.localStep Q L p x η α Hh n pre v ℓ X o) (scaled L p x α z) =
      ((D11.localStep Q L p x η 1 Hh n pre v ℓ X o z).map fun r =>
        MvPolynomial.aeval y r.2 • scaled L p x α r.1).sum := by
  have he := congrArg (D12.vector y) (damp_local Q L p x η α Hh n pre v ℓ X o z)
  simp only [D12.vector,List.map_map,Function.comp_def,weighted,map_mul,
    MvPolynomial.aeval_C,Algebra.algebraMap_self_apply] at he
  unfold scaled unitVec
  rw [map_smul,D12.matrix_single,D12.vector,List.smul_sum,List.map_map]
  simp only [Function.comp_def,smul_smul]
  rw [he]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [mul_comm]

def exitVec := D12.restore (depth L p x) (L.atten p.B) (D11.blank L p x)

theorem exit_scaled (ha : 0 < L.atten p.B) (z : State L p x) :
    inner ℂ (exitVec L p x) (scaled L p x (L.atten p.B) z) =
      if z.2 = D11.blank L p x then 1 else 0 := by
  classical
  have hne : (L.atten p.B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold exitVec D12.restore scaled damp unitVec
  rw [sum_inner,Finset.sum_eq_single z.1]
  · by_cases hb : z.2 = D11.blank L p x
    · simp [inner_smul_left,inner_smul_right,EuclideanSpace.inner_single_left,
        Prod.ext_iff,hb,inv_pow,hne]
    · simp [inner_smul_left,inner_smul_right,EuclideanSpace.inner_single_left,
        Prod.ext_iff,hb,Ne.symm hb]
  · intro g _ hg
    simp [inner_smul_left,inner_smul_right,EuclideanSpace.inner_single_left,
      Prod.ext_iff,hg]
  · simp

abbrev TapeList := List (Tape × RPol)

variable (w : Word d x.t) (ρ : Fin x.t → Fin m) (X : Labels d x.t (cutL p.CQ x.n x.s))

def push (ts : TapeList) (j : Fin x.t) : TapeList :=
  ts.flatMap fun s => (updates Q L p x w ρ η j (X j) s.1).map fun b => (b.1,s.2*b.2)

def readV (ts : TapeList) : D12.Register L p x :=
  (ts.map fun r => MvPolynomial.aeval y r.2 •
    ((D11.decode L p x r.1).map (scaled L p x (L.atten p.B))).getD 0).sum

def readC (ts : TapeList) : ℂ :=
  MvPolynomial.aeval y ((ts.filter fun r => r.1.isEmpty).map Prod.snd).sum

def columnV (zs : Column L p x) : D12.Register L p x :=
  (zs.map fun r => MvPolynomial.aeval y r.2 • scaled L p x (L.atten p.B) r.1).sum

theorem readV_project (j : Fin x.t) (hj : j.val ≠ 0) (c : RPol) (zs : Column L p x) :
    readV L p x y (zs.map fun r => (D11.project L p x j r.1,c*r.2)) =
      MvPolynomial.aeval y c • columnV L p x y zs := by
  induction zs with
  | nil => simp [readV,columnV]
  | cons z zs ih =>
    simp only [readV,columnV,List.map_cons,List.sum_cons,smul_add,
      D11.project,hj,false_and,if_false,D11.decode_encode,Option.map_some,
      Option.getD_some,map_mul,mul_smul] at ih ⊢
    rw [ih]

theorem readC_project (ha : 0 < L.atten p.B) (j : Fin x.t) (hj : j.val = 0) (c : RPol)
    (zs : Column L p x) :
    readC y (zs.map fun r => (D11.project L p x j r.1,c*r.2)) =
      inner ℂ (exitVec L p x) (MvPolynomial.aeval y c • columnV L p x y zs) := by
  induction zs with
  | nil => simp [readC,columnV]
  | cons z zs ih =>
    simp only [readC,columnV,List.map_cons,List.sum_cons,smul_add,inner_add_right] at ih ⊢
    rw [List.filter_cons,inner_smul_right,inner_smul_right,exit_scaled L p x ha]
    by_cases hb : z.1.2 = D11.blank L p x
    · have h := (D11.project_empty L p x j hj z.1).mpr hb
      simp only [h,List.isEmpty_nil,if_true,List.map_cons,List.sum_cons,map_add,map_mul,
        hb,mul_one,ih]
    · have h := mt (D11.project_empty L p x j hj z.1).mp hb
      simp only [List.isEmpty_iff,h,if_false,hb,mul_zero,zero_add,ih]

abbrev Endo := D12.Register L p x →L[ℂ] D12.Register L p x

def Implements (M : Fin x.t → Endo L p x) : Prop :=
  ∀ (j : Fin x.t) (z : State L p x),
    M j (scaled L p x (L.atten p.B) z) =
      columnV L p x y (D11.replay Q L p x w η ρ j (X j) z)

private theorem readV_push (M : Fin x.t → Endo L p x) (hm : Implements Q L p x η y w ρ X M)
    (j : Fin x.t) (hj : j.val ≠ 0) (ts : TapeList) :
    readV L p x y (push Q L p x η w ρ X ts j) = M j (readV L p x y ts) := by
  induction ts with
  | nil => simp [readV,push]
  | cons z ts ih =>
    have happ (l r : TapeList) : readV L p x y (l ++ r) = readV L p x y l + readV L p x y r := by
      simp [readV]
    rw [push,List.flatMap_cons,happ]
    change _ + readV L p x y (push Q L p x η w ρ X ts j) = _
    rw [ih,show readV L p x y (z::ts) = _ + readV L p x y ts from List.sum_cons, map_add]
    congr 1
    unfold updates
    cases hz : D11.decode L p x z.1 with
    | none => simp [readV,hz]
    | some a =>
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.map_map,Function.comp_def,hz,Option.map_some,Option.getD_some]
      rw [readV_project L p x y j hj,map_smul,hm]

private theorem readC_push (ha : 0 < L.atten p.B)
    (M : Fin x.t → Endo L p x) (hm : Implements Q L p x η y w ρ X M)
    (j : Fin x.t) (hj : j.val = 0) (ts : TapeList) :
    readC y (push Q L p x η w ρ X ts j) =
      inner ℂ (exitVec L p x) (M j (readV L p x y ts)) := by
  induction ts with
  | nil => simp [readC,push,readV]
  | cons z ts ih =>
    have happ (l r : TapeList) : readC y (l ++ r) = readC y l + readC y r := by
      simp [readC]
    rw [push,List.flatMap_cons,happ]
    change _ + readC y (push Q L p x η w ρ X ts j) = _
    rw [ih,show readV L p x y (z::ts) = _ + readV L p x y ts from List.sum_cons, map_add,
      inner_add_right]
    congr 1
    unfold updates
    cases hz : D11.decode L p x z.1 with
    | none => simp [readC,hz]
    | some a =>
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.map_map,Function.comp_def,hz,Option.map_some,Option.getD_some]
      rw [readC_project L p x y ha j hj,map_smul,hm]

private theorem tail_val (M : Fin x.t → Endo L p x) (hm : Implements Q L p x η y w ρ X M)
    (js : List (Fin x.t)) (hjs : ∀ j ∈ js, j.val ≠ 0) (ts : TapeList) :
    readV L p x y (js.foldr (fun j zs => push Q L p x η w ρ X zs j) ts) =
      (js.map M).prod (readV L p x y ts) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.foldr_cons,readV_push Q L p x η y w ρ X M hm j (hjs j List.mem_cons_self),
      ih (fun i hi => hjs i (List.mem_cons_of_mem _ hi)),List.map_cons,List.prod_cons]
    rfl

private theorem zero_first {t : ℕ} (ht : 1 ≤ t) :
    ∃ j js, List.finRange t = j :: js ∧ j.val = 0 ∧ ∀ k ∈ js, k.val ≠ 0 := by
  cases t with
  | zero => omega
  | succ n =>
    refine ⟨0,_,List.finRange_succ,rfl,?_⟩
    intro k hk
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hk
    exact Nat.succ_ne_zero _

theorem register_product (ht : 1 ≤ x.t) (ha : 0 < L.atten p.B)
    (M : Fin x.t → Endo L p x) (hm : Implements Q L p x η y w ρ X M) :
    inner ℂ (exitVec L p x) ((List.ofFn M).prod (D12.initial L p x)) =
      readC y ((List.finRange x.t).reverse.foldl (push Q L p x η w ρ X) [([],1)]) := by
  obtain ⟨j,js,hjs,hj,hrest⟩ := zero_first ht
  have hinit : readV L p x y [([],1)] = D12.initial L p x := by
    simp [readV,D11.decode,scaled,damp,D11.start,unitVec,D12.initial]
  rw [List.ofFn_eq_map,hjs,List.foldl_reverse,List.foldr_cons,
    readC_push Q L p x η y w ρ X ha M hm j hj,
    tail_val Q L p x η y w ρ X M hm js hrest, hinit,List.map_cons,List.prod_cons]
  rfl

end Grade

/-! ## The direct sum and its scalar readout (CA1V2A-design.md:131–133) -/

section Blocks

private theorem block_product {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (W a : ℂ) (b : F) {t : ℕ} (ht : 1 ≤ t) (M : Fin t → F →L[ℂ] F) :
    (List.ofFn fun j => D12.block W j.rev.val (M j)).prod (WithLp.toLp 2 (a,b)) =
      WithLp.toLp 2 (((1-W)/3)*a,(W/2) • ((List.ofFn M).prod b)) := by
  cases t with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [List.ofFn_succ,D12.block,D12.diagonal_apply]
    | succ n ih =>
      rw [List.ofFn_succ,List.prod_cons,mul_apply_eq_comp]
      conv => rhs; rw [List.ofFn_succ,List.prod_cons,mul_apply_eq_comp]
      simp only [Fin.rev_succ,Fin.val_castSucc,Fin.rev_zero,Fin.val_last]
      rw [ih (Nat.succ_pos _) (fun j => M j.succ)]
      simp [D12.block,D12.diagonal_apply,map_smul]

private theorem wrapper (W S P : ℂ) (hs : S ≠ 0) :
    5*S * ((1-W)/3 * D12.left * (D12.left/S) +
      W/2 * (D12.right * (D12.right * (S⁻¹ * (1+P))))) = 1+P*W := by
  have hl : D12.left ^ 2 = (3/5 : ℂ) := by
    rw [D12.left,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hr : D12.right ^ 2 = (2/5 : ℂ) := by
    rw [D12.right,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  field_simp
  ring_nf
  rw [hl,hr]
  ring

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

theorem sum_readout (ht : 1 ≤ x.t) (M : Fin x.t → D12.Register L p x →L[ℂ] D12.Register L p x)
    (W P : ℂ) (he : inner ℂ (D12.restore (depth L p x) (L.atten p.B) (D11.blank L p x))
      ((List.ofFn M).prod (D12.initial L p x)) = 1 + P) :
    (scale L p x : ℂ) * inner ℂ (v L p x)
      ((List.ofFn fun j => D12.block W j.rev.val (M j)).prod (u L p x)) = 1 + P * W := by
  have hs : (D12.S₀ L p x : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold D12.S₀ D12.budget
    positivity
  rw [u,block_product W _ _ ht M,v,WithLp.prod_inner_apply]
  simp only [scale,Complex.ofReal_mul,Complex.ofReal_ofNat,RCLike.inner_apply,
    D12.terminal,map_smul,inner_smul_left,inner_smul_right,map_div₀,map_inv₀,
    D12.left,D12.right,Complex.conj_ofReal,he]
  exact wrapper W _ P hs

end Blocks

/-! ## The labelled path product -/

variable {d m : ℕ}

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (η : Ω L p x) (Hh : D11.Priorities x m) (h : D12.Hd L p x) (y : Fin 6 → ℂ)
    (w : Word d x.t) (D : Fin x.t → Draw p x) (X : Labels d x.t (cutL p.CQ x.n x.s))

def mats (j : Fin x.t) : Endo L p x :=
  D12.transition Q L p x η Hh y j.rev.val (depKey x.P w j).2.1 (depKey x.P w j).1
    (w j) (X j) (x.P.report (stepHist x.t w j).2 (D j))

private theorem implements (hw : x.P.live w)
    (hX : ∀ j, labStepW x.P (kernel p x) (stepHist x.t w j).2 (w j) (D j) (X j) ≠ 0) :
    Implements Q L p x η y w (fun j => Hh (depKey x.P w j)) X (mats Q L p x η Hh y w D X) := by
  intro j z
  unfold mats D12.transition
  rw [vector_damp]
  have he := local_step Q L p x w η Hh hw j (D j) (X j) (hX j) z
  unfold obs at he
  rw [he]
  rfl

theorem joint (hw : x.P.live w) :
    labJointProd x.P (op Q L p x η Hh h y) x.t w D X =
      (List.ofFn fun j => D12.block (D12.W₀ L p x h) j.rev.val
        (mats Q L p x η Hh y w D X j)).prod := by
  unfold labJointProd
  congr 1
  apply congrArg List.ofFn
  funext j
  obtain ⟨st,_,hr,_⟩ := AH.N.revLab_law_live_step x.P w hw j
  simp only [labStepMat,hr,op,mats,depKey]
  rw [show j.rev.val = (stepHist x.t w j).1 from (stepHist_fst _ _ _).symm]

theorem evaluate (hw : x.P.live w) (ht : 1 ≤ x.t) (ha : 0 < L.atten p.B)
    (hm : Implements Q L p x η y w (fun j => Hh (depKey x.P w j)) X (mats Q L p x η Hh y w D X))
    (he : 1 + delta Q L p x w (fun j => Hh (depKey x.P w j)) η X =
      ((((List.finRange x.t).reverse.foldl
        (push Q L p x η w (fun j => Hh (depKey x.P w j)) X) [([],1)]).filter
        fun r => r.1.isEmpty).map Prod.snd).sum) :
    (scale L p x : ℂ) * inner ℂ (v L p x)
      (labJointProd x.P (op Q L p x η Hh h y) x.t w D X (u L p x)) =
    MvPolynomial.aeval y (1 + delta Q L p x w (fun j => Hh (depKey x.P w j)) η X *
      MvPolynomial.C (D12.W₀ L p x h)) := by
  rw [joint Q L p x η Hh h y w D X hw,map_add,map_one,map_mul,MvPolynomial.aeval_C,
    Algebra.algebraMap_self_apply]
  apply sum_readout L p x ht
  have hp := congrArg (MvPolynomial.aeval y) he
  rw [map_add,map_one] at hp
  exact (register_product Q L p x η y w _ X ht ha _ hm).trans hp.symm

end P24

open P24
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h

attribute [local irreducible] D0.attenuation D0.variation D0.tube

/-- The identity holds for each supported label, before averaging the path
or the environment. The hit counter uses the same labels. -/
theorem realQ_proof (hx : OK (L₀).K ε p x) :
    FieldRealQ (kit Q L₀ p x).model (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re := by
  classical
  intro η Hh h' y _ w hw D _ X hX
  constructor
  · have ht : 1 ≤ x.t := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
      exact ht
    exact evaluate Q L₀ p x η Hh h' y w D X hw ht (D0.attenuation_bounds hd ε h p.B).1
      (implements Q L₀ p x η Hh y w D X hw hX)
      (product_proof hd Q ε h p x hx w hw (fun j => Hh (depKey x.P w j)) η X)
  · have hi : issued L₀ p x w η (fun j => Hh (depKey x.P w j)) :=
      (issue_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw) (fun j => Hh (depKey x.P w j)) η).2
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact hit_iff Q L₀ p x w η _ hw hi Hh h' j (D j) (X j) (hX j)

end CritFPTAS.CA1V2J
end
