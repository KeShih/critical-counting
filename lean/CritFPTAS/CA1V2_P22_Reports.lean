import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P17
import CritFPTAS.CA1V2_P18
import CritFPTAS.CA1V2_P22_Trace
import CritFPTAS.ahm2bN_revLab_law

/-!
# CA-1 v2, P22. Positive reports in the selected menus

Use the real or the patched terminal report to identify the issuing
word's dictionary row. The prefix and report calculations adapt P24's
path lemmas to the unpriced frame. No assumption is made about the
position of this row in the dictionary.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.Reports
open AH CA2 ReadoutAsm Finset
set_option maxHeartbeats 580000
set_option maxRecDepth 4096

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


theorem frame_report (hw : x.P.live w) (j : Fin x.t) (b : Trial)
    {v : x.V} {G : Label p x → D11.Context x} (hf : frame p x w j b = some (v,G))
    (a : Label p x) :
    (b.val < 4 ∨ j.val = 0) ∧ G a = snap x w _ (time_le x j b) (List.ofFn a.2) := by
  have h := replay_ctx p x w hw j (fun _ => a) b
  have hc : ctx x w j (D11.replayReports p x w j (fun _ => a)) b =
      (frame p x w j b).map (fun t => t.2 a) := by
    simp only [ctx,D11.context,frame]
    split
    · rfl
    · split
      · cases AH.dummyTarget x.P (depKey x.P w j).2.1 (depKey x.P w j).1 (w j) <;> rfl
      · rfl
  rw [hc,hf,Option.map_some] at h
  split at h
  · exact ⟨by assumption,Option.some.inj h⟩
  · contradiction

/-- Actual raw labels visible on one piece, including the current
arrival. Membership of a previous label implies a time in the prefix. -/
theorem seen_eq (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t)
    (s t : Code d) (ht : t ∈ D11.pieces s) :
    D11.seen x (snap x w n hn s) t =
      (D11.known x w n).filter fun a => a.1 ∈ D10.asks x (D6.vertex x w n) t := by
  have h := proj_seen x w id hw n hn s t ht
  simp only [Option.map_id_fun,id_eq] at h
  exact h

theorem matching_self (L : Plan d) (hw : x.P.live w)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ D11.pieces s)
    (r : D11.Record L p x) (hr : r ∈ D11.records L p x w)
    (hc : D11.recordCode L p x w r = some t)
    (hi : D11.issuer x w (D11.required L p x w r.parts r.neg) = n)
    (ha : D10.asks x (D6.vertex x w n) t = D11.required L p x w r.parts r.neg)
    (hp : D11.required L p x w r.parts r.neg ⊆ D11.path x w) :
    r ∈ D11.matching L p x w (snap x w n hn s) t := by
  classical
  refine List.mem_filter.mpr ⟨hr,decide_eq_true ?_⟩
  refine ⟨hi,rfl,?_,seen_sub x w hw n hn s t ht,hc⟩
  rw [seen_eq x w hw n hn s t ht,ha]
  ext v
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hu).2
  · intro hv
    obtain ⟨i,hj,rfl⟩ := mem_image.mp (hp hv)
    have hh := Finset.le_sup (f := D11.atSite x w) hv
    rw [show (D11.required L p x w r.parts r.neg).sup (D11.atSite x w) = n from hi,
      show D11.atSite x w (D6.vertex x w i) = i from
        atSite_vertex x w hw ⟨i,mem_range.mp hj⟩] at hh
    exact mem_image.mpr ⟨raw x w i,mem_filter.mpr ⟨mem_image.mpr
      ⟨i,mem_range.mpr (Nat.lt_succ_of_le hh),rfl⟩,hv⟩,rfl⟩

end Paths

section Paid
open D10 (Trial Code)
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)

theorem selected_request (hx : OK (L₀).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L₀ p x) (j : Fin x.t) (b : Trial)
    {v : x.V} {G : Label p x → D11.Context x} (hf : frame p x w j b = some (v,G))
    (a : Label p x)
    (e : Trace.Step L₀ p x)
    (he : e ∈ Trace.select Q L₀ p x u (D11.byKey x w ρ j) (G a) b (List.ofFn a.2))
    (t : Code d) (ht : t ∈ D11.pieces (List.ofFn a.2)) :
    ∃ i ∈ requests L₀ p x w ρ (Trace.Base.fixed u), AtTrial D₀ w j i ∧
      i.trial = b ∧ i.code = t ∧ i.charge = t.length ∧
      i.site ∈ i.required ∧ i.required ⊆ i.support ∧ 1 ≤ i.charge ∧
      i.support.card ≤ (L₀).site * i.charge ∧
      route L₀ p x w ρ (Trace.Base.fixed u) i ∈ recipients L₀ p x w (Trace.Base.fixed u) ∧
      (route L₀ p x w ρ (Trace.Base.fixed u) i).radius ≤ (L₀).stepRadius * i.charge := by
  classical
  have hrun := (SC.KID.bare_path_simple x.P w).1 hw
  obtain ⟨hb,hg⟩ := frame_report p x w hw j b hf a
  simp only [Trace.select] at he
  split at he
  · next hc =>
    have hne : t ≠ [] := fun ht' => hc.2.1.2.1 (ht' ▸ ht)
    have ht' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc.1).2 t ht
    have h0 : t.isEmpty = false := by cases t with
      | nil => exact (hne rfl).elim
      | cons => rfl
    rw [h0,Bool.false_or,hg,D11.success,view_eq x w hw j b _ _ t ht,
      Option.isSome_iff_exists] at ht'
    obtain ⟨i,hi⟩ := ht'
    obtain ⟨r,_,hr⟩ : ∃ r, r ∈ D10.tests L₀ p x (D10.view x w j b t)
        (D10.observe L₀ p x (Trace.Base.fixed u)) ∧
        D10.piece L₀ p x (D10.view x w j b t) r = i := by
      have h' := hi
      simp only [D10.attempt,Option.ite_none_right_eq_some,Option.map_eq_some_iff] at h'
      obtain ⟨_,r,hr,hi⟩ := h'
      exact ⟨r,mem_toList.mp (List.mem_of_mem_head? hr),hi⟩
    subst i
    let i := D10.piece L₀ p x (D10.view x w j b t) r
    have hlen : t.length ≤ cutL p.CQ x.n x.s := by
      have h' := (piece_le x x.P.root ht).1
      rw [List.length_ofFn] at h'
      exact h'.trans (Nat.le_of_lt_succ a.1.isLt)
    have hm : i ∈ requests L₀ p x w ρ (Trace.Base.fixed u) := by
      let y : Idx p x := (j,b,⟨⟨t.length,Nat.lt_succ_of_le hlen⟩,t.get⟩)
      refine List.mem_filterMap.mpr ⟨y,mem_toList.mpr (mem_univ _),?_⟩
      change (if (b.val < 4 ∨ j.val = 0) ∧ trace x w (D10.time j b) =
          some (D10.view x w j b (List.ofFn t.get)).site then
        D10.attempt L₀ p x (D10.view x w j b (List.ofFn t.get))
          (D10.observe L₀ p x (Trace.Base.fixed u)) else none) = _
      rw [List.ofFn_get,if_pos ⟨hb,arrival x w hw _ (time_le x j b)⟩]
      exact hi
    have hissue := issue_proof hd Q ε h p x hx
    have hwall := wall_proof hd Q ε h p x hx
    have hreach := reach_proof hd Q ε h p x hx hissue hwall
    have hprice := (hissue w hrun ρ (Trace.Base.fixed u)).1 i hm
    refine ⟨i,hm,?_,rfl,rfl,hprice.1.symm,hreach w hrun ρ (Trace.Base.fixed u) i hm⟩
    change if b.val < 4 then trace x w j.rev.val = some (D6.vertex x w (D10.time j b))
      else j.val = 0 ∧ trace x w x.t = some (D6.vertex x w (D10.time j b))
    by_cases hreal : b.val < 4
    · rw [if_pos hreal,D10.time,if_pos hreal]
      exact arrival x w hw _ j.rev.isLt.le
    · rw [if_neg hreal,D10.time,if_neg hreal]
      exact ⟨hb.resolve_left hreal,arrival x w hw _ le_rfl⟩
  · contradiction

end Paid
end CritFPTAS.CA1V2J.P22.Reports
end
