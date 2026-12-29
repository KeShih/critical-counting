import CritFPTAS.CA1V2_P7K_S2w_Valid

/-!
# P7K Step 2, the scalar-arrow fibre of a decoration

A decoration (`D4.decorate`, CA1V2_D4.lean:713) is a list of frames, one row choice per row
(`AQ`) and the emitted parts. Stripping (`D4.strip`) forgets exactly the scalar landings: the
stripped decoration determines the frames and the erased row choices (`frames_of_strip`), and
it does not depend on the landings (`strip_emit`). Different row choices give different
decorations (`build_inj`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S2w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## Unwired equality -/

theorem map_eq_of_unw {β : Type} {l l₀ : List (D4.Inc d)} (hu : l.map unw = l₀.map unw)
    (g : D4.Inc d → β) (hg : ∀ q, g (unw q) = g q) : l.map g = l₀.map g := by
  have e : ∀ m : List (D4.Inc d), m.map g = (m.map unw).map g := by
    intro m
    rw [List.map_map]
    exact List.map_congr_left (fun q _ => (hg q).symm)
  rw [e l, e l₀, hu]

theorem unw_of_er {l l₀ : List (D4.Inc d)} (he : l.map er = l₀.map er) : l.map unw = l₀.map unw := by
  have e : ∀ m : List (D4.Inc d), m.map unw = (m.map er).map unw := by
    intro m
    rw [List.map_map]
    exact List.map_congr_left (fun q _ => (unw_er q).symm)
  rw [e l, e l₀, he]

/-! ## Wiring -/

section Wire
variable (x : Instc d) (w : Word d x.t)

/-- A frame wired by the row choices `qs`. -/
def wfr {t : ℕ} (F : D4.Frame d t) (qs : List (D4.Inc d)) : D4.Frame d t :=
  {F with recd := D4.project F.recd.base qs}

/-- The row choices of a frame (CA1V2_D4.lean:589). -/
def AQ (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d)) (F : D4.Frame d x.t) :
    List (List (D4.Inc d)) :=
  D4.product ((D4.rows F.recd).map (D4.arrows x w ds rs))

def dsOf (L : Plan d) (fs : List (D4.Frame d x.t)) : List (D4.Declaration x.V) :=
  fs.flatMap fun F => D4.declarations L x w F.hist F.recd

def rsOf {t : ℕ} (fs : List (D4.Frame d t)) : List (D4.Inc d) :=
  fs.flatMap fun F => D4.rows F.recd

theorem mem_product_map_iff {α β γ : Type} (G : α → List β) (g : α → List γ) (f : α → γ → β)
    (hG : ∀ a, G a = (g a).map (f a)) (as : List α) :
    ∀ bs : List β, bs ∈ D4.product (as.map G) ↔
      ∃ cs, List.Forall₂ (fun c a => c ∈ g a) cs as ∧ bs = List.zipWith f as cs := by
  induction as with
  | nil =>
    intro bs
    simp only [List.map_nil, D4.product, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], List.Forall₂.nil, rfl⟩
    · rintro ⟨cs, hcs, rfl⟩
      rw [List.forall₂_nil_right_iff.mp hcs]
      rfl
  | cons a as ih =>
    intro bs
    rw [List.map_cons, D4.product, List.mem_flatMap, hG a]
    constructor
    · rintro ⟨u, hu, hbs⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hbs
      obtain ⟨cs, hcs, rfl⟩ := (ih v).mp hv'
      exact ⟨c :: cs, List.Forall₂.cons hc hcs, rfl⟩
    · rintro ⟨cs, hcs, rfl⟩
      cases hcs with
      | cons hc hcs' =>
        exact ⟨_, List.mem_map.mpr ⟨_, hc, rfl⟩,
          List.mem_map.mpr ⟨_, (ih _).mpr ⟨_, hcs', rfl⟩, rfl⟩⟩

theorem mem_decorate {L : Plan d} {p : Par} {hs : List (Replay d x.t)} {c : List (Part d x.t)} :
    c ∈ D4.decorate L p x w hs ↔ ∃ fs ∈ D4.product (hs.map (D4.frames L p x w)), ∃ qss,
      List.Forall₂ (fun qs F => qs ∈ AQ x w (dsOf x w L fs) (rsOf fs) F) qss fs ∧
      D4.cyclesOK (D4.matrix (List.zipWith wfr fs qss)) ∧
      c = (List.zipWith wfr fs qss).map (D4.emit L x w (D4.matrix (List.zipWith wfr fs qss))) := by
  classical
  unfold D4.decorate
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨fs, hfs, wired, hw, he⟩
    obtain ⟨qss, hq, rfl⟩ := (mem_product_map_iff (D4.wire x w (dsOf x w L fs) (rsOf fs))
      (AQ x w (dsOf x w L fs) (rsOf fs)) wfr (fun _ => rfl) fs wired).mp hw
    split at he
    · rename_i hc
      exact ⟨fs, hfs, qss, hq, hc, (Option.some.inj he).symm⟩
    · cases he
  · rintro ⟨fs, hfs, qss, hq, hc, rfl⟩
    refine ⟨fs, hfs, List.zipWith wfr fs qss, (mem_product_map_iff (D4.wire x w (dsOf x w L fs)
      (rsOf fs)) (AQ x w (dsOf x w L fs) (rsOf fs)) wfr (fun _ => rfl) fs _).mpr ⟨qss, hq, rfl⟩, ?_⟩
    rw [if_pos hc]

end Wire

/-! ## Emitted parts -/

section Emit
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

/-- `D4.emit` as a function of the history and the signed record (CA1V2_D4.lean:695). -/
def emitI (rs : List (D4.Inc d)) (h : Replay d x.t) (I : IRec2 d) : Part d x.t :=
  { hist := h, recd := I, intrinsic := I.base.udeg, receive := D4.receipts I,
    roles := D4.roles h I rs, decl := (D4.declarations L x w h I).map (·.spec),
    depends := D4.depends L.block x.t I,
    positive := D4.wallTests L.block.g h ++ I.base.rows.filterMap D4.testAt,
    signedStops := I.base.rows.filterMap D4.window, cost := I.base.cost L.block.toV1,
    aux := I.base.aux }

theorem emit_eq (rs : List (D4.Inc d)) (F : D4.Frame d x.t) :
    D4.emit L x w rs F = emitI L x w rs F.hist (D4.signed rs F.recd) := rfl

theorem rows_signed (rs : List (D4.Inc d)) (I : IRec2 d) : D4.rows (D4.signed rs I) = D4.rows I := rfl

theorem rows_emit (rs : List (D4.Inc d)) (F : D4.Frame d x.t) (qs : List (D4.Inc d)) :
    D4.rows (D4.emit L x w rs (wfr F qs)).recd = qs :=
  rows_project F.recd.base qs

theorem emit_hist (rs : List (D4.Inc d)) (F : D4.Frame d x.t) (qs : List (D4.Inc d)) :
    (D4.emit L x w rs (wfr F qs)).hist = F.hist := rfl

/-- The signed record of a wiring, relanded from another wiring of the same frame. -/
theorem signed_reland (ms : List (D4.Inc d)) (F : D4.Frame d x.t) {qs qs₀ : List (D4.Inc d)}
    (hu : qs.map unw = qs₀.map unw) :
    D4.signed ms (wfr F qs).recd = reland (D4.signed ms (wfr F qs₀).recd) qs := by
  have hA : ((qs.map Prod.fst).map D4.auxGrade).sum = ((qs₀.map Prod.fst).map D4.auxGrade).sum := by
    rw [List.map_map, List.map_map]
    rw [map_eq_of_unw hu (D4.auxGrade ∘ Prod.fst) (fun _ => rfl)]
  have hS : ∀ s : Bool, qs.foldl (fun b q => b ^^ D4.parity ms q) s =
      qs₀.foldl (fun b q => b ^^ D4.parity ms q) s := by
    intro s
    have e : ∀ m : List (D4.Inc d), m.foldl (fun b q => b ^^ D4.parity ms q) s =
        (m.map (D4.parity ms)).foldl (fun b p => b ^^ p) s := by
      intro m; rw [List.foldl_map]
    rw [e qs, e qs₀, map_eq_of_unw hu (D4.parity ms) (fun _ => rfl)]
  unfold D4.signed reland wfr
  simp only [rows_project]
  rw [hS]
  simp only [D4.project]
  rw [hA]

theorem roles_congr (h : Replay d x.t) (rs : List (D4.Inc d)) {I J : IRec2 d}
    (hb1 : I.base.first = J.base.first) (hb2 : I.base.term = J.base.term)
    (hb3 : I.base.tmark = J.base.tmark)
    (hp : (D4.rows I).map (fun q => (D4.parity rs q).toNat) =
      (D4.rows J).map (fun q => (D4.parity rs q).toNat)) :
    D4.roles h I rs = D4.roles h J rs := by
  unfold D4.roles
  simp only [hb1, hb2, hb3, hp]

/-- Stripping forgets exactly the landings. -/
theorem strip_emitI_reland (rs : List (D4.Inc d)) (h : Replay d x.t) (I : IRec2 d)
    (qs : List (D4.Inc d)) (hl : I.rx.length = I.base.rows.length)
    (he : qs.map er = (D4.rows I).map er) :
    D4.strip L (emitI L x w rs h (reland I qs)) = D4.strip L (emitI L x w rs h I) := by
  have hu : qs.map unw = (D4.rows I).map unw := unw_of_er he
  have h1 : (qs.map Prod.fst).map D4.eraseRow = I.base.rows.map D4.eraseRow := by
    have := congrArg (List.map Prod.fst) he
    rw [List.map_map, List.map_map] at this
    rw [List.map_map, ← rows_fst hl, List.map_map]
    exact this
  have h2 : (qs.map Prod.snd).map D4.eraseOut = I.rx.map D4.eraseOut := by
    have := congrArg (List.map Prod.snd) he
    rw [List.map_map, List.map_map] at this
    rw [List.map_map, ← rows_snd hl, List.map_map]
    exact this
  have hrows : D4.rows (reland I qs) = qs := rows_reland I qs
  have hJ : (⟨{(reland I qs).base with rows := (reland I qs).base.rows.map D4.eraseRow},
      (reland I qs).rx.map D4.eraseOut⟩ : IRec2 d) =
      ⟨{I.base with rows := I.base.rows.map D4.eraseRow}, I.rx.map D4.eraseOut⟩ := by
    change (⟨{I.base with rows := (qs.map Prod.fst).map D4.eraseRow},
      (qs.map Prod.snd).map D4.eraseOut⟩ : IRec2 d) = _
    rw [h1, h2]
  have hlen : (reland I qs).base.rows.length = I.base.rows.length := by
    have := congrArg List.length hu
    simp only [List.length_map] at this
    change (qs.map Prod.fst).length = _
    rw [List.length_map, this, ← rows_fst hl, List.length_map]
  have hbase : ∀ {β : Type} (g : RowD → β), (∀ q : D4.Inc d, g (unw q).1 = g q.1) →
      (reland I qs).base.rows.map g = I.base.rows.map g := by
    intro β g hg
    change (qs.map Prod.fst).map g = _
    rw [← rows_fst hl, List.map_map, List.map_map]
    exact map_eq_of_unw hu (g ∘ Prod.fst) hg
  unfold D4.strip emitI
  dsimp only
  congr 1
  try (case e_recd => exact hJ)
  case e_receive => rw [hJ]
  case e_roles =>
    have hp : (D4.rows (reland I qs)).map (fun q => (D4.parity rs q).toNat) =
        (D4.rows I).map (fun q => (D4.parity rs q).toNat) := by
      rw [hrows]
      exact map_eq_of_unw hu (fun q => (D4.parity rs q).toNat) (fun _ => rfl)
    exact roles_congr x h rs rfl rfl rfl hp
  case e_decl =>
    have hd := decls_congr L x w (h := h) (I := reland I qs) (J := I)
      (by change (qs.map Prod.snd).length = (qs.map Prod.fst).length; simp) hl rfl rfl rfl rfl
      (by rw [hrows]; exact hu)
    rw [hd]
  case e_depends => rw [hJ]
  case e_positive =>
    congr 1
    have e : ∀ l : List RowD, l.filterMap D4.testAt = (l.map D4.testAt).filterMap id := fun l => by
      rw [List.filterMap_map]; rfl
    rw [e, e, hbase D4.testAt (fun _ => rfl)]
  case e_signedStops =>
    have e : ∀ l : List RowD, l.filterMap D4.window = (l.map D4.window).filterMap id := fun l => by
      rw [List.filterMap_map]; rfl
    rw [e, e, hbase D4.window (fun _ => rfl)]
  case e_cost =>
    unfold IRec.cost
    rw [hbase RowD.kappa (fun _ => rfl), hlen]
    rfl

end Emit

/-! ## Row choices of a frame -/

section Choices
variable {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}

theorem forall₂_arrows {F : D4.Frame d x.t} {qs : List (D4.Inc d)} (hq : qs ∈ AQ x w ds rs F) :
    List.Forall₂ (fun a q => a ∈ D4.arrows x w ds rs q) qs (D4.rows F.recd) :=
  List.forall₂_map_right_iff.mp (mem_product.mp hq)

theorem bare_qs {F : D4.Frame d x.t} (hb : ∀ q ∈ D4.rows F.recd, unw q = q) {qs : List (D4.Inc d)}
    (hq : qs ∈ AQ x w ds rs F) : qs.map unw = D4.rows F.recd := by
  have h := forall₂_arrows hq
  have hb' : ∀ q ∈ D4.rows F.recd, unw q = q := hb
  clear hq hb
  generalize D4.rows F.recd = rws at h hb' ⊢
  induction h with
  | nil => rfl
  | @cons a q l l' ha _ ih =>
    rw [List.map_cons, ih (fun q' hq' => hb' q' (List.mem_cons_of_mem _ hq')), unw_arrow ha,
      hb' q List.mem_cons_self]

theorem relRow_of_arrows {q a a₀ : D4.Inc d} (hq : unw q = q) (ha : a ∈ D4.arrows x w ds rs q)
    (ha₀ : a₀ ∈ D4.arrows x w ds rs q) (he : er a = er a₀) : RelRow x w ds a a₀ := by
  have hu : unw a = unw a₀ := by rw [unw_arrow ha, unw_arrow ha₀]
  have hd₀ : D4.demand a₀.1 = D4.demand q.1 := by
    rw [← demand_unw a₀, unw_arrow ha₀]; rfl
  refine ⟨hu, fun hd => ?_, fun hd => ?_⟩
  · rw [hd₀] at hd
    rw [← (er_arrow hq ha).2 hd, ← (er_arrow hq ha₀).2 hd, he]
  · rw [hd₀] at hd
    rw [arrows_demand hd] at ha
    split at ha
    · rename_i a' hta
      obtain ⟨D, hD, hDa⟩ := List.mem_filterMap.mp ha
      obtain ⟨hguard, f, n, hfn, _, rfl⟩ := land_some hDa
      have hq₀ : unw a₀ = q := by rw [unw_arrow ha₀, hq]
      refine ⟨a', D, f, n, hD, hfn, ?_, by rw [hq₀]⟩
      have hw : a₀.2.wd = q.2.wd := by
        have := congrArg (fun z : D4.Inc d => z.2.wd) hq₀; exact this
      rw [hw]; exact hguard
    · simp at ha

theorem relRows {F : D4.Frame d x.t} (hb : ∀ q ∈ D4.rows F.recd, unw q = q) {qs qs₀ : List (D4.Inc d)}
    (hq : qs ∈ AQ x w ds rs F) (hq₀ : qs₀ ∈ AQ x w ds rs F) (he : qs.map er = qs₀.map er) :
    List.Forall₂ (RelRow x w ds) qs qs₀ := by
  have h := forall₂_arrows hq
  have h₀ := forall₂_arrows hq₀
  clear hq hq₀
  generalize D4.rows F.recd = rws at h h₀ hb
  induction h generalizing qs₀ with
  | nil =>
    cases h₀
    exact List.Forall₂.nil
  | @cons a q l l' ha _ ih =>
    cases h₀ with
    | @cons a₀ _ l₀ _ ha₀ h₀' =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨he1, he2⟩ := he
      have hb2 : ∀ q' ∈ l', unw q' = q' := fun q' hq' => hb q' (List.mem_cons_of_mem _ hq')
      exact List.Forall₂.cons (relRow_of_arrows (hb q List.mem_cons_self) ha ha₀ he1)
        (by apply ih <;> assumption)

theorem filter_mat_rel {l l₀ : List (D4.Inc d)} (h : List.Forall₂ (RelRow x w ds) l l₀) :
    l.filter (fun q => q.1.ch == .mat) = l₀.filter (fun q => q.1.ch == .mat) := by
  induction h with
  | nil => rfl
  | @cons q q₀ l l₀ hq _ ih =>
    have hch : q.1.ch = q₀.1.ch := by
      have := congrArg (fun z : D4.Inc d => z.1.ch) hq.hunw; exact this
    by_cases hm : q₀.1.ch = .mat
    · have hd : D4.demand q₀.1 = false := by simp [D4.demand, hm]
      rw [hq.same hd]
      simp only [List.filter_cons, hm, beq_self_eq_true, ↓reduceIte, ih]
    · have hm' : ¬ q.1.ch = .mat := by rw [hch]; exact hm
      simp only [List.filter_cons, hm, hm', beq_iff_eq, Bool.false_eq_true, ↓reduceIte, ih]

theorem flatMap_rows_zipWith {fs : List (D4.Frame d x.t)} {qss : List (List (D4.Inc d))}
    (hl : qss.length = fs.length) :
    (List.zipWith wfr fs qss).flatMap (fun F => D4.rows F.recd) = qss.flatten := by
  induction fs generalizing qss with
  | nil => cases qss with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons F fs ih => cases qss with
    | nil => simp at hl
    | cons qs qss =>
      simp only [List.zipWith_cons_cons, List.flatMap_cons, List.flatten_cons]
      rw [show D4.rows (wfr F qs).recd = qs from rows_project _ _, ih (by simpa using hl)]

theorem matrix_rel {fs : List (D4.Frame d x.t)} {qss qss₀ : List (List (D4.Inc d))}
    (hl : qss.length = fs.length) (hl₀ : qss₀.length = fs.length)
    (h : List.Forall₂ (List.Forall₂ (RelRow x w ds)) qss qss₀) :
    D4.matrix (List.zipWith wfr fs qss) = D4.matrix (List.zipWith wfr fs qss₀) := by
  unfold D4.matrix
  rw [flatMap_rows_zipWith hl, flatMap_rows_zipWith hl₀]
  clear hl hl₀
  induction h with
  | nil => rfl
  | cons hq _ ih => rw [List.flatten_cons, List.flatten_cons, List.filter_append,
      List.filter_append, filter_mat_rel hq, ih]

end Choices

/-! ## The stripped decoration determines the frames and the erased choices -/

section Strip
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem frames_of_strip {h : Replay d x.t} {F F' : D4.Frame d x.t}
    (hF : F ∈ D4.frames L p x w h) (hF' : F' ∈ D4.frames L p x w h)
    {ds ds' : List (D4.Declaration x.V)} {rs rs' : List (D4.Inc d)} {qs qs' : List (D4.Inc d)}
    (hq : qs ∈ AQ x w ds rs F) (hq' : qs' ∈ AQ x w ds' rs' F') {ms ms' : List (D4.Inc d)}
    (he : D4.strip L (D4.emit L x w ms (wfr F qs)) = D4.strip L (D4.emit L x w ms' (wfr F' qs'))) :
    F = F' ∧ qs.map er = qs'.map er := by
  have hr := congrArg (fun P : Part d x.t => D4.rows P.recd) he
  simp only [P7.rows_strip L x, rows_emit] at hr
  have hts : F.recd.base.tslot = F'.recd.base.tslot := by
    have := congrArg (fun P : Part d x.t => P.recd.base.tslot) he
    exact this
  refine ⟨?_, hr⟩
  have hb := (frame_ok hF).row
  have hb' := (frame_ok hF').row
  have h1 : D4.rows F.recd = D4.rows F'.recd := by
    rw [← bare_qs (fun q hq => (hb q hq).bare) hq, ← bare_qs (fun q hq => (hb' q hq).bare) hq',
      unw_of_er hr]
  rw [frame_shape hF, frame_shape hF', hts, h1]

/-- The decoration built from frames and row choices. -/
def build (ms : List (D4.Inc d)) (fs : List (D4.Frame d x.t)) (qss : List (List (D4.Inc d))) :
    List (Part d x.t) :=
  (List.zipWith wfr fs qss).map (D4.emit L x w ms)

theorem build_inj (ms : List (D4.Inc d)) {fs : List (D4.Frame d x.t)}
    {qss qss' : List (List (D4.Inc d))} (hl : qss.length = fs.length) (hl' : qss'.length = fs.length)
    (he : build L x w ms fs qss = build L x w ms fs qss') : qss = qss' := by
  unfold build at he
  induction fs generalizing qss qss' with
  | nil =>
    rw [List.length_eq_zero_iff.mp hl, List.length_eq_zero_iff.mp hl']
  | cons F fs ih =>
    cases qss with
    | nil => simp at hl
    | cons qs qss =>
      cases qss' with
      | nil => simp at hl'
      | cons qs' qss' =>
        simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq] at he
        have h1 := congrArg (fun P : Part d x.t => D4.rows P.recd) he.1
        simp only [rows_emit] at h1
        rw [h1, ih (by simpa using hl) (by simpa using hl') he.2]

theorem build_length (ms : List (D4.Inc d)) {fs : List (D4.Frame d x.t)}
    {qss : List (List (D4.Inc d))} (hl : qss.length = fs.length) :
    (build L x w ms fs qss).length = fs.length := by
  unfold build
  rw [List.length_map, List.length_zipWith, hl, min_self]

theorem strip_build (ms : List (D4.Inc d)) {fs : List (D4.Frame d x.t)}
    {qss qss₀ : List (List (D4.Inc d))}
    (h : List.Forall₂ (fun qs qs₀ => qs.map er = qs₀.map er) qss qss₀)
    (hl : qss₀.length = fs.length) :
    P7.stripped L x (build L x w ms fs qss) = P7.stripped L x (build L x w ms fs qss₀) := by
  unfold build P7.stripped
  induction h generalizing fs with
  | nil => rfl
  | @cons qs qs₀ qss qss₀ hq _ ih =>
    cases fs with
    | nil => rfl
    | cons F fs =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
      refine ⟨?_, ih (by simpa using hl)⟩
      rw [emit_eq, emit_eq, signed_reland x ms F (unw_of_er hq)]
      apply strip_emitI_reland
      · change (qs₀.map Prod.snd).length = (qs₀.map Prod.fst).length
        simp
      · rw [rows_signed, show D4.rows (wfr F qs₀).recd = qs₀ from rows_project _ _]
        exact hq

end Strip

end CritFPTAS.CA1V2J.P7K.S2w
