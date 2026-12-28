import CritFPTAS.CA1V2_P7K_S1_Frames

/-!
# CA-1 v2, P7K, Step 1. Closure of `D4.decorate` under the row menus

For a placement `c ∈ D4.decorate L p x w hs` and a short row `q` of part `a`:
* `row_provenance`: `q` is a wired copy of a row of `D4.atSlot`;
* `row_self`: `q.1` is an entry of its own menu, and `swap c a k q.1 = c`;
* `decorate_swap`: replacing `q.1` by any entry of its menu stays in `D4.decorate`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## Lists -/

theorem map_set_of {α β : Type} (l : List α) (a : ℕ) (y : α) (g : α → β)
    (h : ∀ ha : a < l.length, g y = g l[a]) : (l.set a y).map g = l.map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_set]
  split_ifs with hi
  · subst hi; exact h (by simpa using h2)
  · rfl

theorem flatMap_set_of {α β : Type} (l : List α) (a : ℕ) (y : α) (g : α → List β)
    (h : ∀ ha : a < l.length, g y = g l[a]) : (l.set a y).flatMap g = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, map_set_of l a y g h]

theorem foldl_set_of {α β : Type} (l : List α) (a : ℕ) (y : α) (f : β → α → β)
    (h : ∀ ha : a < l.length, ∀ b, f b y = f b l[a]) (b : β) :
    (l.set a y).foldl f b = l.foldl f b := by
  induction l generalizing a b with
  | nil => simp
  | cons z l ih =>
    cases a with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons]
      rw [h (by simp) b]; rfl
    | succ a =>
      simp only [List.set_cons_succ, List.foldl_cons]
      exact ih a (fun ha => h (by simp [ha])) _

theorem getElem?_zip_some {α β : Type} {l₁ : List α} {l₂ : List β} {k : ℕ} {p : α × β}
    (h : (l₁.zip l₂)[k]? = some p) : l₁[k]? = some p.1 ∧ l₂[k]? = some p.2 := by
  rw [List.getElem?_zip_eq_some] at h
  exact h

/-! ## Records of a decoration -/

theorem erRec_project (I : IRec d) (l : List (D4.Inc d)) :
    erRec (D4.project I l) = ⟨{I with rows := l.map (er ∘ Prod.fst), aux := 0}, l.map (erx ∘ Prod.snd)⟩ := by
  unfold erRec D4.project
  simp only [List.map_map]

theorem project_base (B : IRec d) (r₁ r₂ : List RowD) (a₁ a₂ : ℕ) (l : List (D4.Inc d)) :
    D4.project {B with rows := r₁, aux := a₁} l = D4.project {B with rows := r₂, aux := a₂} l := rfl

section Emit
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem parity_fun {ms ms' : List (D4.Inc d)} (h : ms'.map mdat = ms.map mdat) :
    D4.parity ms' = D4.parity ms := funext fun _ => parity_congr h rfl rfl

theorem emit_congr {ms ms' : List (D4.Inc d)} (h : ms'.map mdat = ms.map mdat) (F : D4.Frame d x.t) :
    D4.emit L x w ms' F = D4.emit L x w ms F := by
  unfold D4.emit D4.signed D4.roles
  rw [parity_fun h]

theorem matrix_congr {ws ws' : List (D4.Frame d x.t)}
    (h : (ws'.flatMap fun F => D4.rows F.recd).map mdat = (ws.flatMap fun F => D4.rows F.recd).map mdat) :
    (D4.matrix ws').map mdat = (D4.matrix ws).map mdat := by
  unfold D4.matrix
  have hp : ∀ l : List (D4.Inc d), (l.filter fun q => q.1.ch == .mat).map mdat =
      (l.map mdat).filter fun z => z.2.2.2 == .mat := by
    intro l
    rw [List.filter_map]
    rfl
  rw [hp, hp, h]

/-- Emitting a frame whose row `k` is replaced gives `swapPart` of the emitted part. -/
theorem emit_swap (ms : List (D4.Inc d)) (F : D4.Frame d x.t) (B : IRec d) (qs : List (D4.Inc d))
    (hF : F.recd = D4.project B qs) {k : ℕ} (hk : k < qs.length) {t : RowD}
    (he : er t = er qs[k].1) :
    D4.emit L x w ms { F with recd := D4.project B (qs.set k (swapInc qs[k] t)) } =
      swapPart L x (D4.emit L x w ms F) k t := by
  have hf := er_fields he
  have hpar : ∀ b, (fun b q => b ^^ D4.parity ms q) b (swapInc qs[k] t) =
      (fun b q => b ^^ D4.parity ms q) b qs[k] := fun b => by
    simp only [parity_congr (rs := ms) (rs' := ms) rfl (q := qs[k]) (q' := swapInc qs[k] t) hf.2.1 rfl]
  have hfold : ∀ b, (qs.set k (swapInc qs[k] t)).foldl (fun b q => b ^^ D4.parity ms q) b =
      qs.foldl (fun b q => b ^^ D4.parity ms q) b :=
    fun b => foldl_set_of qs k _ _ (fun _ => hpar) b
  have hmapp : (qs.set k (swapInc qs[k] t)).map (fun q => (D4.parity ms q).toNat) =
      qs.map (fun q => (D4.parity ms q).toNat) :=
    map_set_of qs k _ _ fun _ => by
      simp only [parity_congr (rs := ms) (rs' := ms) rfl (q := qs[k]) (q' := swapInc qs[k] t) hf.2.1 rfl]
  have hfst : (qs.set k (swapInc qs[k] t)).map Prod.fst = (qs.map Prod.fst).set k t := by
    rw [List.map_set]; rfl
  have hsnd : (qs.set k (swapInc qs[k] t)).map Prod.snd = (qs.map Prod.snd).modify k (setRd t) := by
    rw [List.map_set, List.modify_eq_set_getElem? ]
    · simp [List.getElem?_map, List.getElem?_eq_getElem hk, swapInc]
  -- the two signed records agree
  have hrec : D4.signed ms (D4.project B (qs.set k (swapInc qs[k] t))) =
      swapRec (D4.signed ms (D4.project B qs)) k t := by
    unfold D4.signed swapRec
    simp only [rows_project, hfold]
    unfold D4.project
    simp only [hfst, hsnd]
  have hrole : D4.roles F.hist (D4.signed ms (D4.project B (qs.set k (swapInc qs[k] t)))) ms =
      D4.roles F.hist (D4.signed ms (D4.project B qs)) ms := by
    unfold D4.roles
    simp only [rows_signed, rows_project, hmapp]
    rfl
  have hdecl : D4.declarations L x w F.hist (D4.signed ms (D4.project B (qs.set k (swapInc qs[k] t)))) =
      D4.declarations L x w F.hist (D4.signed ms (D4.project B qs)) := by
    refine declarations_congr L x w F.hist ?_
    rw [hrec]
    refine erRec_swapRec _ _ _ fun hk' => ?_
    have : (D4.signed ms (D4.project B qs)).base.rows = qs.map Prod.fst := rfl
    simp only [this, List.getElem_map]
    exact he
  have hJ : swapRec (D4.emit L x w ms F).recd k t =
      D4.signed ms (D4.project B (qs.set k (swapInc qs[k] t))) := by
    show swapRec (D4.signed ms F.recd) k t = _
    rw [hF, hrec]
  unfold swapPart
  rw [hJ]
  unfold D4.emit
  simp only [hrole, hdecl, hF]
  rfl

end Emit

/-! ## Closure -/

section Closure
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem modify_eq_set_of {α : Type} (l : List α) (a : ℕ) (f : α → α) (ha : a < l.length) :
    l.modify a f = l.set a (f l[a]) := by
  rw [List.modify_eq_take_cons_drop ha, List.set_eq_take_append_cons_drop, if_pos ha]

/-- **Closure.** Replacing a short row of a decorated placement by any entry of its menu
gives a decorated placement of the same histories. -/
theorem decorate_swap {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) (hsh : D4.short q.1 = true)
    {s : Fin d} (hsl : q.1.slot = some s.val) {t : RowD}
    (ht : t ∈ rowMenu L x w s q.2.nm.isNone q.1) :
    swap L x c a k t ∈ D4.decorate L p x w hs := by
  obtain ⟨fs, wired, hF, hW, hcy, rfl⟩ := mem_decorate.mp hc
  have hlf : fs.length = wired.length := hW.length_eq
  have hlh : hs.length = fs.length := hF.length_eq
  obtain ⟨haw', hPa⟩ := List.getElem?_eq_some_iff.mp hP
  have haw : a < wired.length := by simpa using haw'
  have haf : a < fs.length := hlf ▸ haw
  have hah : a < hs.length := hlh ▸ haf
  rw [List.getElem_map] at hPa
  -- the wiring and the frame of part `a`
  have hWa : wired[a] ∈ D4.wire x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) fs[a] := forall₂_getElem hW haf
  obtain ⟨qs, hqs, hWa'⟩ := mem_wire.mp hWa
  have hFa : fs[a] ∈ D4.frames L p x w hs[a] := forall₂_getElem hF hah
  obtain ⟨s₀, hs₀, front, hfront, back, hback, hFa'⟩ := mem_frames.mp hFa
  have hrecW : wired[a].recd = D4.project fs[a].recd.base qs := by rw [hWa']
  have hrowsP : D4.rows P.recd = qs := by
    rw [← hPa]
    change D4.rows (D4.signed _ wired[a].recd) = qs
    rw [rows_signed, hrecW, rows_project]
  rw [hrowsP] at hq
  obtain ⟨hk, hqk⟩ := List.getElem?_eq_some_iff.mp hq
  have hrowsF : D4.rows fs[a].recd = front ++ back := by rw [hFa', rows_project]
  have hqs2 : List.Forall₂ (fun r y => y ∈ D4.arrows x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) r) (front ++ back) qs := by
    have := List.forall₂_map_left_iff.mp (mem_product.mp hqs)
    rwa [hrowsF] at this
  have hkfb : k < (front ++ back).length := hqs2.length_eq ▸ hk
  have harr : q ∈ D4.arrows x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) (front ++ back)[k] := hqk ▸ forall₂_getElem hqs2 hkfb
  obtain ⟨hq1, hq2⟩ := arrows_shape x w _ _ harr
  have hch : q.1.ch = (front ++ back)[k].1.ch := by rw [hq1]; rfl
  have hkf : front.length ≤ k := by
    by_contra hlt
    have hlt' : k < front.length := by omega
    have h1 := stop_of_front hfront front[k] (List.getElem_mem hlt')
    rw [List.getElem_append_left hlt'] at hch
    unfold D4.short at hsh
    rw [hch, h1] at hsh
    exact absurd hsh (by decide)
  have hj : k - front.length < back.length := by simp at hkfb; omega
  have hub : (front ++ back)[k] = back[k - front.length] := List.getElem_append_right hkf
  rw [hub] at hq1 hq2 harr
  set j := k - front.length with hjdef
  set u := back[j] with hudef
  have hush : D4.short u.1 = true := by
    have : q.1.ch = u.1.ch := by rw [hq1]; rfl
    unfold D4.short at hsh ⊢; rw [← this]; exact hsh
  have husl : u.1.slot = some s.val := by rw [← hsl, hq1]; rfl
  have hnm : q.2.nm = u.2.nm := by rw [hq2]
  have ht' : t ∈ (rowMenu L x w s u.2.nm.isNone u.1).map (setW · (wf q.1)) := by
    rw [← rowMenu_setW, ← hq1, ← hnm]; exact ht
  obtain ⟨t₃, ht₃, rfl⟩ := List.mem_map.mp ht'
  have he₃ : er t₃ = er u.1 := er_of_mem ht₃
  have het : er (setW t₃ (wf q.1)) = er q.1 := by rw [er_setW, he₃, ← er_setW, ← hq1]
  -- the new frame
  have hback' : back.set j (swapInc u t₃) ∈ D4.terminalRows L x w hs[a] s₀ :=
    terminalRows_swap hback hj husl ht₃
  let F₀' : D4.Frame d x.t :=
    ⟨hs[a], D4.project (D4.skeleton p.R hs[a] s₀) (front ++ back.set j (swapInc u t₃))⟩
  have hF₀' : F₀' ∈ D4.frames L p x w hs[a] := mem_frames.mpr ⟨s₀, hs₀, front, hfront, _, hback', rfl⟩
  have hl' : front ++ back.set j (swapInc u t₃) = (front ++ back).set k (swapInc u t₃) := by
    rw [List.set_append_right k _ hkf]
  have hF' : List.Forall₂ (fun h F => F ∈ D4.frames L p x w h) hs (fs.set a F₀') := by
    have := forall₂_set hF a hF₀'
    rwa [List.set_getElem_self] at this
  -- declarations and rows of the other frames are unchanged
  have hku : (front ++ back)[k] = u := hub
  have hrows₀' : D4.rows F₀'.recd = (front ++ back).set k (swapInc u t₃) := by
    show D4.rows (D4.project _ _) = _
    rw [rows_project, hl']
  have herF : erRec F₀'.recd = erRec fs[a].recd := by
    rw [hFa']
    show erRec (D4.project _ _) = erRec (D4.project _ _)
    rw [erRec_project, erRec_project, hl']
    have h1 : ((front ++ back).set k (swapInc u t₃)).map (er ∘ Prod.fst) = (front ++ back).map (er ∘ Prod.fst) :=
      map_set_of _ _ _ _ fun hk' => by
        simp only [Function.comp_apply, swapInc, hku]; exact he₃
    have h2 : ((front ++ back).set k (swapInc u t₃)).map (erx ∘ Prod.snd) = (front ++ back).map (erx ∘ Prod.snd) :=
      map_set_of _ _ _ _ fun hk' => by
        simp only [Function.comp_apply, swapInc, hku]; rfl
    rw [h1, h2]
  have hhist : F₀'.hist = fs[a].hist := by rw [hFa']
  have hds : (fs.set a F₀').flatMap (fun F => D4.declarations L x w F.hist F.recd) =
      fs.flatMap fun F => D4.declarations L x w F.hist F.recd :=
    flatMap_set_of _ _ _ _ fun _ => by rw [hhist, declarations_congr L x w _ herF]
  have hrs : ((fs.set a F₀').flatMap fun F => D4.rows F.recd).map (fun y => (y.1.matIO, y.2.wd, y.2.rid)) =
      (fs.flatMap fun F => D4.rows F.recd).map (fun y => (y.1.matIO, y.2.wd, y.2.rid)) := by
    rw [List.map_flatMap, List.map_flatMap]
    refine flatMap_set_of _ _ _ _ fun _ => ?_
    rw [hrows₀', hrowsF]
    refine map_set_of _ _ _ _ fun _ => ?_
    simp only [swapInc, setRd, hku, (er_fields he₃).2.2.2.2.2.1]
  have hwire : D4.wire x w ((fs.set a F₀').flatMap fun F => D4.declarations L x w F.hist F.recd)
      ((fs.set a F₀').flatMap fun F => D4.rows F.recd) =
      D4.wire x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
        (fs.flatMap fun F => D4.rows F.recd) := by
    rw [hds]
    funext F
    unfold D4.wire
    congr 3
    funext r
    exact arrows_congr x w _ hrs r
  -- the new wiring of part `a`
  let qs' := qs.set k (swapInc q (setW t₃ (wf q.1)))
  have hkarr : swapInc q (setW t₃ (wf q.1)) ∈ D4.arrows x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) (swapInc u t₃) := by
    rw [arrows_swap x w _ _ hush he₃]
    exact List.mem_map.mpr ⟨q, harr, rfl⟩
  have hqs' : qs' ∈ D4.product ((D4.rows F₀'.recd).map (D4.arrows x w
      (fs.flatMap fun F => D4.declarations L x w F.hist F.recd) (fs.flatMap fun F => D4.rows F.recd))) := by
    rw [hrows₀']
    exact mem_product.mpr (List.forall₂_map_left_iff.mpr (forall₂_set hqs2 k hkarr))
  let W' : D4.Frame d x.t := { F₀' with recd := D4.project F₀'.recd.base qs' }
  have hW' : W' ∈ D4.wire x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) F₀' := mem_wire.mpr ⟨qs', hqs', rfl⟩
  have hW'' : List.Forall₂ (fun F W => W ∈ D4.wire x w
      ((fs.set a F₀').flatMap fun F => D4.declarations L x w F.hist F.recd)
      ((fs.set a F₀').flatMap fun F => D4.rows F.recd) F) (fs.set a F₀') (wired.set a W') := by
    rw [hwire]
    exact forall₂_set hW a hW'
  -- matrix rows
  have hmatIO : t₃.matIO = q.1.matIO := by
    rw [hq1]; exact (er_fields he₃).2.2.2.2.2.1
  have hchq : t₃.ch = q.1.ch := by
    rw [hq1]; exact (er_fields he₃).2.1
  have hmat : (D4.matrix (wired.set a W')).map mdat = (D4.matrix wired).map mdat := by
    apply matrix_congr
    rw [List.map_flatMap, List.map_flatMap]
    refine flatMap_set_of _ _ _ _ fun _ => ?_
    show (D4.rows (D4.project _ qs')).map mdat = _
    rw [rows_project, hrecW, rows_project]
    refine map_set_of _ _ _ _ fun _ => ?_
    rw [hqk]
    simp only [mdat, swapInc, setRd, setW]
    rw [hmatIO, hchq]
  have hcy' : D4.cyclesOK (D4.matrix (wired.set a W')) := (cyclesOK_congr hmat).mpr hcy
  -- the emitted placement
  refine mem_decorate.mpr ⟨fs.set a F₀', wired.set a W', hF', hW'', hcy', ?_⟩
  have hh : wired[a].hist = hs[a] := by rw [hWa', hFa']
  have hr : D4.project F₀'.recd.base qs' = D4.project fs[a].recd.base qs' := by rw [hFa']; rfl
  have hWeq : W' = { wired[a] with recd := D4.project fs[a].recd.base qs' } := by
    show (⟨F₀'.hist, D4.project F₀'.recd.base qs'⟩ : D4.Frame d x.t) =
      ⟨wired[a].hist, D4.project fs[a].recd.base qs'⟩
    rw [hh, hr]
  have hes := emit_swap L x w (D4.matrix wired) wired[a] fs[a].recd.base qs hrecW hk
    (t := setW t₃ (wf q.1)) (by rw [hqk]; exact het)
  simp only [hqk] at hes
  have hfun : D4.emit L x w (D4.matrix (wired.set a W')) = D4.emit L x w (D4.matrix wired) :=
    funext (emit_congr L x w hmat)
  rw [List.map_set, hfun, hWeq, hes]
  unfold swap
  rw [modify_eq_set_of _ _ _ (by simpa using haw), List.getElem_map]

/-- The parts of a decorated placement are emitted frames. -/
theorem part_emit {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) {a : ℕ} {P : Part d x.t} (hP : c[a]? = some P) :
    ∃ (ms : List (D4.Inc d)) (F : D4.Frame d x.t) (B : IRec d) (qs : List (D4.Inc d)),
      P = D4.emit L x w ms F ∧ F.recd = D4.project B qs ∧ D4.rows P.recd = qs := by
  obtain ⟨fs, wired, hF, hW, hcy, rfl⟩ := mem_decorate.mp hc
  have hlf : fs.length = wired.length := hW.length_eq
  obtain ⟨haw', hPa⟩ := List.getElem?_eq_some_iff.mp hP
  have haw : a < wired.length := by simpa using haw'
  have haf : a < fs.length := hlf ▸ haw
  rw [List.getElem_map] at hPa
  have hWa : wired[a] ∈ D4.wire x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) fs[a] := forall₂_getElem hW haf
  obtain ⟨qs, -, hWa'⟩ := mem_wire.mp hWa
  have hrecW : wired[a].recd = D4.project fs[a].recd.base qs := by rw [hWa']
  refine ⟨D4.matrix wired, wired[a], fs[a].recd.base, qs, hPa.symm, hrecW, ?_⟩
  rw [← hPa]
  change D4.rows (D4.signed _ wired[a].recd) = qs
  rw [rows_signed, hrecW, rows_project]

/-- A short row of a decorated placement is a wired copy of a row of `D4.atSlot`. -/
theorem row_provenance {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) (hsh : D4.short q.1 = true) :
    ∃ wd i name s u, u ∈ D4.atSlot L x w wd i name s ∧ q.1 = setW u.1 (wf q.1) ∧
      q.2 = {u.2 with out := q.2.out, rcv := q.2.rcv} := by
  obtain ⟨fs, wired, hF, hW, hcy, rfl⟩ := mem_decorate.mp hc
  have hlf : fs.length = wired.length := hW.length_eq
  have hlh : hs.length = fs.length := hF.length_eq
  obtain ⟨haw', hPa⟩ := List.getElem?_eq_some_iff.mp hP
  have haw : a < wired.length := by simpa using haw'
  have haf : a < fs.length := hlf ▸ haw
  have hah : a < hs.length := hlh ▸ haf
  rw [List.getElem_map] at hPa
  have hWa : wired[a] ∈ D4.wire x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) fs[a] := forall₂_getElem hW haf
  obtain ⟨qs, hqs, hWa'⟩ := mem_wire.mp hWa
  have hFa : fs[a] ∈ D4.frames L p x w hs[a] := forall₂_getElem hF hah
  obtain ⟨s₀, hs₀, front, hfront, back, hback, hFa'⟩ := mem_frames.mp hFa
  have hrecW : wired[a].recd = D4.project fs[a].recd.base qs := by rw [hWa']
  have hrowsP : D4.rows P.recd = qs := by
    rw [← hPa]
    change D4.rows (D4.signed _ wired[a].recd) = qs
    rw [rows_signed, hrecW, rows_project]
  rw [hrowsP] at hq
  obtain ⟨hk, hqk⟩ := List.getElem?_eq_some_iff.mp hq
  have hrowsF : D4.rows fs[a].recd = front ++ back := by rw [hFa', rows_project]
  have hqs2 : List.Forall₂ (fun r y => y ∈ D4.arrows x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) r) (front ++ back) qs := by
    have := List.forall₂_map_left_iff.mp (mem_product.mp hqs)
    rwa [hrowsF] at this
  have hkfb : k < (front ++ back).length := hqs2.length_eq ▸ hk
  have harr : q ∈ D4.arrows x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd) (front ++ back)[k] := hqk ▸ forall₂_getElem hqs2 hkfb
  obtain ⟨hq1, hq2⟩ := arrows_shape x w _ _ harr
  have hch : q.1.ch = (front ++ back)[k].1.ch := by rw [hq1]; rfl
  have hkf : front.length ≤ k := by
    by_contra hlt
    have hlt' : k < front.length := by omega
    have h1 := stop_of_front hfront front[k] (List.getElem_mem hlt')
    rw [List.getElem_append_left hlt'] at hch
    unfold D4.short at hsh
    rw [hch, h1] at hsh
    exact absurd hsh (by decide)
  have hj : k - front.length < back.length := by simp at hkfb; omega
  have hub : (front ++ back)[k] = back[k - front.length] := List.getElem_append_right hkf
  rw [hub] at hq1 hq2
  obtain ⟨wd, i, name, s', hu⟩ := atSlot_of_terminal hback _ (List.getElem_mem hj)
  exact ⟨wd, i, name, s', _, hu, hq1, hq2⟩

/-- **The row of a placement in its own menu**, and the identity replacement. -/
theorem row_self {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) (hsh : D4.short q.1 = true) :
    (∃ s : Fin d, q.1.slot = some s.val ∧ q.1 ∈ rowMenu L x w s q.2.nm.isNone q.1) ∧
      setRd q.1 q.2 = q.2 ∧ swap L x c a k q.1 = c := by
  obtain ⟨wd, i, name, s, u, hu, hq1, hq2⟩ := row_provenance hc hP hq hsh
  have hr := atSlot_row hu
  have hnm : q.2.nm = u.2.nm := by rw [hq2]
  have hrdq : q.2.rd = if q.1.term = .z4 then some (rdLabel q.1 q.2) else none := by
    have h0 := congrArg RowX.rd hr.2.2.2.2.2.1
    have e1 : q.2.rd = u.2.rd := by rw [hq2]
    have e2 : q.1.term = u.1.term := by rw [hq1]; rfl
    have e3 : rdLabel q.1 q.2 = rdLabel u.1 u.2 := by rw [hq1, hq2]; rfl
    rw [e1, e2, e3]
    exact h0.symm
  have hrd : setRd q.1 q.2 = q.2 := by
    unfold setRd
    rw [← hrdq]
  refine ⟨⟨s, ?_, ?_⟩, hrd, ?_⟩
  · rw [hq1]; exact hr.1
  · rw [hnm, hr.2.2.1, hq1, rowMenu_setW]
    exact List.mem_map.mpr ⟨u.1, hr.2.2.2.2.1, rfl⟩
  · obtain ⟨ms, F, B, qs, rfl, hF, hrows⟩ := part_emit hc hP
    rw [hrows] at hq
    obtain ⟨hk, hqk⟩ := List.getElem?_eq_some_iff.mp hq
    have hes := emit_swap L x w ms F B qs hF hk (t := q.1) (by rw [hqk])
    have hsw : swapInc qs[k] q.1 = qs[k] := by
      rw [hqk]; show (q.1, setRd q.1 q.2) = q; rw [hrd]
    rw [hsw, List.set_getElem_self] at hes
    have hFF : { F with recd := D4.project B qs } = F := by rw [← hF]
    rw [hFF] at hes
    obtain ⟨haw, hPa⟩ := List.getElem?_eq_some_iff.mp hP
    unfold swap
    rw [modify_eq_set_of _ _ _ haw, hPa, ← hes, ← hPa, List.set_getElem_self]

end Closure

end CritFPTAS.CA1V2J.P7K.S1
end
