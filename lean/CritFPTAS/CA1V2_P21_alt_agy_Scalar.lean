import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_alt_agy_Setup
import CritFPTAS.CA1V2_P21_alt_agy_Values
import CritFPTAS.CA1V2_P21_ClassD
import CritFPTAS.CA1V2_P23
import CritFPTAS.CA1V2_P23_Run
import CritFPTAS.CA1V2_P23_Window
import CritFPTAS.CA1V2_P16_Replay
import CritFPTAS.CA1V2_P7_Frontier

/-!
# CA-1 v2, P21 (altAgy). Scalar agreement and converse decoration
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.altAgy
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P8 P21
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ}

section ScalarMatch

private lemma slots_slotL {a : SchedInterval (x.t + 1) (H p x)} (ha : a.cls = false)
    (w : Word d x.t) (k : Fin x.t) :
    AH.N.RD8S.slotL (letterAt (D9.slots a w) k) = AH.N.RD8S.slotL (letterAt w k) := by
  simp only [letterAt, D9.slots, AH.N.RD8S.slotL_repW, ha, Bool.false_eq_true, false_and, ↓reduceIte]

private lemma slots_bareAt {a : SchedInterval (x.t + 1) (H p x)} (ha : a.cls = false)
    (w : Word d x.t) (k : Fin x.t) :
    bareAt x.P (D9.slots a w) k = bareAt x.P w k := by
  unfold bareAt
  exact AH.N.RD8S.bareRun_stepHist_slots x.P (D9.slots a w) w k.rev (fun r => by
    simp only [D9.slots, AH.N.RD8S.slotL_repW, ha, Bool.false_eq_true, false_and, ↓reduceIte])

private lemma slots_physical {a : SchedInterval (x.t + 1) (H p x)} (ha : a.cls = false)
    (w : Word d x.t) (s : Source d x.t) (β : D3.Beta d x.t) (σ : Finset x.V) :
    D3.physical x (D9.slots a w) s β σ = D3.physical x w s β σ := by
  unfold D3.physical
  congr 1
  · funext i; split
    · next hi => simp only [pivAt, slots_bareAt ha w ⟨i, hi⟩]
    · rfl
  · funext i j; split
    · next hi => simp only [slotAt, slots_bareAt ha w ⟨i, hi⟩, slots_slotL ha w ⟨i, hi⟩]
    · rfl

private lemma slots_imageSlot {a : SchedInterval (x.t + 1) (H p x)} (ha : a.cls = false)
    (w : Word d x.t) (s : Source d x.t) (β : D3.Beta d x.t) (u : Side d) :
    D8.imageSlot x (D9.slots a w) s β u = D8.imageSlot x w s β u := by
  unfold D8.imageSlot
  split
  · next hi => simp only [slots_slotL ha w ⟨u.piv, hi⟩]
  · rfl

private lemma emit_word_irrel (L : Plan d) (x : Instc d) (w₁ w₂ : Word d x.t)
    (rs : List (D4.Inc d)) (F : D4.Frame d x.t) :
    D4.emit L x w₁ rs F = D4.emit L x w₂ rs F := by
  unfold D4.emit
  dsimp only
  congr 1
  unfold D4.declarations
  cases (D4.signed rs F.recd).base.strPiv <;> cases D4.terminal F.hist <;>
    simp [List.map_map, Function.comp_def]

private lemma product_mem_singleton {α : Type} {l : List α} {xs : List α} :
    xs ∈ D4.product [l] ↔ ∃ a ∈ l, xs = [a] := by
  simp only [D4.product, List.mem_flatMap, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨a, ha, _, rfl, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, [], rfl, rfl⟩

private lemma arrows_of_static (x : Instc d) (w' : Word d x.t)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    {q : D4.Inc d} (hq : q.1.isStatic = true) :
    D4.arrows x w' ds rs q = [q] := by
  simp only [RowD.isStatic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
  unfold D4.arrows
  rcases hq.2 with hch | hch <;> simp [hch, D4.demand]

private lemma arrows_static_eq (x : Instc d) (w' : Word d x.t)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    {q y : D4.Inc d} (hy : y ∈ D4.arrows x w' ds rs q) (hs : y.1.isStatic = true) :
    y = q := by
  have ht : y.1.tgt = none := by
    simp only [RowD.isStatic, Bool.and_eq_true, Option.isNone_iff_eq_none] at hs
    exact hs.1.2
  unfold D4.arrows at hy
  split at hy
  · obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hy
    unfold D4.matchInput at hz
    obtain ⟨⟨_, _⟩, _, hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨⟨_, _⟩, _, hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨_, _, hz⟩ := Option.bind_eq_some_iff.mp hz
    cases hz; simp at ht
  split at hy
  · split at hy
    · obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hy
      unfold D4.land at hz
      obtain ⟨_, _, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨⟨_, _⟩, _, hz⟩ := Option.bind_eq_some_iff.mp hz
      cases hz; simp at ht
    · contradiction
  exact List.mem_singleton.mp hy

private lemma product_single_map {α : Type} (l : List α) :
    l ∈ D4.product (l.map fun a => [a]) := by
  induction l with
  | nil => simp [D4.product]
  | cons a l ih =>
    rw [List.map_cons, D4.product]
    exact List.mem_flatMap.mpr ⟨a, List.mem_cons_self, List.mem_map.mpr ⟨l, ih, rfl⟩⟩

private lemma project_rows_eq (I : IRec d) (qs : List (D4.Inc d)) :
    D4.rows (D4.project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

private lemma signed_rows_eq (rs : List (D4.Inc d)) (I : IRec2 d) :
    D4.rows (D4.signed rs I) = D4.rows I := rfl

private lemma signed_nil_eq (I : IRec2 d) (hstat : ∀ q ∈ D4.rows I, q.1.isStatic = true) :
    D4.signed [] I = I := by
  have hfold : ∀ (qs : List (D4.Inc d)) (b : Bool),
      (∀ q ∈ qs, q.1.ch ≠ .mat) → qs.foldl (fun b q => b ^^ D4.parity [] q) b = b := by
    intro qs
    induction qs with
    | nil => intro b _; rfl
    | cons q qs ih =>
      intro b hq
      have hne : q.1.ch ≠ .mat := hq q List.mem_cons_self
      simp only [List.foldl_cons, D4.parity, hne, ↓reduceIte, Bool.xor_false]
      exact ih b (fun r hr => hq r (List.mem_cons_of_mem _ hr))
  have hch : ∀ q ∈ D4.rows I, q.1.ch ≠ .mat := by
    intro q hq
    have hs := hstat q hq
    simp only [RowD.isStatic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs.2 with h | h <;> simp [h]
  unfold D4.signed
  rw [hfold _ _ hch]

private lemma product_forall_mem {α : Type} {ms : List (List α)} {xs : List α}
    (h : xs ∈ D4.product ms) :
    List.Forall₂ (fun x m => x ∈ m) xs ms := by
  induction ms generalizing xs with
  | nil => simp [D4.product] at h; subst h; exact .nil
  | cons m ms ih =>
    rw [D4.product] at h
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨xs', hxs', rfl⟩ := List.mem_map.mp hm
    exact .cons hx (ih hxs')

private lemma mem_product_of_forall₂ {α : Type} {ms : List (List α)} {xs : List α}
    (h : List.Forall₂ (fun x m => x ∈ m) xs ms) :
    xs ∈ D4.product ms := by
  induction h with
  | nil => simp [D4.product]
  | cons hx _ ih =>
    rw [D4.product]
    exact List.mem_flatMap.mpr ⟨_, hx, List.mem_map.mpr ⟨_, ih, rfl⟩⟩

theorem static_single_decomp (L : Plan d) (p : Par) (x : Instc d)
    {w' : Word d x.t} {J : Part d x.t}
    (hd : [J] ∈ D4.decorate L p x w' [J.hist]) (hsh : J.recd.base.implicitShape = true) :
    ∃ s₀ ∈ D4.slots J.hist,
      ∃ front ∈ D4.product (D4.stopMenus L x w' (D4.skeleton p.R J.hist s₀)),
      ∃ back ∈ D4.terminalRows L x w' J.hist s₀,
        J = D4.emit L x w' [] ⟨J.hist, D4.project (D4.skeleton p.R J.hist s₀) (front ++ back)⟩ ∧
        D4.rows J.recd = front ++ back ∧
        (∀ q ∈ front ++ back, q.1.isStatic = true) := by
  obtain ⟨fs, hfs, hw⟩ := List.mem_flatMap.mp hd
  rw [List.map_singleton] at hfs
  obtain ⟨F, hF, rfl⟩ := product_mem_singleton.mp hfs
  obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · have hmap := Option.some.inj he
    rw [List.map_singleton] at hwired
    obtain ⟨G, hG, rfl⟩ := product_mem_singleton.mp hwired
    have hGJ : D4.emit L x w' (D4.matrix [G]) G = J := by
      simpa using (List.cons.inj hmap).1
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hG
    obtain ⟨s₀, hs₀, hF1⟩ := List.mem_flatMap.mp hF
    obtain ⟨front, hfront, hF2⟩ := List.mem_flatMap.mp hF1
    obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF2
    have hstat_qs : ∀ q ∈ qs, q.1.isStatic = true := by
      have hsh' := hsh
      rw [← hGJ] at hsh'
      simp only [D4.emit, D4.signed, D4.project, IRec.implicitShape, Bool.and_eq_true,
        List.all_eq_true] at hsh'
      intro q hq
      exact hsh'.1.1.2 q.1 (List.mem_map_of_mem hq)
    let F₀ : D4.Frame d x.t := ⟨J.hist, D4.project (D4.skeleton p.R J.hist s₀) (front ++ back)⟩
    have hqs_eq : qs = front ++ back := by
      have hf2 := product_forall_mem hqs
      rw [project_rows_eq] at hf2
      have : ∀ (as bs : List (D4.Inc d)),
          List.Forall₂ (fun y q => y ∈ D4.arrows x w'
            ([F₀].flatMap fun F => D4.declarations L x w' F.hist F.recd)
            ([F₀].flatMap fun F => D4.rows F.recd) q) as bs →
          (∀ y ∈ as, y.1.isStatic = true) → as = bs := by
        intro as bs hfa hst
        induction hfa with
        | nil => rfl
        | @cons a b as bs hab _ ih =>
          rw [arrows_static_eq x w' _ _ hab (hst a List.mem_cons_self),
            ih (fun y hy => hst y (List.mem_cons_of_mem _ hy))]
      exact this qs (front ++ back) (List.forall₂_map_right_iff.mp hf2) hstat_qs
    subst qs
    change D4.emit L x w' (D4.matrix [F₀]) F₀ = J at hGJ
    have hmat : D4.matrix [F₀] = [] := by
      unfold D4.matrix
      simp only [F₀, List.flatMap_cons, List.flatMap_nil, List.append_nil, project_rows_eq]
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      have hs := hstat_qs q hq
      simp only [RowD.isStatic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs.2 with h | h <;> simp [h]
    have hrows_J : D4.rows J.recd = front ++ back := by
      rw [← hGJ]
      simp [F₀, D4.emit, signed_rows_eq, project_rows_eq]
    refine ⟨s₀, hs₀, front, hfront, back, hback, ?_, hrows_J, hstat_qs⟩
    rw [← hGJ, hmat]
    rfl
  · contradiction

theorem static_single_decorate_of (L : Plan d) (p : Par) (x : Instc d)
    {w' : Word d x.t} {h : Replay d x.t}
    {s₀ : Fin d} (hs₀ : s₀ ∈ D4.slots h)
    {front : List (D4.Inc d)}
    (hf : front ∈ D4.product (D4.stopMenus L x w' (D4.skeleton p.R h s₀)))
    {back : List (D4.Inc d)} (hb : back ∈ D4.terminalRows L x w' h s₀)
    (hstat : ∀ q ∈ front ++ back, q.1.isStatic = true) :
    [D4.emit L x w' [] ⟨h, D4.project (D4.skeleton p.R h s₀) (front ++ back)⟩] ∈
      D4.decorate L p x w' [h] := by
  let F : D4.Frame d x.t := ⟨h, D4.project (D4.skeleton p.R h s₀) (front ++ back)⟩
  have hF : F ∈ D4.frames L p x w' h :=
    List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_flatMap.mpr ⟨front, hf, List.mem_map.mpr ⟨back, hb, rfl⟩⟩⟩
  have hfs : [F] ∈ D4.product ([h].map (D4.frames L p x w')) := by
    rw [List.map_singleton]; exact product_mem_singleton.mpr ⟨F, hF, rfl⟩
  have hwire : F ∈ D4.wire x w'
      ([F].flatMap fun G => D4.declarations L x w' G.hist G.recd)
      ([F].flatMap fun G => D4.rows G.recd) F := by
    unfold D4.wire
    refine List.mem_map.mpr ⟨front ++ back, ?_, ?_⟩
    · rw [show D4.rows F.recd = front ++ back from project_rows_eq _ _]
      have hmap : (front ++ back).map
          (D4.arrows x w'
            ([F].flatMap fun G => D4.declarations L x w' G.hist G.recd)
            ([F].flatMap fun G => D4.rows G.recd)) = (front ++ back).map fun q => [q] :=
        List.map_congr_left fun q hq => arrows_of_static x w' _ _ (hstat q hq)
      rw [hmap]
      exact product_single_map _
    · rfl
  have hwired : [F] ∈ D4.product ([F].map (D4.wire x w'
      ([F].flatMap fun G => D4.declarations L x w' G.hist G.recd)
      ([F].flatMap fun G => D4.rows G.recd))) := by
    rw [List.map_singleton]; exact product_mem_singleton.mpr ⟨F, hwire, rfl⟩
  have hmat : D4.matrix [F] = [] := by
    unfold D4.matrix
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show D4.rows F.recd = front ++ back from project_rows_eq _ _]
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    have hs := hstat q hq
    simp only [RowD.isStatic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs.2 with h | h <;> simp [h]
  have hcy : D4.cyclesOK (D4.matrix [F]) := by
    rw [hmat]; simp [D4.cyclesOK]
  refine List.mem_flatMap.mpr ⟨[F], hfs, List.mem_filterMap.mpr ⟨[F], hwired, ?_⟩⟩
  dsimp only
  rw [if_pos hcy, hmat, List.map_singleton]

lemma singles_decorate_exists (L : Plan d) (p : Par) (x : Instc d)
    {J : Part d x.t} (hJ : J ∈ D9.singles L p x) :
    ∃ w' : Word d x.t, [J] ∈ D4.decorate L p x w' [J.hist] := by
  classical
  obtain ⟨y, _, hsp⟩ := (D9.mem_singles L p x J).mp hJ
  unfold split at hsp
  split at hsp; · contradiction
  split at hsp; · simp at hsp
  obtain ⟨bs, _, hm⟩ := List.mem_flatMap.mp hsp
  obtain ⟨w', _, hw'⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
  have hdec := List.mem_toFinset.mp hw'
  have hlen : (bs.map (D4.restrictTo L.block.g p.R y)).length = 1 := by
    obtain ⟨fs, hfs, hw⟩ := List.mem_flatMap.mp hdec
    obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hw
    dsimp only at he
    split at he
    · have hl := congrArg List.length (Option.some.inj he)
      rw [List.length_map, (product_forall_mem hwired).length_eq, List.length_map,
        (product_forall_mem hfs).length_eq, List.length_map] at hl
      exact hl
    · contradiction
  obtain ⟨h₀, hh₀⟩ := List.length_eq_one_iff.mp hlen
  rw [hh₀] at hdec
  have hhist : h₀ = J.hist := by
    obtain ⟨fs, hfs, hw⟩ := List.mem_flatMap.mp hdec
    rw [List.map_singleton] at hfs
    obtain ⟨F, hF, rfl⟩ := product_mem_singleton.mp hfs
    obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hw
    dsimp only at he
    split at he
    · rw [List.map_singleton] at hwired
      obtain ⟨G, hG, rfl⟩ := product_mem_singleton.mp hwired
      have hGJ := (List.cons.inj (Option.some.inj he)).1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hG
      obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hF
      obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
      rw [← hGJ]; rfl
    · contradiction
  exact ⟨w', hhist ▸ hdec⟩

private lemma static_of_terms {L : Plan d} {x : Instc d} {w' : Word d x.t}
    {s : Fin d} {dir : Bool} {gap : ℕ} {raw r : RowD}
    (hr : r ∈ D4.terms L x w' s dir gap raw) (ht : r.term = .static) :
    r = {raw with traj := legsEdgeCount raw} := by
  unfold D4.terms at hr
  dsimp only at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rfl
  rcases List.mem_append.mp hr with hc | hc
  · cases hch : raw.ch <;> simp only [hch] at hc
    case fore =>
      rcases List.mem_append.mp hc with h | h
      · split at h
        · contradiction
        · rw [List.mem_singleton.mp h] at ht; contradiction
      · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_cons.mp h with rfl | h
        · contradiction
        · rw [List.mem_singleton.mp h] at ht; contradiction
    case stop =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; contradiction
    all_goals
      rcases List.mem_cons.mp hc with rfl | hc
      · contradiction
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; contradiction
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; contradiction

private lemma static_of_alternatives {N : ℕ} {dir : Bool} {a z : RowD}
    (hz : z ∈ D4.alternatives N dir a) (ha : z.alt = none) : z = a := by
  rw [D4.alternatives, List.mem_cons] at hz
  rcases hz with rfl | hz
  · rfl
  split at hz
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hz
    rcases List.mem_cons.mp h with rfl | h
    · simp at ha
    · rw [List.mem_singleton.mp h] at ha; simp at ha
  · contradiction

private lemma outputs_ch_ne {x : Instc d} {w' : Word d x.t} {i : ℕ} {s : Fin d} {r : RowD}
    (hr : r ∈ D4.outputs x w' i s) : r.ch ≠ .fore ∧ r.ch ≠ .stop := by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨by simp [D4.vacant], by simp [D4.vacant]⟩
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨by simp, by simp⟩
  obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · contradiction
  · cases h; exact ⟨by simp, by simp⟩

private lemma vacant_legsEdgeCount (i : ℕ) (s : Fin d) (ch : RowCh) :
    legsEdgeCount (D4.vacant i s ch) = 0 := rfl

private lemma static_of_stopped {L : Plan d} {x : Instc d} {w' : Word d x.t}
    {ij : D4.Span} {q : D4.Inc d}
    (hq : q ∈ D4.stopped L x w' ij) (hs : q.1.isStatic = true) :
    ∃ hi : ij.1 < x.t,
      q = D4.annotate ij.1 none (D4.vacant ij.1 (AH.N.RD8S.slotL (letterAt w' ⟨ij.1, hi⟩)) .stop) := by
  unfold D4.stopped at hq
  dsimp only at hq
  split at hq
  · rename_i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    have ht : r.term = .static := by
      simp only [D4.annotate, RowD.isStatic, Bool.and_eq_true] at hs
      exact of_decide_eq_true hs.1.1.1
    have hr' := static_of_terms hr ht
    refine ⟨hi, congrArg (D4.annotate ij.1 none) ?_⟩
    rw [hr', vacant_legsEdgeCount]
    rfl
  · contradiction

private lemma mem_stopped_vacant (L : Plan d) (x : Instc d) (w : Word d x.t)
    (ij : D4.Span) (hi : ij.1 < x.t) :
    D4.annotate ij.1 none (D4.vacant ij.1 (AH.N.RD8S.slotL (letterAt w ⟨ij.1, hi⟩)) .stop) ∈
      D4.stopped L x w ij := by
  unfold D4.stopped
  dsimp only
  rw [dif_pos hi]
  refine List.mem_map.mpr ⟨_, ?_, rfl⟩
  unfold D4.terms
  exact List.mem_cons_self

private lemma static_of_atSlot {L : Plan d} {x : Instc d} {w' : Word d x.t}
    {wd i : ℕ} {nm : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w' wd i nm s) (hs : q.1.isStatic = true) :
    q = D4.annotate wd nm (D4.vacant i s .fore) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  simp only [D4.annotate, RowD.isStatic, Bool.and_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none] at hs
  obtain ⟨z, hz, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
  have hr' := static_of_terms hr (of_decide_eq_true hs.1.1.1)
  have hz' := static_of_alternatives hz (by rw [hr'] at hs; exact hs.1.1.2)
  subst hz'
  rcases List.mem_cons.mp ha with rfl | ha
  · exact congrArg _ (by rw [hr', vacant_legsEdgeCount]; rfl)
  · have hne := outputs_ch_ne ha
    rw [hr'] at hs
    exact (hs.2.elim (fun h => hne.1 (of_decide_eq_true h)) (fun h => hne.2 (of_decide_eq_true h))).elim

private lemma mem_atSlot_vacant (L : Plan d) (x : Instc d) (w : Word d x.t)
    (wd i : ℕ) (nm : Option (TieName d)) (s : Fin d) :
    D4.annotate wd nm (D4.vacant i s .fore) ∈ D4.atSlot L x w wd i nm s := by
  unfold D4.atSlot
  refine List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨D4.vacant i s .fore,
    List.mem_flatMap.mpr ⟨D4.vacant i s .fore, List.mem_cons_self, List.mem_cons_self⟩,
    List.mem_cons_self⟩, rfl⟩

private lemma static_of_sideMenu {L : Plan d} {x : Instc d} {w' : Word d x.t}
    {h : Replay d x.t} {u : WWord d} {role : Role} {a₀ : Side d} {q : D4.Inc d}
    (hq : q ∈ D4.sideMenu L x w' h u role a₀) (hs : q.1.isStatic = true) :
    ∃ (hi : a₀.piv < x.t) (s : Fin d),
      q = D4.annotate u.s (some ⟨u.hist, u.s, role, false⟩) (D4.vacant a₀.piv s .fore) := by
  unfold D4.sideMenu at hq
  split at hq
  · rename_i hi
    obtain ⟨l, _, hq⟩ := List.mem_flatMap.mp hq
    exact ⟨hi, D2.sideSlot (AH.N.RD8S.slotL (letterAt w' ⟨a₀.piv, hi⟩)) l,
      static_of_atSlot hq hs⟩
  · contradiction

private lemma mem_sideMenu_vacant (L : Plan d) (x : Instc d) (w : Word d x.t)
    (h : Replay d x.t) (u : WWord d) (role : Role) (a₀ : Side d)
    (hi : a₀.piv < x.t) (l : Fin (d - 1))
    (hl : ⟨a₀.piv, hi⟩ ∈ h.src.centered → l = a₀.lab) :
    D4.annotate u.s (some ⟨u.hist, u.s, role, false⟩)
      (D4.vacant a₀.piv (D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨a₀.piv, hi⟩)) l) .fore) ∈
      D4.sideMenu L x w h u role a₀ := by
  unfold D4.sideMenu
  rw [dif_pos hi]
  refine List.mem_flatMap.mpr ⟨l, ?_, mem_atSlot_vacant L x w u.s a₀.piv _ _⟩
  split
  · rename_i hc; simp [hl hc]
  · exact List.mem_finRange l

private lemma replay_slots_eq (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (η : Ω L p x)
    {n : Name L p x} {J : Part d x.t} (hJ : J ∈ fiber L p x n) :
    D9.replay L p x w η false J =
      D9.replay L p x (D9.slots (iv L p x n) w) η (iv L p x n).cls J := by
  have hW := P23.windowed L p x hd hr hg n J hJ
  obtain ⟨l, hl, _, _⟩ := hW.replay
  cases hcls : (iv L p x n).cls with
  | false =>
    unfold D9.replay
    rw [hl]
    have himg : D8.imageSlot x (D9.slots (iv L p x n) w) J.hist.src = D8.imageSlot x w J.hist.src :=
      funext fun β => funext fun u => slots_imageSlot hcls w J.hist.src β u
    simp only [Bool.false_eq_true, ↓reduceIte, himg, slots_physical hcls]
  | true =>
    rw [← P23.RiskD9.replay_D L p x hd hr hg n J hJ hcls w η]
    unfold D9.replay
    rfl

private lemma cover_mask_eq (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hp : P23.PrefixTrace x)
    (w : Word d x.t) (η : Ω L p x) {n : Name L p x} {J : Part d x.t}
    (hJ : J ∈ fiber L p x n) :
    D8.coverFactor L p x w η J = D8.coverFactor L p x (D9.slots (iv L p x n) w) η J := by
  have hW := P23.windowed L p x hd hr hg n J hJ
  let a := iv L p x n
  let W := D9.slots a w
  have hv_eq (j : ℕ) (hj : j ≤ (procTime a).val) :
      SCB25.bareVtx x.P w j = SCB25.bareVtx x.P W j :=
    (P23.mask_vertex hp w j hj).symm
  obtain ⟨v, ht, _⟩ := hW.free
  have hrow_v (q : D4.Inc d) (hq : q ∈ D4.rows J.recd) :
      SCB25.bareVtx x.P w q.1.pos = SCB25.bareVtx x.P W q.1.pos := by
    apply hv_eq
    rcases (hW.rows q hq).2 with h | h
    · exact (hW.mark _ h.2.2).2.le.trans hW.finish
    · exact h.2.2
  have hstr (i : ℕ) (hi : i ∈ J.recd.base.strPiv) (rcv : Option ℕ) :
      D4.stretchFaces L x w rcv i J.recd.base.tmark =
        D4.stretchFaces L x W rcv i J.recd.base.tmark := by
    have hh : J.recd.base.tmark ≤ (procTime a).val := hW.finish
    have hi_le : i ≤ J.recd.base.tmark := (hW.mark i hi).2.le
    unfold D4.stretchFaces
    dsimp only
    congr 1
    · apply List.map_congr_left
      intro k hk
      rw [List.mem_range'_1] at hk
      rw [hv_eq k (by omega)]
    · apply List.map_congr_left
      intro k hk
      rw [List.mem_range'_1] at hk
      have hset : SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1) =
          SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P W) k (k + 1) := by
        unfold SC.Cover.strSet
        congr 1
        · congr 1
          refine List.map_congr_left fun j hj => ?_
          rw [List.mem_range'_1] at hj
          exact hv_eq j (by omega)
        · refine biUnion_congr rfl fun j hj => ?_
          rw [mem_Ico] at hj
          have h1 : SCB25.bareVtx x.P w j = SCB25.bareVtx x.P W j := hv_eq j (by omega)
          have h2 : SCB25.bareVtx x.P w (j + 1) = SCB25.bareVtx x.P W (j + 1) := hv_eq (j + 1) (by omega)
          have h3 : SCB25.bareVtx x.P w (j - 1) = SCB25.bareVtx x.P W (j - 1) := hv_eq (j - 1) (by omega)
          generalize SCB25.bareVtx x.P w j = u1 at h1 ⊢
          generalize SCB25.bareVtx x.P w (j + 1) = u2 at h2 ⊢
          generalize SCB25.bareVtx x.P w (j - 1) = u3 at h3 ⊢
          subst h1 h2 h3; rfl
      rw [hset]
  have hterm : D4.terminalFaces L x w J.recd = D4.terminalFaces L x W J.recd := by
    have hstars (htk : J.recd.base.tkind ≠ .D) (rcv : Option ℕ) :
        D4.stars x w rcv (J.recd.base.term.s, J.recd.base.term.e) =
          D4.stars x W rcv (J.recd.base.term.s, J.recd.base.term.e) := by
      have h2 := (hW.core (hW.terminal htk)).2
      change J.recd.base.term.e + 1 ≤ (procTime a).val at h2
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range'_1] at hk
      dsimp only at hk
      simp only [hv_eq k (by omega)]
    unfold D4.terminalFaces
    dsimp only
    congr 1
    · apply List.flatMap_congr
      intro q hq
      simp only [D4.rowFaces, hrow_v q hq]
    · cases h : J.recd.base.tkind <;> first | rfl | exact hstars (by simp [h]) _
  have hdecl : D4.declarations L x w J.hist J.recd = D4.declarations L x W J.hist J.recd := by
    simp only [D4.declarations, ht, hterm]
    cases h : J.recd.base.strPiv with
    | nil => rfl
    | cons i is => simp only [hstr i (by rw [h]; simp)]
  simp only [D8.coverFactor, tags, D4.tagSets, hdecl]
  rfl

private lemma emit_mask_eq (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hp : P23.PrefixTrace x)
    (w : Word d x.t) (η : Ω L p x) {n : Name L p x} {J : Part d x.t}
    (hJ : J ∈ fiber L p x n) :
    D8.emit L p x w η J = D8.emit L p x (D9.slots (iv L p x n) w) η J := by
  have hW := P23.windowed L p x hd hr hg n J hJ
  let a := iv L p x n
  let W := D9.slots a w
  have hrow_v (q : D4.Inc d) (hq : q ∈ D4.rows J.recd) :
      SCB25.bareVtx x.P w q.1.pos = SCB25.bareVtx x.P W q.1.pos := by
    refine (P23.mask_vertex hp w q.1.pos ?_).symm
    rcases (hW.rows q hq).2 with h | h
    · exact (hW.mark _ h.2.2).2.le.trans hW.finish
    · exact h.2.2
  have he : (emissions x J).map (D5.emEnc x w) = (emissions x J).map (D5.emEnc x W) := by
    apply List.map_congr_left
    intro y hy
    obtain ⟨q, hq, hy⟩ := List.mem_filterMap.mp hy
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hy
    simp only [D5.emEnc, hrow_v q hq]
  simp only [D8.emit, he]
  rfl

private lemma gap_bound_local {L : Plan d} {p : Par} {a : SchedInterval (x.t + 1) (H p x)}
    {r : ℕ} {J : Part d x.t} (hW : P23.Windowed L p a r J)
    {i : ℕ} (hi : i ∈ J.recd.base.strPiv) :
    i + D5.stopGap J.recd.base i ≤ (procTime a).val := by
  have hu := hW.finish
  have hl := (hW.mark i hi).2
  unfold D5.stopGap
  dsimp only
  cases hf : (J.recd.base.strPiv.zip (J.recd.base.strPiv.tail ++ [J.recd.base.tmark])).find?
      (fun z => z.1 == i) with
  | none => simp; omega
  | some z =>
    have hz := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2
    have hh : z.2 ≤ J.recd.base.tmark := by
      rcases List.mem_append.mp hz with h | h
      · exact (hW.mark _ (List.mem_of_mem_tail h)).2.le
      · exact (List.mem_singleton.mp h).le
    simp only [Option.map_some, Option.getD_some]
    omega

private lemma stop_row_match (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hp : P23.PrefixTrace x)
    (hω : 0 ≤ (D6.Grid L p x).omegaK4)
    (w : Word d x.t) (η : Ω L p x) {n : Name L p x} {J : Part d x.t}
    (hJ : J ∈ fiber L p x n) {q : D4.Inc d} (hq : q ∈ D4.rows J.recd)
    (hch : q.1.ch = .stop) (hsucc : D8.successor x w q.1 = true) :
    D8.row L p x w η J.recd q 0 = D9.staticRow L p x (D9.slots (iv L p x n) w) η J.recd q := by
  have hW := P23.windowed L p x hd hr hg n J hJ
  let a := iv L p x n
  let W := D9.slots a w
  change D8.row L p x w η J.recd q 0 = D9.staticRow L p x W η J.recd q
  obtain ⟨ht, hrows⟩ := hW.rows q hq
  rcases hrows with ⟨_, hnm, hi⟩ | ⟨hc, _⟩
  · have hlt : q.1.pos < (procTime a).val := (hW.mark _ hi).2.trans_le hW.finish
    have hslot : slotChron W q.1.pos = slotChron w q.1.pos :=
      P23.mask_slot a w q.1.pos (fun _ => hlt)
    have hsuccW : D8.successor x W q.1 = true := by
      simp only [D8.successor, hslot]; exact hsucc
    simp only [D9.staticRow, hch, hsuccW, ↓reduceIte]
    cases he : D6.index x J.recd q with
    | none => simp [D8.row, he]
    | some idx =>
      have hidx : ∃ (j : Fin (x.t + 1)) (s : Fin d), j.val = q.1.pos ∧ idx = .inr (j, s) := by
        unfold D6.index at he
        obtain ⟨k, _, he⟩ := Option.bind_eq_some_iff.mp he
        rw [hnm] at he
        dsimp only at he
        obtain ⟨j, hj, he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨s, _, he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        refine ⟨j, s, ?_, rfl⟩
        unfold D6.atFin at hj
        split at hj
        · cases hj; rfl
        · contradiction
      obtain ⟨j, s, hj, rfl⟩ := hidx
      have hgb : q.1.pos + D5.stopGap J.recd.base q.1.pos ≤ (procTime a).val :=
        gap_bound_local hW hi
      have hlink : P23.Link x w W j.val (D5.stopGap J.recd.base q.1.pos) :=
        ⟨(P23.mask_vertex hp w _ (by omega)).symm,
         (P23.mask_vertex hp w _ (by omega)).symm,
         fun k hk => (P23.mask_vertex hp w _ (by omega)).symm⟩
      have hb := hlink.before L p η s hω J.recd q.1 hch ht rfl
      simp only [D8.row, he, D8.multiplier, hsucc, hsuccW, ht, reduceCtorEq, ↓reduceIte, hb]
  · rw [hc] at hch; cases hch

private lemma sideIndex_eq_index (L : Plan d) (p : Par) (x : Instc d)
    {n : Name L p x} {J : Part d x.t} (hproj : D7.project (D6.Grid L p x) J = n.val)
    {q : D4.Inc d} {role : Role} {a : TieName d}
    (hnm : q.2.nm = some a) (hrole : a.role = role) :
    D9.sideIndex x n.val role (q.1.pos, q.1.slot) = D6.index x J.recd q := by
  have hcores : n.val.cores.getLast? = some (J.recd.base.term.s, J.recd.base.term.e) := by
    rw [← hproj]
    simp [D7.project]
  unfold D9.sideIndex D6.index
  subst hrole
  rw [hcores, hnm]
  cases q.1.slot with
  | none => rfl
  | some k => rfl

private lemma side_eq_baseline (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (η : Ω L p x)
    {n : Name L p x} {J : Part d x.t} (hJ : J ∈ fiber L p x n)
    {q : D4.Inc d} (hq : q ∈ D4.rows J.recd)
    {role : Role} {a₀ : TieName d} (hnm : q.2.nm = some a₀) (hrole : a₀.role = role)
    (htk : J.recd.base.tkind ≠ .D) (hpos : J.recd.base.term.s ≤ q.1.pos ∧ q.1.pos ≤ J.recd.base.term.e) :
    D9.side L p x w η n role (q.1.pos, q.1.slot) =
      match D6.index x J.recd q with
      | none => 0
      | some idx => (D6.baseline x w L (D6.observed x L p η.1) idx : ℂ) := by
  have hW := P23.windowed L p x hd hr hg n J hJ
  obtain ⟨_, hfits⟩ := (D9.mem_fiber L p x n J).mp hJ
  have hproj := hfits.2.2.1
  unfold D9.side
  rw [sideIndex_eq_index L p x hproj hnm hrole]
  cases hidx : D6.index x J.recd q with
  | none => rfl
  | some idx =>
    dsimp only
    have hterm_s : J.recd.base.first ≤ J.recd.base.term.s := by
      obtain ⟨v, htv, _, hvc⟩ := hW.free
      obtain ⟨l, _, _, hm⟩ := hW.replay
      have hvm : v ∈ words J.hist.work := by
        unfold D4.terminal at htv
        cases he : J.hist.work.getLast? <;> simp [he] at htv
        subst htv
        obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp he
        exact mem_words (by rw [hl']; simp)
      rw [hvc]
      exact (hm v hvm).2.1
    have hterm_e : J.recd.base.term.e = J.recd.base.last := rfl
    have hcore := hW.core (hW.terminal htk)
    have hpt : (procTime (iv L p x n)).val ≤ x.t := Nat.lt_succ_iff.mp (procTime (iv L p x n)).isLt
    obtain ⟨hst, hlen, _, _⟩ := D9.iv_data L p x n
    have hkey : n.val.key = J.recd.key (D6.Grid L p x) := congrArg D7.Numerical.key hproj.symm
    rw [hkey] at hst hlen
    change (iv L p x n).start.val = J.recd.base.first - 1 at hst
    change (iv L p x n).len = J.recd.base.last + L.block.g - 1 + 1 - (J.recd.base.first - 1) at hlen
    unfold D6.index at hidx
    rw [hnm] at hidx
    obtain ⟨k, _, hidx⟩ := Option.bind_eq_some_iff.mp hidx
    obtain ⟨f₁, hf₁, hidx⟩ := Option.bind_eq_some_iff.mp hidx
    obtain ⟨f₂, hf₂, hidx⟩ := Option.bind_eq_some_iff.mp hidx
    obtain ⟨f₃, hf₃, hidx⟩ := Option.bind_eq_some_iff.mp hidx
    obtain ⟨f₄, hf₄, hidx⟩ := Option.bind_eq_some_iff.mp hidx
    cases hidx
    have hv1 : f₁.val = J.recd.base.term.s := by
      unfold D6.atFin at hf₁; split at hf₁ <;> [exact (congrArg Fin.val (Option.some.inj hf₁)).symm; contradiction]
    have hv2 : f₂.val = J.recd.base.term.e + 1 - J.recd.base.term.s := by
      unfold D6.atFin at hf₂; split at hf₂ <;> [exact (congrArg Fin.val (Option.some.inj hf₂)).symm; contradiction]
    have hv3 : f₃.val = q.1.pos - J.recd.base.term.s := by
      unfold D6.atFin at hf₃; split at hf₃ <;> [exact (congrArg Fin.val (Option.some.inj hf₃)).symm; contradiction]
    have hguard : Sum.inl (f₁, f₂, f₃, f₄) ∈ ConcreteD.rowsV d x.t 1 (D0.roles d) ∧
        0 < ConcreteD.Idx13.len (Sum.inl (f₁, f₂, f₃, f₄) : D6.Index d x.t) ∧
        (iv L p x n).start.val ≤ ConcreteD.Idx13.st (Sum.inl (f₁, f₂, f₃, f₄) : D6.Index d x.t) ∧
        ConcreteD.Idx13.st (Sum.inl (f₁, f₂, f₃, f₄) : D6.Index d x.t) +
          ConcreteD.Idx13.len (Sum.inl (f₁, f₂, f₃, f₄) : D6.Index d x.t) ≤
          (iv L p x n).start.val + (iv L p x n).len := by
      simp only [ConcreteD.rowsV, mem_filter, mem_univ, true_and, ConcreteD.Idx13.valid,
        ConcreteD.Idx13.len, ConcreteD.Idx13.st, ConcreteD.Idx13.off, hv1, hv2, hv3]
      omega
    rw [if_pos hguard]

private lemma forall₂_mem_exists {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hr⟩
    · exact ih hx

private lemma sideSlot_injective {n : ℕ} (J : Fin n) : Function.Injective (D2.sideSlot J) := by
  cases n with
  | zero => exact Fin.elim0 J
  | succ n => exact Fin.succAbove_right_injective

private lemma before_fore_static (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : Ω L p x) (I : IRec2 d) {r : RowD} (hc : r.ch = .fore) (ht : r.term = .static)
    (i : D6.Index d x.t) :
    D8.before L p x w η I r i =
      D8.vacancy L p x w η r.pos * (D6.baseline x w L (D6.observed x L p η.1) i : ℂ) := by
  unfold D8.before
  rw [hc, ht]

theorem scalar_eq_localValue (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hp : P23.PrefixTrace x)
    (hω : 0 ≤ (D6.Grid L p x).omegaK4)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x)
    {n : Name L p x} {J : Part d x.t} (hJ : J ∈ fiber L p x n)
    (hdec : [J] ∈ D4.decorate L p x w [J.hist]) :
    D8.scalar L p x w η Q ρ J 0 = localValue Q L p x w ρ n J η := by
  obtain ⟨hJs, hfits⟩ := (D9.mem_fiber L p x n J).mp hJ
  have hW := P23.windowed L p x hd hr hg n J hJ
  obtain ⟨s₀, hs₀, front, hfront, back, hback, hJeq, hrows, hstat⟩ :=
    static_single_decomp L p x hdec hfits.1
  let a := iv L p x n
  let W := D9.slots a w
  have hrep : D8.replayFactor L p x w η Q ρ J =
      (D9.priorityFactor Q J.hist.src w ρ : ℂ) * D9.replay L p x W η a.cls J := by
    rw [P16.ReplayScale.replay, weight_eq_priority hd Q L p x hr hg w ρ hJs hfits.1,
      replay_slots_eq hd L p x hr hg w η hJ]
  have hcov := cover_mask_eq hd L p x hr hg hp w η hJ
  have hemi := emit_mask_eq hd L p x hr hg hp w η hJ
  have hfront_eq : (front.map fun q => D8.row L p x w η J.recd q 0) =
      front.map (D9.staticRow L p x W η J.recd) := by
    apply List.map_congr_left
    intro q hq
    have hq_all : q ∈ D4.rows J.recd := by rw [hrows]; exact List.mem_append_left _ hq
    have hqf : ∃ ij, q ∈ D4.stopped L x w ij :=
      forall₂_mem_exists (List.forall₂_map_right_iff.mp (product_forall_mem hfront)) hq
    obtain ⟨ij, hij⟩ := hqf
    obtain ⟨hi, rfl⟩ := static_of_stopped hij (hstat q (List.mem_append_left _ hq))
    apply stop_row_match hd L p x hr hg hp hω w η hJ hq_all rfl
    simp [D8.successor, D4.annotate, D4.vacant, slotChron, hi, AH.N.RD8S.slotL]
  have hfront_nm : ∀ q ∈ front, q.2.nm = none := by
    intro q hq
    have hqf : ∃ ij, q ∈ D4.stopped L x w ij :=
      forall₂_mem_exists (List.forall₂_map_right_iff.mp (product_forall_mem hfront)) hq
    obtain ⟨ij, hij⟩ := hqf
    obtain ⟨_, rfl⟩ := static_of_stopped hij (hstat q (List.mem_append_left _ hq))
    rfl
  have hvac_eq (q : D4.Inc d) (hq : q ∈ D4.rows J.recd) :
      D8.vacancy L p x w η q.1.pos = D8.vacancy L p x W η q.1.pos := by
    unfold D8.vacancy
    have hv := P23.mask_vertex hp w q.1.pos (by
      rcases (hW.rows q hq).2 with h | h
      · exact (hW.mark _ h.2.2).2.le.trans hW.finish
      · exact h.2.2)
    rw [hv]
  have hback_eq : (back.map fun q => D8.row L p x w η J.recd q 0).prod =
      forecast L p x w n η * (back.map (D9.staticRow L p x W η J.recd)).prod := by
    obtain ⟨v, htv, hvpos, hvcore⟩ := hW.free
    have hproj := hfits.2.2.1
    have hkey : n.val.key = J.recd.key (D6.Grid L p x) := congrArg D7.Numerical.key hproj.symm
    have hsk_kind : J.recd.base.tkind = D4.kind (.wd v) := by
      rw [hJeq]; simp [D4.emit, D4.signed, D4.project, D4.skeleton, htv]
    have hsk_slot : J.recd.base.tslot = s₀ := by
      rw [hJeq]; simp [D4.emit, D4.signed, D4.project, D4.skeleton]
    have hsk_mark : J.recd.base.tmark = D4.mark (.wd v) := by
      rw [hJeq]; simp [D4.emit, D4.signed, D4.project, D4.skeleton, htv]
    have hleaves : n.val.leaves = back.filterMap fun q => q.2.nm.map fun _ => (q.1.pos, q.1.slot) := by
      rw [← hproj]
      simp only [D7.project, hrows, List.filterMap_append]
      have hfnil : (front.filterMap fun q => q.2.nm.map fun _ => (q.1.pos, q.1.slot)) = [] :=
        List.filterMap_eq_nil_iff.mpr fun q hq => by simp [hfront_nm q hq]
      rw [hfnil, List.nil_append]
    unfold D4.terminalRows at hback
    rw [htv] at hback
    dsimp only at hback
    cases hst : v.st with
    | CD i =>
      rw [hst] at hback
      rw [WWord.StPos, hst] at hvpos
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hback
      have hq_all : q ∈ D4.rows J.recd := by rw [hrows]; simp
      have hq_eq := static_of_atSlot hq (hstat q (by simp))
      subst hq_eq
      have hkind : kind L p x n = .D s₀ := by
        simp [kind, hkey, IRec2.key, IRec.nk, hsk_kind, hsk_slot, D4.kind, kindOf, hst, RD4L.toNKind]
      have hproc : (procTime (iv L p x n)).val = i := by
        have hpt := D9.proc_eq L p x n
        rw [hkey] at hpt
        have htk : J.recd.base.tkind = .D := by rw [hsk_kind]; simp [D4.kind, kindOf, hst]
        have hf_le : J.recd.base.first ≤ J.recd.base.tmark := by
          obtain ⟨l, _, _, hm⟩ := hW.replay
          have hvm : v ∈ words J.hist.work := by
            unfold D4.terminal at htv
            cases he : J.hist.work.getLast? <;> simp [he] at htv
            subst htv
            obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp he
            exact mem_words (by rw [hl']; simp)
          have h1 := (hm v hvm).2.1
          rw [hsk_mark]; simp only [D4.mark, hst, WSt.cdPiv, Option.getD_some]
          exact h1.trans hvpos.1
        have hm' : J.recd.base.tmark = i := by rw [hsk_mark]; simp [D4.mark, hst, WSt.cdPiv]
        simp only [IRec2.key, IRec.offS, htk, ↓reduceIte, IRec.padStart, ell0] at hpt
        change (procTime (iv L p x n)).val = J.recd.base.first - 1 + (J.recd.base.tmark - (J.recd.base.first - 1)) at hpt
        omega
      have hi_lt : i < x.t + 1 := hproc ▸ (procTime (iv L p x n)).isLt
      let q₀ : D4.Inc d := D4.annotate i none (D4.vacant i s₀ .fore)
      have hidx : D6.index x J.recd q₀ = some (.inr (⟨i, hi_lt⟩, s₀)) := by
        simp [q₀, D6.index, D4.annotate, D4.vacant, D6.atFin, hi_lt, s₀.isLt]
      have hmult : D8.multiplier x w q₀ =
          1 - (d : ℂ) * (if slotChron w (procTime (iv L p x n)) = some s₀ then 1 else 0) := by
        unfold D8.multiplier D8.successor
        simp only [q₀, D4.annotate, D4.vacant, Option.isNone_none, Bool.true_and, hproc]
        have hopt : ∀ o : Option (Fin d),
            (if decide (Option.map Fin.val o = some s₀.val) = true then (1 : ℂ) - d else 1) =
              1 - (d : ℂ) * (if o = some s₀ then 1 else 0) := by
          intro o
          cases o with
          | none => simp
          | some s' =>
            by_cases hs' : s' = s₀
            · subst hs'; simp
            · have hne : s'.val ≠ s₀.val := fun h => hs' (Fin.ext h)
              simp [hs', hne]
        exact hopt (slotChron w i)
      have hvac : D8.vacancy L p x w η q₀.1.pos = D8.vacancy L p x W η q₀.1.pos := hvac_eq q₀ hq_all
      have hfin : (⟨(procTime (iv L p x n)).val, (procTime (iv L p x n)).isLt⟩ : Fin (x.t + 1)) =
          ⟨i, hi_lt⟩ := Fin.ext hproc
      have hch_eq : q₀.1.ch = .fore := rfl
      have ht_eq : q₀.1.term = .static := rfl
      change ([q₀].map fun q => D8.row L p x w η J.recd q 0).prod =
          forecast L p x w n η * ([q₀].map (D9.staticRow L p x W η J.recd)).prod
      rw [List.map_singleton, List.prod_singleton, List.map_singleton, List.prod_singleton,
        forecast, hkind, bs, D8.row, hidx, hmult, D9.staticRow, hch_eq]
      simp only [ht_eq, reduceCtorEq, ↓reduceIte,
        before_fore_static L p x w η J.recd hch_eq ht_eq,
        D6.Bsl, dif_pos (procTime (iv L p x n)).isLt, hfin, ← hvac]
      ring
    | CP a₀ =>
      rw [hst] at hback
      rw [WWord.StPos, hst] at hvpos
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hback
      have hq_all : q ∈ D4.rows J.recd := by rw [hrows]; simp
      obtain ⟨_, s_q, hq_eq⟩ := static_of_sideMenu hq (hstat q (by simp))
      subst hq_eq
      have htk : J.recd.base.tkind ≠ .D := by rw [hsk_kind]; simp [D4.kind, kindOf, hst]
      have hkind : kind L p x n = .P := by
        simp [kind, hkey, IRec2.key, IRec.nk, hsk_kind, D4.kind, kindOf, hst, RD4L.toNKind]
      have hpos : J.recd.base.term.s ≤ a₀.piv ∧ a₀.piv ≤ J.recd.base.term.e := by
        rw [hvcore]; exact hvpos
      let q₀ : D4.Inc d := D4.annotate v.s (some ⟨v.hist, v.s, .p, false⟩) (D4.vacant a₀.piv s_q .fore)
      have hside := side_eq_baseline hd L p x hr hg w η hJ hq_all (role := .p) rfl rfl htk hpos
      have hvac : D8.vacancy L p x w η q₀.1.pos = D8.vacancy L p x W η q₀.1.pos := hvac_eq q₀ hq_all
      have hmult1 : D8.multiplier x w q₀ = 1 := by
        simp [q₀, D8.multiplier, D4.annotate, D4.vacant]
      have hch_eq : q₀.1.ch = .fore := rfl
      have ht_eq : q₀.1.term = .static := rfl
      have hlv : n.val.leaves = [(q₀.1.pos, q₀.1.slot)] := by
        rw [hleaves]; rfl
      change ([q₀].map fun q => D8.row L p x w η J.recd q 0).prod =
          forecast L p x w n η * ([q₀].map (D9.staticRow L p x W η J.recd)).prod
      rw [List.map_singleton, List.prod_singleton, List.map_singleton, List.prod_singleton,
        forecast, hkind, fore, hkind, hlv, D8.row, D9.staticRow, hch_eq]
      dsimp only
      rw [hside]
      cases hidx : D6.index x J.recd q₀ with
      | none => simp
      | some idx =>
        simp only [hmult1, one_mul, ht_eq, reduceCtorEq, ↓reduceIte,
          before_fore_static L p x w η J.recd hch_eq ht_eq, ← hvac]
        ring
    | CO a₀ b₀ =>
      rw [hst] at hback
      rw [WWord.StPos, hst] at hvpos
      obtain ⟨q₁, hq₁, hback⟩ := List.mem_flatMap.mp hback
      obtain ⟨q₂, hq₂, hback⟩ := List.mem_filterMap.mp hback
      split at hback
      · cases hback
        have hq1_all : q₁ ∈ D4.rows J.recd := by rw [hrows]; simp
        have hq2_all : q₂ ∈ D4.rows J.recd := by rw [hrows]; simp
        obtain ⟨_, s₁, hq1_eq⟩ := static_of_sideMenu hq₁ (hstat q₁ (by simp))
        obtain ⟨_, s₂, hq2_eq⟩ := static_of_sideMenu hq₂ (hstat q₂ (by simp))
        subst hq1_eq hq2_eq
        have htk : J.recd.base.tkind ≠ .D := by rw [hsk_kind]; simp [D4.kind, kindOf, hst]
        have hkind : kind L p x n = .O := by
          simp [kind, hkey, IRec2.key, IRec.nk, hsk_kind, D4.kind, kindOf, hst, RD4L.toNKind]
        have hpos1 : J.recd.base.term.s ≤ a₀.piv ∧ a₀.piv ≤ J.recd.base.term.e := by
          rw [hvcore]; exact ⟨hvpos.2.1, hvpos.2.2.1⟩
        have hpos2 : J.recd.base.term.s ≤ b₀.piv ∧ b₀.piv ≤ J.recd.base.term.e := by
          rw [hvcore]; exact hvpos.2.2.2
        let q₁₀ : D4.Inc d := D4.annotate v.s (some ⟨v.hist, v.s, .oA, false⟩) (D4.vacant a₀.piv s₁ .fore)
        let q₂₀ : D4.Inc d := D4.annotate v.s (some ⟨v.hist, v.s, .oB, false⟩) (D4.vacant b₀.piv s₂ .fore)
        have hside1 := side_eq_baseline hd L p x hr hg w η hJ hq1_all (role := .oA) rfl rfl htk hpos1
        have hside2 := side_eq_baseline hd L p x hr hg w η hJ hq2_all (role := .oB) rfl rfl htk hpos2
        have hvac1 : D8.vacancy L p x w η q₁₀.1.pos = D8.vacancy L p x W η q₁₀.1.pos := hvac_eq q₁₀ hq1_all
        have hvac2 : D8.vacancy L p x w η q₂₀.1.pos = D8.vacancy L p x W η q₂₀.1.pos := hvac_eq q₂₀ hq2_all
        have hmult1 : D8.multiplier x w q₁₀ = 1 := by simp [q₁₀, D8.multiplier, D4.annotate, D4.vacant]
        have hmult2 : D8.multiplier x w q₂₀ = 1 := by simp [q₂₀, D8.multiplier, D4.annotate, D4.vacant]
        have hch1 : q₁₀.1.ch = .fore := rfl
        have hch2 : q₂₀.1.ch = .fore := rfl
        have ht1 : q₁₀.1.term = .static := rfl
        have ht2 : q₂₀.1.term = .static := rfl
        have hlv : n.val.leaves = [(q₁₀.1.pos, q₁₀.1.slot), (q₂₀.1.pos, q₂₀.1.slot)] := by
          rw [hleaves]; rfl
        change ([q₁₀, q₂₀].map fun q => D8.row L p x w η J.recd q 0).prod =
            forecast L p x w n η * ([q₁₀, q₂₀].map (D9.staticRow L p x W η J.recd)).prod
        rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
          List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
          forecast, hkind, fore, hkind, hlv, D8.row, D8.row, D9.staticRow, D9.staticRow,
          hch1, hch2]
        dsimp only
        rw [hside1, hside2]
        cases hidx1 : D6.index x J.recd q₁₀ <;> cases hidx2 : D6.index x J.recd q₂₀ <;>
          simp only [hmult1, hmult2, one_mul, ht1, ht2, reduceCtorEq, ↓reduceIte,
            before_fore_static L p x w η J.recd hch1 ht1,
            before_fore_static L p x w η J.recd hch2 ht2,
            ← hvac1, ← hvac2, zero_mul, mul_zero] <;> ring
      · contradiction
    | U1 _ | U2 _ _ | U3 _ _ => rw [hst] at hback; simp at hback
  unfold D8.scalar localValue D9.multiplier
  rw [hrep, hcov, hemi, hrows, List.map_append, List.prod_append,
    List.map_append, List.prod_append, hfront_eq, hback_eq]
  ring

theorem decorate_of_localValue_ne_zero (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x)
    {n : Name L p x} {J : Part d x.t} (hJ : J ∈ fiber L p x n)
    (hne : localValue Q L p x w ρ n J η ≠ 0) :
    [J] ∈ D4.decorate L p x w [J.hist] := by
  obtain ⟨hJs, hfits⟩ := (D9.mem_fiber L p x n J).mp hJ
  have hW := P23.windowed L p x hd hr hg n J hJ
  obtain ⟨w', hw'⟩ := singles_decorate_exists L p x hJs
  obtain ⟨s₀, hs₀, front, hfront, back, hback, hJeq, hrows, hstat⟩ :=
    static_single_decomp L p x hw' hfits.1
  let a := iv L p x n
  let W := D9.slots a w
  have hmult_ne : D9.multiplier L p x W η a.cls J ≠ 0 := by
    intro h0; apply hne; dsimp only [a, W] at h0; simp [localValue, h0]
  have hrep_ne : D9.replay L p x W η a.cls J ≠ 0 := by
    intro h0; apply hmult_ne; simp [D9.multiplier, h0]
  have hrows_ne : ((D4.rows J.recd).map (D9.staticRow L p x W η J.recd)).prod ≠ 0 := by
    intro h0; apply hmult_ne; simp [D9.multiplier, h0]
  have hfront_w : front ∈ D4.product (D4.stopMenus L x w (D4.skeleton p.R J.hist s₀)) := by
    apply mem_product_of_forall₂
    have hf2 := product_forall_mem hfront
    rw [D4.stopMenus, List.forall₂_map_right_iff] at hf2 ⊢
    have hstep : ∀ (qs : List (D4.Inc d)) (ls : List D4.Span),
        List.Forall₂ (fun q ij => q ∈ D4.stopped L x w' ij) qs ls →
        (∀ q ∈ qs, q ∈ front) →
        List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) qs ls := by
      intro qs ls hfa hsub
      induction hfa with
      | nil => exact .nil
      | @cons q ij qs ls hqij _ ih =>
        refine .cons ?_ (ih fun r hr => hsub r (List.mem_cons_of_mem _ hr))
        have hqf : q ∈ front := hsub q List.mem_cons_self
        have hq_all : q ∈ D4.rows J.recd := by rw [hrows]; exact List.mem_append_left _ hqf
        obtain ⟨hi, rfl⟩ := static_of_stopped hqij (hstat q (List.mem_append_left _ hqf))
        have hq_ne : D9.staticRow L p x W η J.recd
            (D4.annotate ij.1 none (D4.vacant ij.1 (AH.N.RD8S.slotL (letterAt w' ⟨ij.1, hi⟩)) .stop)) ≠ 0 := by
          intro h0; apply hrows_ne
          exact List.prod_eq_zero (List.mem_map.mpr ⟨_, hq_all, h0⟩)
        let q₀ : D4.Inc d := D4.annotate ij.1 none (D4.vacant ij.1 (AH.N.RD8S.slotL (letterAt w' ⟨ij.1, hi⟩)) .stop)
        have hsuccW : D8.successor x W q₀.1 = true := by
          by_contra hf
          apply hq_ne
          change D9.staticRow L p x W η J.recd q₀ = 0
          unfold D9.staticRow
          rw [show q₀.1.ch = .stop from rfl]
          simp [hf]
        have hlt : ij.1 < (procTime a).val := by
          rcases (hW.rows _ hq_all).2 with h | h
          · exact (hW.mark _ h.2.2).2.trans_le hW.finish
          · simp [D4.annotate, D4.vacant] at h
        have hslot : slotChron W ij.1 = slotChron w ij.1 := P23.mask_slot a w ij.1 (fun _ => hlt)
        have heq_slot : AH.N.RD8S.slotL (letterAt w' ⟨ij.1, hi⟩) =
            AH.N.RD8S.slotL (letterAt w ⟨ij.1, hi⟩) := by
          have hs' : Option.map Fin.val (slotChron W q₀.1.pos) = q₀.1.slot :=
            of_decide_eq_true hsuccW
          change Option.map Fin.val (slotChron W ij.1) =
              some (AH.N.RD8S.slotL (letterAt w' ⟨ij.1, hi⟩)).val at hs'
          rw [hslot] at hs'
          simp only [slotChron, dif_pos hi, Option.map_some, Option.some.injEq] at hs'
          exact Fin.ext hs'.symm
        rw [heq_slot]
        exact mem_stopped_vacant L x w ij hi
    exact hstep front _ hf2 (fun _ h => h)
  have hback_w : back ∈ D4.terminalRows L x w J.hist s₀ := by
    obtain ⟨v, htv, _, _⟩ := hW.free
    have hsk_kind : J.recd.base.tkind = D4.kind (.wd v) := by
      rw [hJeq]; simp [D4.emit, D4.signed, D4.project, D4.skeleton, htv]
    have hfront_nm : ∀ q ∈ front, q.2.nm = none := by
      intro q hq
      have hqf : ∃ ij, q ∈ D4.stopped L x w' ij :=
        forall₂_mem_exists (List.forall₂_map_right_iff.mp (product_forall_mem hfront)) hq
      obtain ⟨ij, hij⟩ := hqf
      obtain ⟨_, rfl⟩ := static_of_stopped hij (hstat q (List.mem_append_left _ hq))
      rfl
    have hres_eq : D8.resolved J =
        back.filterMap fun q => if q.2.nm.isSome then q.1.slot else none := by
      unfold D8.resolved
      rw [hrows, List.filterMap_append]
      have hfnil : (front.filterMap fun q => if q.2.nm.isSome then q.1.slot else none) = [] :=
        List.filterMap_eq_nil_iff.mpr fun q hq => by simp [hfront_nm q hq]
      rw [hfnil, List.nil_append]
    unfold D4.terminalRows at hback ⊢
    rw [htv] at hback ⊢
    dsimp only at hback ⊢
    cases hst : v.st with
    | CD i =>
      rw [hst] at hback
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hback
      rw [static_of_atSlot hq (hstat q (by simp))]
      exact List.mem_map.mpr ⟨_, mem_atSlot_vacant L x w i i none s₀, rfl⟩
    | CP a₀ =>
      rw [hst] at hback
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hback
      obtain ⟨hi, s_q, hq_eq⟩ := static_of_sideMenu hq (hstat q (by simp))
      subst hq_eq
      have hcls : a.cls = false := hW.terminal (by rw [hsk_kind]; simp [D4.kind, kindOf, hst])
      have hex_beta : ∃ β : D3.Beta d x.t,
          (D8.sides J.hist).map (D8.imageSlot x w J.hist.src β) = (D8.resolved J).map some := by
        unfold D9.replay at hrep_ne
        rw [hcls] at hrep_ne
        cases hlay : D9.layer L p J.hist with
        | none => simp [hlay] at hrep_ne
        | some l =>
          simp only [hlay, Bool.false_eq_true, ↓reduceIte] at hrep_ne
          have hsum_ne : (∑ β : D3.Beta d x.t,
              if (D8.sides J.hist).map (D8.imageSlot x W J.hist.src β) = (D8.resolved J).map some then
                D9.evaluate J.hist l (D3.physical x W J.hist.src β η.1.1)
              else 0) ≠ 0 := by
            intro h0; apply hrep_ne; simp [h0]
          obtain ⟨β, _, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
          refine ⟨β, ?_⟩
          by_contra hne'
          apply hβ
          have himg : D8.imageSlot x W J.hist.src β = D8.imageSlot x w J.hist.src β :=
            funext fun u => slots_imageSlot hcls w J.hist.src β u
          rw [if_neg (by rw [himg]; exact hne')]
      obtain ⟨β, hβ⟩ := hex_beta
      simp only [D8.sides, htv, hst, D3.keptSides, hres_eq, List.filterMap_cons, List.filterMap_nil,
        D4.annotate, D4.vacant, Option.isSome_some, ↓reduceIte, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] at hβ
      unfold D8.imageSlot at hβ
      rw [dif_pos hi, Option.some.injEq] at hβ
      let l := if ⟨a₀.piv, hi⟩ ∈ J.hist.src.centered then a₀.lab else β ⟨a₀.piv, hi⟩ a₀.lab
      have hs_eq : D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨a₀.piv, hi⟩)) l = s_q := Fin.ext hβ
      rw [← hs_eq]
      exact List.mem_map.mpr ⟨_, mem_sideMenu_vacant L x w J.hist v .p a₀ hi l (fun hc => if_pos hc), rfl⟩
    | CO a₀ b₀ =>
      rw [hst] at hback
      obtain ⟨q₁, hq₁, hback⟩ := List.mem_flatMap.mp hback
      obtain ⟨q₂, hq₂, hback⟩ := List.mem_filterMap.mp hback
      split at hback
      · cases hback
        obtain ⟨hi₁, s₁, hq1_eq⟩ := static_of_sideMenu hq₁ (hstat q₁ (by simp))
        obtain ⟨hi₂, s₂, hq2_eq⟩ := static_of_sideMenu hq₂ (hstat q₂ (by simp))
        subst hq1_eq hq2_eq
        have hcls : a.cls = false := hW.terminal (by rw [hsk_kind]; simp [D4.kind, kindOf, hst])
        have hex_beta : ∃ β : D3.Beta d x.t,
            (D8.sides J.hist).map (D8.imageSlot x w J.hist.src β) = (D8.resolved J).map some := by
          unfold D9.replay at hrep_ne
          rw [hcls] at hrep_ne
          cases hlay : D9.layer L p J.hist with
          | none => simp [hlay] at hrep_ne
          | some l =>
            simp only [hlay, Bool.false_eq_true, ↓reduceIte] at hrep_ne
            have hsum_ne : (∑ β : D3.Beta d x.t,
                if (D8.sides J.hist).map (D8.imageSlot x W J.hist.src β) = (D8.resolved J).map some then
                  D9.evaluate J.hist l (D3.physical x W J.hist.src β η.1.1)
                else 0) ≠ 0 := by
              intro h0; apply hrep_ne; simp [h0]
            obtain ⟨β, _, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
            refine ⟨β, ?_⟩
            by_contra hne'
            apply hβ
            have himg : D8.imageSlot x W J.hist.src β = D8.imageSlot x w J.hist.src β :=
              funext fun u => slots_imageSlot hcls w J.hist.src β u
            rw [if_neg (by rw [himg]; exact hne')]
        obtain ⟨β, hβ⟩ := hex_beta
        simp only [D8.sides, htv, hst, D3.keptSides, hres_eq, List.filterMap_cons, List.filterMap_nil,
          D4.annotate, D4.vacant, Option.isSome_some, ↓reduceIte, List.map_cons, List.map_nil,
          List.cons.injEq, and_true] at hβ
        obtain ⟨hβ₁, hβ₂⟩ := hβ
        unfold D8.imageSlot at hβ₁ hβ₂
        rw [dif_pos hi₁, Option.some.injEq] at hβ₁
        rw [dif_pos hi₂, Option.some.injEq] at hβ₂
        let l₁ := if ⟨a₀.piv, hi₁⟩ ∈ J.hist.src.centered then a₀.lab else β ⟨a₀.piv, hi₁⟩ a₀.lab
        let l₂ := if ⟨b₀.piv, hi₂⟩ ∈ J.hist.src.centered then b₀.lab else β ⟨b₀.piv, hi₂⟩ b₀.lab
        have hs1 : D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨a₀.piv, hi₁⟩)) l₁ = s₁ := Fin.ext hβ₁
        have hs2 : D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨b₀.piv, hi₂⟩)) l₂ = s₂ := Fin.ext hβ₂
        have hpok : D4.pairOK x a₀ b₀ (D4.vacant a₀.piv s₁ .fore) (D4.vacant b₀.piv s₂ .fore) := by
          refine ⟨fun hpiv => ?_, by simp [D4.demand, D4.vacant], by simp [D4.vacant]⟩
          have hk_eq : (⟨a₀.piv, hi₁⟩ : Fin x.t) = ⟨b₀.piv, hi₂⟩ := Fin.ext hpiv
          have hslot_inj : Function.Injective
              (D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨a₀.piv, hi₁⟩))) :=
            sideSlot_injective _
          have hfin_eq : s₁ = s₂ ↔ l₁ = l₂ := by
            rw [← hs1, ← hs2, ← hk_eq]
            exact hslot_inj.eq_iff
          have hl_eq : l₁ = l₂ ↔ a₀.lab = b₀.lab := by
            dsimp only [l₁, l₂]
            rw [← hk_eq]
            by_cases hc : (⟨a₀.piv, hi₁⟩ : Fin x.t) ∈ J.hist.src.centered
            · simp [hc]
            · simp [hc]
          simp only [D4.vacant, Option.some.injEq, Fin.val_inj]
          exact hl_eq.symm.trans hfin_eq.symm
        refine List.mem_flatMap.mpr
          ⟨D4.annotate v.s (some ⟨v.hist, v.s, .oA, false⟩) (D4.vacant a₀.piv s₁ .fore), ?_,
           List.mem_filterMap.mpr
            ⟨D4.annotate v.s (some ⟨v.hist, v.s, .oB, false⟩) (D4.vacant b₀.piv s₂ .fore), ?_, ?_⟩⟩
        · rw [← hs1]; exact mem_sideMenu_vacant L x w J.hist v .oA a₀ hi₁ l₁ (fun hc => if_pos hc)
        · rw [← hs2]; exact mem_sideMenu_vacant L x w J.hist v .oB b₀ hi₂ l₂ (fun hc => if_pos hc)
        · simp [D4.annotate, hpok]
      · contradiction
    | U1 _ | U2 _ _ | U3 _ _ => rw [hst] at hback; simp at hback
  rw [hJeq, emit_word_irrel L x w' w]
  exact static_single_decorate_of L p x hs₀ hfront_w hback_w hstat

end ScalarMatch
end CritFPTAS.CA1V2J.P21.altAgy
end
