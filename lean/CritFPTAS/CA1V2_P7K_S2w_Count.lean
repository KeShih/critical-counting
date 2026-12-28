import CritFPTAS.CA1V2_P7K_S2w_Fibre
import CritFPTAS.CA1V2_P7_alt_kimi_Fibres

/-!
# P7K Step 2, the number of landings

With the frames and the matrix choices fixed, the row choices with a prescribed erasure are
counted row by row: one choice for a matrix or unwired row, and all landings for a demand
row (`card_choices`). A demand at tag `a` has `m_a + n_a − 1` landings (`landings_count`), and
the number of demand rows at `a` is `m_a` (`demand_count`); hence the count is
`P7.choices` (`prod_eq_choices`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S2w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

theorem card_toFinset_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) :
    l.toFinset.card = l.length := by
  rw [List.card_toFinset, List.Nodup.dedup h]

theorem prod_flatMap_nat {α β : Type} (f : α → List β) (g : β → ℕ) (l : List α) :
    ((l.flatMap f).map g).prod = (l.map fun a => ((f a).map g).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih]; rfl

theorem sum_flatMap_nat {α β : Type} (f : α → List β) (g : β → Bool) (l : List α) :
    (l.flatMap f).countP g = (l.map fun a => (f a).countP g).sum := by
  rw [List.countP_flatMap]
  rfl

/-! ## Counting the row choices -/

section Choices
variable {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}

/-- The number of choices of one row with a prescribed erasure. -/
def rowCount (x : Instc d) (w : Word d x.t) (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    (q : D4.Inc d) : ℕ :=
  if D4.demand q.1 = true then (D4.arrows x w ds rs q).toFinset.card else 1

theorem card_row {q a₀ : D4.Inc d} (hq : unw q = q) (ha₀ : a₀ ∈ D4.arrows x w ds rs q) :
    ((D4.arrows x w ds rs q).filter fun a => decide (er a = er a₀)).toFinset.card =
      rowCount x w ds rs q := by
  unfold rowCount
  split
  · rename_i hd
    have hf : (D4.arrows x w ds rs q).filter (fun a => decide (er a = er a₀)) =
        D4.arrows x w ds rs q := by
      apply List.filter_eq_self.mpr
      intro a ha
      rw [(er_arrow hq ha).1 hd, (er_arrow hq ha₀).1 hd]
      simp
    rw [hf]
  · rename_i hd
    have hd' : D4.demand q.1 = false := by simpa using hd
    have hf : (D4.arrows x w ds rs q).filter (fun a => decide (er a = er a₀)) =
        (D4.arrows x w ds rs q).filter (fun a => decide (a = a₀)) := by
      apply List.filter_congr
      intro a ha
      rw [(er_arrow hq ha).2 hd', (er_arrow hq ha₀).2 hd']
    rw [hf]
    have : ((D4.arrows x w ds rs q).filter (fun a => decide (a = a₀))).toFinset = {a₀} := by
      ext b
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨ha₀, rfl⟩
    rw [this, Finset.card_singleton]

theorem forall₂_and_mem {α β : Type} {R : α → β → Prop} {P : β → Prop} {u : List α} {l : List β}
    (h : List.Forall₂ R u l) (hP : ∀ b ∈ l, P b) : List.Forall₂ (fun a b => R a b ∧ P b) u l := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons ⟨hab, hP _ List.mem_cons_self⟩
      (ih (fun b hb => hP b (List.mem_cons_of_mem _ hb)))

theorem card_frame {F : D4.Frame d x.t} (hb : ∀ q ∈ D4.rows F.recd, unw q = q)
    {qs₀ : List (D4.Inc d)} (hq₀ : qs₀ ∈ AQ x w ds rs F) :
    ((AQ x w ds rs F).filter fun qs => decide (qs.map er = qs₀.map er)).toFinset.card =
      ((D4.rows F.recd).map (rowCount x w ds rs)).prod := by
  have hl : (qs₀.map er).length = ((D4.rows F.recd).map (D4.arrows x w ds rs)).length := by
    rw [List.length_map]; exact product_length_eq hq₀
  have h1 := card_filter_product er ((D4.rows F.recd).map (D4.arrows x w ds rs)) (qs₀.map er) hl
  have h2 : List.zipWith (fun l b => (l.filter fun a => decide (er a = b)).toFinset.card)
      ((D4.rows F.recd).map (D4.arrows x w ds rs)) (qs₀.map er) =
      (D4.rows F.recd).map (rowCount x w ds rs) := by
    rw [zipWith_map_left, zipWith_map_right]
    refine zipWith_eq_map_of_forall₂ (R := fun a q => a ∈ D4.arrows x w ds rs q ∧ unw q = q) _ _ ?_
      (forall₂_and_mem (forall₂_arrows hq₀) hb)
    intro q a h
    exact card_row h.2 h.1
  unfold AQ
  rw [h1, h2]

theorem card_all {fs : List (D4.Frame d x.t)} (hb : ∀ F ∈ fs, ∀ q ∈ D4.rows F.recd, unw q = q)
    {qss₀ : List (List (D4.Inc d))} (hq₀ : List.Forall₂ (fun qs F => qs ∈ AQ x w ds rs F) qss₀ fs) :
    ((D4.product (fs.map (AQ x w ds rs))).filter fun qss =>
        decide (qss.map (·.map er) = qss₀.map (·.map er))).toFinset.card =
      ((rsOf fs).map (rowCount x w ds rs)).prod := by
  have hl : (qss₀.map (·.map er)).length = (fs.map (AQ x w ds rs)).length := by
    rw [List.length_map, List.length_map]; exact hq₀.length_eq
  have h1 := card_filter_product (fun qs : List (D4.Inc d) => qs.map er) (fs.map (AQ x w ds rs))
    (qss₀.map (·.map er)) hl
  have h2 : List.zipWith (fun l b => (l.filter fun a => decide (a.map er = b)).toFinset.card)
      (fs.map (AQ x w ds rs)) (qss₀.map (·.map er)) =
      fs.map (fun F => ((D4.rows F.recd).map (rowCount x w ds rs)).prod) := by
    rw [zipWith_map_left, zipWith_map_right]
    refine zipWith_eq_map_of_forall₂ (R := fun qs F => qs ∈ AQ x w ds rs F ∧
      ∀ q ∈ D4.rows F.recd, unw q = q) _ _ ?_ (forall₂_and_mem hq₀ hb)
    intro F qs₀ h
    exact card_frame h.2 h.1
  rw [h1, h2, rsOf, prod_flatMap_nat]

/-! ## Landings are distinct -/

theorem nodup_landings {q : D4.Inc d} {a : Key x.V} :
    ∀ {ds : List (D4.Declaration x.V)}, (ds.map D4.Declaration.id).Nodup →
      (ds.filterMap (D4.land x w q a)).Nodup
  | [], _ => List.nodup_nil
  | D :: ds, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.filterMap_cons]
    cases hD : D4.land x w q a D with
    | none => exact nodup_landings hn.2
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hb => ?_, nodup_landings hn.2⟩
      obtain ⟨D', hD', hb'⟩ := List.mem_filterMap.mp hb
      obtain ⟨-, f, n, -, -, rfl⟩ := land_some hD
      obtain ⟨-, f', n', -, -, he⟩ := land_some hb'
      have hid : D.id = D'.id := by
        have := congrArg (fun z : D4.Inc d => z.1.decl) he
        simp only [landed, Option.some.injEq] at this
        exact this
      exact hn.1 (hid ▸ List.mem_map_of_mem hD')

theorem rowCount_demand {q : D4.Inc d} (hd : D4.demand q.1 = true)
    (hn : (ds.map D4.Declaration.id).Nodup) :
    rowCount x w ds rs q = (D4.arrows x w ds rs q).length := by
  unfold rowCount
  rw [if_pos hd]
  apply card_toFinset_nodup
  rw [arrows_demand hd]
  split
  · exact nodup_landings hn
  · exact List.nodup_nil

theorem rowCount_other {q : D4.Inc d} (hd : D4.demand q.1 = false) :
    rowCount x w ds rs q = 1 := by
  unfold rowCount
  rw [if_neg (by simp [hd])]

end Choices

/-! ## The tags of a demand -/

theorem tagOf_mem {x : Instc d} {r : RowD} {a : Key x.V} (h : D4.tagOf x r = some a) :
    a ∈ D7.tagKeys x := by
  unfold D4.tagOf at h
  unfold D7.tagKeys
  split at h
  · obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · cases h

theorem tagOf_isSome {x : Instc d} {r : RowD} (ht : TagOK x r) (hd : D4.demand r = true) :
    ∃ a, D4.tagOf x r = some a := by
  have hch : r.ch = .phys ∨ r.ch = .aux := by simpa [D4.demand] using hd
  unfold D4.tagOf
  rcases hch with hc | hc
  · obtain ⟨z, hz, -⟩ := ht.phys hc
    rw [hc, hz]
    exact ⟨_, rfl⟩
  · obtain ⟨e, he, -⟩ := ht.aux hc
    rw [hc, he]
    exact ⟨_, rfl⟩

theorem tagOf_none {x : Instc d} {r : RowD} (hd : D4.demand r = false) : D4.tagOf x r = none := by
  cases h : D4.tagOf x r with
  | none => rfl
  | some a => rw [tagOf_some_demand h] at hd; cases hd

/-- A product over a list regrouped by the tags in a finite set. -/
theorem prod_map_eq_prod_pow_sub {α κ : Type} [DecidableEq κ] (S : Finset κ) (key : α → Option κ)
    (hS : ∀ a k, key a = some k → k ∈ S) (g : κ → ℕ) : ∀ l : List α,
    (l.map fun a => ((key a).map g).getD 1).prod =
      ∏ k : {k // k ∈ S}, g k.val ^ (l.countP fun a => decide (key a = some k.val))
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_eq_prod_pow_sub S key hS g l]
    simp only [List.countP_cons]
    rw [show (∏ k : {k // k ∈ S}, g k.val ^ ((l.countP fun a => decide (key a = some k.val)) +
        if decide (key a = some k.val) = true then 1 else 0)) =
        (∏ k : {k // k ∈ S}, g k.val ^ (l.countP fun a => decide (key a = some k.val))) *
          ∏ k : {k // k ∈ S}, g k.val ^ (if decide (key a = some k.val) = true then 1 else 0) by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => pow_add _ _ _]
    rw [mul_comm]
    congr 1
    cases hk : key a with
    | none => simp
    | some k₀ =>
      simp only [Option.map_some, Option.getD_some]
      rw [Finset.prod_eq_single ⟨k₀, hS a k₀ hk⟩]
      · simp
      · intro k _ hne
        have : ¬ (some k₀ = some k.val) := fun h => hne (Subtype.ext (Option.some.inj h).symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ## The declared sets of the frames: (iii) and (iv) -/

theorem count_identity {x : Instc d} (l : List (D4.Declaration x.V)) (wd : ℕ) (a : Key x.V)
    (hsub : ∀ D ∈ l, D.demands ⊆ D.whole) :
    l.countP (fun D => decide ((wd ≠ D.owner ∨ D.str = true) ∧ a ∈ D.whole)) +
      l.countP (fun D => decide (¬(wd ≠ D.owner ∨ D.str = true) ∧ a ∈ D.whole)) =
    l.countP (fun D => decide (a ∈ D.demands)) + l.countP (fun D => decide (a ∈ D.whole \ D.demands)) := by
  induction l with
  | nil => rfl
  | cons D l ih =>
    simp only [List.countP_cons]
    have ih' := ih (fun D' hD' => hsub D' (List.mem_cons_of_mem _ hD'))
    have hD := hsub D List.mem_cons_self
    by_cases hw : a ∈ D.whole <;> by_cases hdm : a ∈ D.demands <;>
      by_cases hg : (wd ≠ D.owner ∨ D.str = true)
    all_goals first
      | exact absurd (hD hdm) hw
      | (have hs : (a ∈ D.whole \ D.demands) ↔ (a ∈ D.whole ∧ a ∉ D.demands) := Finset.mem_sdiff
         simp only [hw, hdm, hg, hs, and_true, true_and, and_false, false_and, not_true_eq_false,
           not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, and_self]
         omega)

section Tags
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem excluded_one {fs : List (D4.Frame d x.t)} (hfr : ∀ F ∈ fs, FrameOK x F)
    (hnd : (fs.map fun F => F.recd.base.tmark).Nodup) {F : D4.Frame d x.t} (hF : F ∈ fs)
    {q : D4.Inc d} (hq : q ∈ D4.rows F.recd) {a : Key x.V} (ha : D4.tagOf x q.1 = some a) :
    (dsOf x w L fs).countP
      (fun D => decide (¬(q.2.wd ≠ D.owner ∨ D.str = true) ∧ a ∈ D.whole)) = 1 := by
  have hd := tagOf_some_demand ha
  have hch : q.1.ch ≠ .stop := by intro h; simp [D4.demand, h] at hd
  have hwd : q.2.wd = F.recd.base.tmark := (hfr F hF).wd q hq hch
  obtain ⟨u, hu⟩ := (hfr F hF).term q hq hch
  unfold dsOf
  rw [sum_flatMap_nat]
  refine (sum_eq_of_key_nodup (fun F' : D4.Frame d x.t => F'.recd.base.tmark)
    (fun F' => (D4.declarations L x w F'.hist F'.recd).countP
      (fun D => decide (¬(q.2.wd ≠ D.owner ∨ D.str = true) ∧ a ∈ D.whole))) hnd hF ?_).trans ?_
  · intro F' hF' hne
    rw [List.countP_eq_zero]
    intro D hD
    have ho := ((decls_ids L x w F'.hist F'.recd).1 D hD).1
    simp only [decide_eq_true_eq, not_and, not_or, not_not]
    intro h _
    exact absurd (ho.symm.trans (h.1.symm.trans hwd)) hne
  · rw [decls_eq, backD_wd L x w hu, List.countP_append]
    have h0 : (frontD L x w F.recd).countP
        (fun D => decide (¬(q.2.wd ≠ D.owner ∨ D.str = true) ∧ a ∈ D.whole)) = 0 := by
      rw [List.countP_eq_zero]
      intro D hD
      have := (front_facts L x w hD).str
      simp [this]
    rw [h0, zero_add, List.countP_cons, List.countP_nil, zero_add]
    have hmemB : backW L x w F.recd u ∈ D4.declarations L x w F.hist F.recd := by
      rw [decls_eq, backD_wd L x w hu]
      exact List.mem_append_right _ List.mem_cons_self
    have hdem : a ∈ (backW L x w F.recd u).demands := by
      simp only [backW, List.mem_toFinset, List.mem_filterMap]
      exact ⟨q.1, (List.of_mem_zip hq).1, ha⟩
    have hw : a ∈ (backW L x w F.recd u).whole := decls_demands L x w (hfr F hF).len hmemB hdem
    have hown : (backW L x w F.recd u).owner = F.recd.base.tmark := rfl
    have hstr : (backW L x w F.recd u).str = false := rfl
    simp [hown, hstr, hwd, hw]

theorem landings_count {fs : List (D4.Frame d x.t)} (hfr : ∀ F ∈ fs, FrameOK x F)
    (hnd : (fs.map fun F => F.recd.base.tmark).Nodup) {F : D4.Frame d x.t} (hF : F ∈ fs)
    {q : D4.Inc d} (hq : q ∈ D4.rows F.recd) {a : Key x.V} (ha : D4.tagOf x q.1 = some a)
    (rs : List (D4.Inc d)) :
    (D4.arrows x w (dsOf x w L fs) rs q).length =
      P7.expAt x a Prod.fst ((dsOf x w L fs).map D4.Declaration.tags) +
        P7.expAt x a Prod.snd ((dsOf x w L fs).map D4.Declaration.tags) - 1 := by
  have hd := tagOf_some_demand ha
  rw [P7.altKimi.arrows_length_of_demand x w q a _ rs hd ha]
  have hex := excluded_one L x w hfr hnd hF hq ha
  have hsub : ∀ D ∈ dsOf x w L fs, D.demands ⊆ D.whole := by
    intro D hD
    obtain ⟨F', hF', hD'⟩ := List.mem_flatMap.mp hD
    exact decls_demands L x w (hfr F' hF').len hD'
  have hid := count_identity (dsOf x w L fs) q.2.wd a hsub
  have hm : P7.expAt x a Prod.fst ((dsOf x w L fs).map D4.Declaration.tags) =
      (dsOf x w L fs).countP (fun D => decide (a ∈ D.demands)) := by
    unfold P7.expAt; rw [List.countP_map]; rfl
  have hn : P7.expAt x a Prod.snd ((dsOf x w L fs).map D4.Declaration.tags) =
      (dsOf x w L fs).countP (fun D => decide (a ∈ D.whole \ D.demands)) := by
    unfold P7.expAt; rw [List.countP_map]; rfl
  rw [hm, hn]
  omega

theorem frame_demands {F : D4.Frame d x.t} (hfr : FrameOK x F) (a : Key x.V) :
    (D4.rows F.recd).countP (fun q => decide (D4.tagOf x q.1 = some a)) =
      (D4.declarations L x w F.hist F.recd).countP (fun D => decide (a ∈ D.demands)) := by
  rw [decls_eq, List.countP_append]
  have h0 : (frontD L x w F.recd).countP (fun D => decide (a ∈ D.demands)) = 0 := by
    rw [List.countP_eq_zero]; intro D hD; simp [(front_facts L x w hD).dem]
  rw [h0, zero_add]
  cases ht : D4.terminal F.hist with
  | ob lo hi att =>
    have h1 : (backD L x w F.hist F.recd).countP (fun D => decide (a ∈ D.demands)) = 0 := by
      rw [List.countP_eq_zero]; intro D hD; simp [(backD_ob L x w ht hD).dem]
    rw [h1, List.countP_eq_zero]
    intro q hq
    have hst : q.1.ch = .stop := by
      by_contra hc
      obtain ⟨u, hu⟩ := hfr.term q hq hc
      rw [ht] at hu; cases hu
    simp [D4.tagOf, hst]
  | wd u =>
    rw [backD_wd L x w ht, List.countP_cons, List.countP_nil, zero_add]
    have hle := hfr.tag a
    have hiff : a ∈ (backW L x w F.recd u).demands ↔ ∃ q ∈ D4.rows F.recd, D4.tagOf x q.1 = some a := by
      simp only [backW, List.mem_toFinset, List.mem_filterMap]
      rw [← rows_fst hfr.len]
      constructor
      · rintro ⟨r, hr, hra⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact ⟨q, hq, hra⟩
      · rintro ⟨q, hq, hqa⟩
        exact ⟨q.1, List.mem_map_of_mem hq, hqa⟩
    by_cases hex : ∃ q ∈ D4.rows F.recd, D4.tagOf x q.1 = some a
    · have hpos : 0 < (D4.rows F.recd).countP (fun q => decide (D4.tagOf x q.1 = some a)) := by
        obtain ⟨q, hq, hqa⟩ := hex
        exact List.countP_pos_iff.mpr ⟨q, hq, by simpa using hqa⟩
      have hmem := hiff.mpr hex
      simp only [hmem, decide_true, ↓reduceIte]
      omega
    · have hz : (D4.rows F.recd).countP (fun q => decide (D4.tagOf x q.1 = some a)) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq hqa
        exact hex ⟨q, hq, by simpa using hqa⟩
      have hmem : a ∉ (backW L x w F.recd u).demands := fun h => hex (hiff.mp h)
      simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hz

theorem demand_count {fs : List (D4.Frame d x.t)} (hfr : ∀ F ∈ fs, FrameOK x F) (a : Key x.V) :
    (rsOf fs).countP (fun q => decide (D4.tagOf x q.1 = some a)) =
      (dsOf x w L fs).countP (fun D => decide (a ∈ D.demands)) := by
  unfold rsOf dsOf
  rw [sum_flatMap_nat, sum_flatMap_nat]
  congr 1
  exact List.map_congr_left (fun F hF => frame_demands L x w (hfr F hF) a)

/-- The number of row choices is `P7.choices` of the declared sets. -/
theorem prod_eq_choices {fs : List (D4.Frame d x.t)} (hfr : ∀ F ∈ fs, FrameOK x F)
    (hnd : (fs.map fun F => F.recd.base.tmark).Nodup)
    (hids : ((dsOf x w L fs).map D4.Declaration.id).Nodup) (rs : List (D4.Inc d)) :
    ((rsOf fs).map (rowCount x w (dsOf x w L fs) rs)).prod =
      P7.choices x ((dsOf x w L fs).map D4.Declaration.tags) := by
  have hrow : ∀ q ∈ rsOf fs, rowCount x w (dsOf x w L fs) rs q =
      ((D4.tagOf x q.1).map fun a => P7.expAt x a Prod.fst ((dsOf x w L fs).map D4.Declaration.tags) +
        P7.expAt x a Prod.snd ((dsOf x w L fs).map D4.Declaration.tags) - 1).getD 1 := by
    intro q hq
    obtain ⟨F, hF, hqF⟩ := List.mem_flatMap.mp hq
    cases hd : D4.demand q.1
    · rw [rowCount_other hd, tagOf_none hd]
      rfl
    · obtain ⟨a, ha⟩ := tagOf_isSome ((hfr F hF).row q hqF).tag hd
      rw [rowCount_demand hd hids, ha, Option.map_some, Option.getD_some]
      exact landings_count L x w hfr hnd hF hqF ha rs
  rw [List.map_congr_left hrow]
  rw [prod_map_eq_prod_pow_sub (D7.tagKeys x) (fun q => D4.tagOf x q.1) (fun q a h => tagOf_mem h) _
    (rsOf fs)]
  unfold P7.choices
  apply Finset.prod_congr rfl
  intro a _
  congr 1
  rw [demand_count L x w hfr a.val]
  unfold P7.expAt; rw [List.countP_map]; rfl

end Tags

end CritFPTAS.CA1V2J.P7K.S2w
