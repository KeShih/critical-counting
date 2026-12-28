import CritFPTAS.CA1V2_P7K_S6_g_5
import CritFPTAS.CA1V2_P7K_S6_f_Arms
import CritFPTAS.CA1V2_P7K_S6_b
import CritFPTAS.CA1V2_P7K_S3w_Struct
import CritFPTAS.CA1V2_P7K_S4_b_Parts

/-!
# Incidence options and their identifiers

Adapted from CA1V2_P7_alt_agy_R_K10_Group.lean:36–511 for the frozen incidence lists.
Source projection.md:134–169.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open ConcreteC (vEnc vDec)
open AH.N.RD8S (slotL)
open P7K.S6.F6 (vEnc_inj map_vEnc_inj dart_inj undart_dart)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option pp.maxSteps 800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1. `Nodup` of `D4.outputs`, `labelsAt`, `atSlotL`, and `optList` -/

section OptNodup

variable {d m : ℕ} (x : Instc d) (w : Word d x.t)

theorem nodup_flatMap_of_disj {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append']
    refine ⟨hf a List.mem_cons_self,
      ih hl' (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun a₁ h1 a₂ h2 hne => hdisj a₁ (List.mem_cons_of_mem _ h1) a₂ (List.mem_cons_of_mem _ h2) hne),
      ?_⟩
    intro b hb₁ hb₂
    obtain ⟨a₂, ha₂, hb₂'⟩ := List.mem_flatMap.mp hb₂
    have hne : a ≠ a₂ := fun he => ha (he ▸ ha₂)
    exact hdisj a List.mem_cons_self a₂ (List.mem_cons_of_mem _ ha₂) hne b hb₁ hb₂'

theorem nodup_filterMap_of_inj {α β : Type*} {l : List α} {f : α → Option β}
    (hl : l.Nodup) (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none =>
      exact ih hl' fun a₁ h1 a₂ h2 b hf1 hf2 =>
        hinj a₁ (List.mem_cons_of_mem _ h1) a₂ (List.mem_cons_of_mem _ h2) b hf1 hf2
    | some b =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hl' fun a₁ h1 a₂ h2 b' hf1 hf2 =>
        hinj a₁ (List.mem_cons_of_mem _ h1) a₂ (List.mem_cons_of_mem _ h2) b' hf1 hf2⟩
      intro hb
      obtain ⟨a₂, ha₂, hfa₂⟩ := List.mem_filterMap.mp hb
      have heq := hinj a List.mem_cons_self a₂ (List.mem_cons_of_mem _ ha₂) b hfa hfa₂
      exact ha (heq ▸ ha₂)

theorem inputs_nodup (i : ℕ) (s : Fin d) (z : x.V) : (D4.inputs x w i s z).Nodup := by
  unfold D4.inputs
  rw [List.nodup_append']
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.nodup_toList _).map ?_
    intro a b h; exact congrArg Prod.fst h
  · refine nodup_filterMap_of_inj (P7K.S6.F6.arms_nodup x w i s true) ?_
    intro p₁ _ p₂ _ et h1 h2
    cases hr1 : p₁.reverse with
    | nil => simp [hr1] at h1
    | cons v₁ t₁ =>
      cases t₁ with
      | nil => simp [hr1] at h1
      | cons a₁ t₁' =>
        simp only [hr1] at h1
        split_ifs at h1 with hm1
        cases hr2 : p₂.reverse with
        | nil => simp [hr2] at h2
        | cons v₂ t₂ =>
          cases t₂ with
          | nil => simp [hr2] at h2
          | cons a₂ t₂' =>
            simp only [hr2] at h2
            split_ifs at h2 with hm2
            have heq := Option.some.inj (h1.trans h2.symm)
            have hleg : p₁.map vEnc = p₂.map vEnc := (List.cons.inj (congrArg Prod.snd heq)).1
            exact map_vEnc_inj x hleg
  · intro a ha hb
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hb
    cases hr : p.reverse with
    | nil => simp [hr] at hp
    | cons v t =>
      cases t with
      | nil => simp [hr] at hp
      | cons a' t' =>
        simp only [hr] at hp
        split_ifs at hp with hm
        cases hp

theorem outputs_nodup (i : ℕ) (s : Fin d) : (D4.outputs x w i s).Nodup := by
  unfold D4.outputs
  refine nodup_flatMap_of_disj (P7K.S6.F6.arms_nodup x w i s false) ?_ ?_
  · intro path _
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hmem
      rcases List.mem_cons.mp hq with heq | hq
      · have := congrArg RowD.ch heq; simp [D4.vacant] at this
      · obtain ⟨⟨e, test⟩, _, he⟩ := List.mem_filterMap.mp hq
        by_cases hhhe : q = e <;> simp only [hhhe, ↓reduceIte] at he <;> try contradiction
        have := congrArg RowD.ch (Option.some.inj he); simp [D4.vacant] at this
    · refine nodup_flatMap_of_disj (Finset.nodup_toList _) ?_ ?_
      · intro q _
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          obtain ⟨⟨e, test⟩, _, he⟩ := List.mem_filterMap.mp hmem
          by_cases hhhe : q = e <;> simp only [hhhe, ↓reduceIte] at he <;> try contradiction
          have := congrArg RowD.ch (Option.some.inj he); simp at this
        · refine nodup_filterMap_of_inj (inputs_nodup x w i s _) ?_
          intro ⟨e₁, t₁⟩ _ ⟨e₂, t₂⟩ _ r h1 h2
          by_cases hhh1 : q = e₁ <;> simp only [hhh1, ↓reduceIte] at h1 <;> try contradiction
          by_cases hhh2 : q = e₂ <;> simp only [hhh2, ↓reduceIte] at h2 <;> try contradiction
          have heq := Option.some.inj (h1.trans h2.symm)
          have hio := congrArg RowD.matIO heq
          have hlegs := congrArg RowD.legs heq
          simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hio hlegs
          exact Prod.ext (dart_inj x hio.2) hlegs.2
      · intro q₁ _ q₂ _ hne r h1 h2
        have hph : ∀ q : D8.Dart x, ∀ (r : RowD),
            r ∈ ({ (D4.vacant i s .phys) with
                site := some (vEnc (path.getLast?.getD x.P.root)),
                legs := [path.map vEnc],

                ch := .aux, phase := some (D4.dart q), tag := some (Nat.pair 1 (D4.dart q)) } ::
              ((D4.inputs x w i s (path.getLast?.getD x.P.root)).filterMap fun ⟨e, test⟩ =>
                if q = e then none else some
                  { (D4.vacant i s .phys) with
                    site := some (vEnc (path.getLast?.getD x.P.root)),
                    legs := path.map vEnc :: test,
                    tag := none, ch := .mat, phase := some (D4.dart q),
                    matIO := some (D4.dart q, D4.dart e) })) →
            r.phase = some (D4.dart q) := by
          intro q r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · rfl
          · obtain ⟨⟨e, test⟩, _, he⟩ := List.mem_filterMap.mp hr
            by_cases hhhe : q = e <;> simp only [hhhe, ↓reduceIte] at he <;> try contradiction
            cases he; rfl
        have hp1 := hph q₁ r h1
        have hp2 := hph q₂ r h2
        exact hne (dart_inj x (Option.some.inj (hp1.symm.trans hp2)))
  · intro p₁ _ p₂ _ hne r h1 h2
    have hhead : ∀ p : List x.V, ∀ (r : RowD),
        r ∈ (let z := p.getLast?.getD x.P.root
          let leg := p.map vEnc
          let phys := { D4.vacant i s .phys with
            site := some (vEnc z), legs := [leg], tag := some (Nat.pair 0 (vEnc z)) }
          phys :: ((SC.Cover.incTags x.P.GS z).toList.flatMap fun q =>
            let aux := { phys with
              ch := .aux, phase := some (D4.dart q), tag := some (Nat.pair 1 (D4.dart q)) }
            aux :: ((D4.inputs x w i s z).filterMap fun ⟨e, test⟩ =>
              if q = e then none else some
                { aux with ch := .mat, matIO := some (D4.dart q, D4.dart e), tag := none, legs := leg :: test }))) →
        r.legs.head? = some (p.map vEnc) := by
      intro p r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hr
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · obtain ⟨⟨e, test⟩, _, he⟩ := List.mem_filterMap.mp hq
          by_cases hhhe : q = e <;> simp only [hhhe, ↓reduceIte] at he <;> try contradiction
          cases he; rfl
    have hh1 := hhead p₁ r h1
    have hh2 := hhead p₂ r h2
    exact hne (map_vEnc_inj x (Option.some.inj (hh1.symm.trans hh2)))

theorem labelsAt_nodup (i : ℕ) (s : Fin d) : (S6.labelsAt x w i s).Nodup := by
  unfold S6.labelsAt
  rw [List.nodup_cons]
  refine ⟨fun hmem => (outputs_ch x hmem).1 rfl, outputs_nodup x w i s⟩

theorem atSlotL_nodup (wd i : ℕ) (nm : Option (TieName d)) (s : Fin d) :
    (S6.atSlotL x w wd i nm s).Nodup := by
  unfold S6.atSlotL
  refine (labelsAt_nodup x w i s).map ?_
  intro a b h; exact congrArg Prod.fst h

theorem atSlotL_ch_ne_stop {wd i : ℕ} {nm : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ S6.atSlotL x w wd i nm s) : q.1.ch ≠ .stop := by
  obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hq
  rcases List.mem_cons.mp hlab with rfl | hlab
  · exact fun h => by cases h
  · exact (outputs_ch x hlab).2

theorem optList_nodup {r : Replay d x.t} {js : List (Option ℕ)} (k : Inc r) :
    (optList x w r js k).Nodup := by
  cases k with
  | inl k =>
    simp only [optList, S6.sideMenuL]
    split
    · refine (nodup_flatMap_of_disj ?_ (fun l _ => atSlotL_nodup x w _ _ _ _) ?_).filter _
      · split_ifs
        · exact List.nodup_singleton _
        · exact List.nodup_finRange _
      · intro l₁ _ l₂ _ hne q hq₁ hq₂
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq₁
        obtain ⟨b, hb, he⟩ := List.mem_map.mp hq₂
        have hab : b = a := congrArg Prod.fst he
        subst b
        exact hne (P7K.S4.sideSlot_inj _ (Fin.ext (Option.some.inj
          ((labelsAt_props x w ha).2.symm.trans (labelsAt_props x w hb).2))))
    · simp
  | inr k =>
    simp only [optList]
    rw [List.nodup_append']
    refine ⟨?_, ?_, ?_⟩
    · refine nodup_flatMap_of_disj (List.nodup_finRange d) (fun s _ => atSlotL_nodup x w _ _ _ s) ?_
      intro s₁ _ s₂ _ hne q hq₁ hq₂
      obtain ⟨lab₁, hl₁, he₁⟩ := List.mem_map.mp hq₁
      obtain ⟨lab₂, hl₂, he₂⟩ := List.mem_map.mp hq₂
      have h1 : q.1.slot = some s₁.val := by rw [← he₁]; exact (labelsAt_props x w hl₁).2
      have h2 : q.1.slot = some s₂.val := by rw [← he₂]; exact (labelsAt_props x w hl₂).2
      exact hne (Fin.ext (Option.some.inj (h1.symm.trans h2)))
    · unfold S6.stoppedL; split_ifs <;> simp
    · intro q hq hq'
      obtain ⟨s, _, hqs⟩ := List.mem_flatMap.mp hq
      have hne := atSlotL_ch_ne_stop x w hqs
      unfold S6.stoppedL at hq'
      split_ifs at hq' with hlt
      · rw [List.mem_singleton.mp hq'] at hne; exact hne rfl
      · simp at hq'

end OptNodup

/-! ## Section 3. `wordTags` and incidence layout of a grouping `bs` -/

section Layout

variable {d m : ℕ}

/-- Tagged incidences of a word in row-generation order. -/
def wordTags (v : WWord d) : List ((WWord d × Role × Side d) ⊕ WWord d) :=
  match v.st with
  | .CO a b => [.inl (v, .oA, a), .inl (v, .oB, b)]
  | .CP a => [.inl (v, .p, a)]
  | .CD _ => [.inr v]
  | _ => []

theorem filterMap_left_wordTags : ∀ (ws : List (WWord d)),
    (ws.flatMap wordTags).filterMap Sum.getLeft? = sideIncs ws
  | [] => rfl
  | v :: ws => by
    rw [List.flatMap_cons, List.filterMap_append, filterMap_left_wordTags ws]
    unfold sideIncs; rw [List.flatMap_cons]
    congr 1
    unfold wordTags; cases v.st <;> rfl

theorem filterMap_right_wordTags : ∀ (ws : List (WWord d)),
    (ws.flatMap wordTags).filterMap Sum.getRight? = dirIncs ws
  | [] => rfl
  | v :: ws => by
    rw [List.flatMap_cons, List.filterMap_append, filterMap_right_wordTags ws]
    unfold dirIncs; rw [List.filter_cons]
    cases hs : v.st <;> simp [hs, wordTags, WSt.cdPiv]

theorem wordTags_nodup (ws : List (WWord d)) (hnd : ws.Nodup) :
    (ws.flatMap wordTags).Nodup := by
  refine nodup_flatMap_of_disj hnd (fun v _ => ?_) (fun v₁ _ v₂ _ hne z h1 h2 => ?_)
  · cases hs : v.st <;> simp [hs, wordTags]
  · let owner : (WWord d × Role × Side d) ⊕ WWord d → WWord d := Sum.elim Prod.fst id
    have hv : ∀ (v : WWord d) z, z ∈ wordTags v → owner z = v := by
      intro v z hz; cases hst : v.st <;> simp [wordTags, hst] at hz
      · rcases hz with rfl | rfl <;> rfl
      · subst hz; rfl
      · subst hz; rfl
    exact hne ((hv v₁ z h1).symm.trans (hv v₂ z h2))

theorem sideIncs_nodup (ws : List (WWord d)) (hnd : ws.Nodup) :
    (sideIncs ws).Nodup := by
  rw [← filterMap_left_wordTags]
  refine nodup_filterMap_of_inj (wordTags_nodup ws hnd) ?_
  intro a₁ _ a₂ _ b h1 h2
  cases a₁ <;> cases a₂ <;> simp at h1 h2
  subst h1 h2; rfl

end Layout

/-! ## Section 2. Fixed injective `ridOf`, `wdOf`, and matrix-row invariants on `optList` -/

section RidAndProps

variable {d m : ℕ}

/-- Fixed incidence identifier `rid` of `k : Inc r` (independent of option choice). -/
def ridOf (x : Instc d) (r : Replay d x.t) : Inc r → ℕ
  | .inl k =>
    let z := (sideIncs (words r.work)).get k
    z.2.2.piv * (d + 5) + D4.roleNo z.2.1
  | .inr k =>
    pivOf ((dirIncs (words r.work)).get k) * (d + 5)

theorem ridOf_inj (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hfin : r ∈ finals L p x (permanents x.P w)) :
    Function.Injective (ridOf x r) := by
  have hfin' : r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := hfin
  have hinv := (P3.layer_valid p x L w hR hg hfin').1
  have hnd := words_nodup L p x w hR hg hfin

  have hdiv : ∀ (p₁ p₂ c₁ c₂ : ℕ), c₁ < d + 5 → c₂ < d + 5 →
      p₁ * (d + 5) + c₁ = p₂ * (d + 5) + c₂ → p₁ = p₂ ∧ c₁ = c₂ := by
    intro p₁ p₂ c₁ c₂ h1 h2 heq
    have hq := congrArg (· / (d + 5)) heq
    have hm := congrArg (· % (d + 5)) heq
    rw [Nat.add_comm (p₁ * _), Nat.add_comm (p₂ * _),
      Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at hq
    rw [Nat.add_comm (p₁ * _), Nat.add_comm (p₂ * _),
      Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    exact ⟨hq, hm⟩
  have hword_piv : ∀ (v : WWord d), v ∈ words r.work →
      (∀ (ro : Role) (a : Side d), (v, ro, a) ∈ sideIncs (words r.work) → a.piv ∈ Icc v.s v.e) ∧
      (v ∈ dirIncs (words r.work) → pivOf v ∈ Icc v.s v.e) := by
    intro v hv
    have hpos := (hinv.pos v hv).2
    unfold WWord.StPos at hpos
    refine ⟨fun ro a hm => ?_, fun hd' => ?_⟩
    · obtain ⟨v₀, _, hvv, hcases⟩ := mem_sideIncs hm
      change v = v₀ at hvv; subst v₀
      rcases hcases with ⟨a', b', hst, hab⟩ | ⟨a', hst, _, hza⟩
      · rw [hst] at hpos
        dsimp only at hab; rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact mem_Icc.mpr ⟨hpos.2.1, hpos.2.2.1⟩
        · exact mem_Icc.mpr ⟨hpos.2.2.2.1, hpos.2.2.2.2⟩
      · rw [hst] at hpos; dsimp only at hza; rw [hza]; exact mem_Icc.mpr hpos
    · have hcd := (List.mem_filter.mp hd').2
      cases hst : v.st <;> simp [hst, WSt.cdPiv] at hcd
      rw [hst] at hpos; apply mem_Icc.mpr; simpa [pivOf, hst, WSt.cdPiv] using hpos
  have hrole_lt : ∀ ro : Role, 1 ≤ D4.roleNo ro ∧ D4.roleNo ro ≤ 3 := fun ro => by
    cases ro <;> simp [D4.roleNo]
  intro k₁ k₂ heq
  cases k₁ with
  | inl k₁ =>
    cases k₂ with
    | inl k₂ =>
      simp only [ridOf] at heq
      set z₁ := (sideIncs (words r.work)).get k₁
      set z₂ := (sideIncs (words r.work)).get k₂
      have h1 := hrole_lt z₁.2.1; have h2 := hrole_lt z₂.2.1
      obtain ⟨hpiv_eq, hro_eq⟩ := hdiv _ _ _ _ (by omega) (by omega) heq
      have hz₁_m : z₁ ∈ sideIncs (words r.work) := List.get_mem _ k₁
      have hz₂_m : z₂ ∈ sideIncs (words r.work) := List.get_mem _ k₂
      obtain ⟨v₁, hv₁, hvv₁, _⟩ := mem_sideIncs hz₁_m
      obtain ⟨v₂, hv₂, hvv₂, _⟩ := mem_sideIncs hz₂_m
      have hp₁ := (hword_piv v₁ hv₁).1 z₁.2.1 z₁.2.2 (by rw [← hvv₁]; exact hz₁_m)
      have hp₂ := (hword_piv v₂ hv₂).1 z₂.2.1 z₂.2.2 (by rw [← hvv₂]; exact hz₂_m)
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        rcases words_sep L p x w hR hg hfin hv₁ hv₂ hne with hlt | hlt
        · have hp1 := mem_Icc.mp hp₁; have hp2 := mem_Icc.mp hp₂; omega
        · have hp1 := mem_Icc.mp hp₁; have hp2 := mem_Icc.mp hp₂; omega
      have hro : z₁.2.1 = z₂.2.1 := by
        cases h1' : z₁.2.1 <;> cases h2' : z₂.2.1 <;> simp [D4.roleNo, h1', h2'] at hro_eq ⊢
      have he : z₁.1 = z₂.1 := hvv₁.trans (hv_eq.trans hvv₂.symm)
      have hz : z₁.2.2 = z₂.2.2 := by
        obtain ⟨v, _, h₁, hc₁⟩ := mem_sideIncs hz₁_m
        obtain ⟨v', _, h₂, hc₂⟩ := mem_sideIncs hz₂_m
        have hv : v = v' := h₁.symm.trans (he.trans h₂)
        rw [← hv] at hc₂
        rcases hc₁ with ⟨a, b, hst, (⟨hA, hB⟩|⟨hA,hB⟩)⟩ | ⟨a,hst,hA,hB⟩ <;>
          rw [hst] at hc₂ <;> simp [← hro, hA, hB] at hc₂ <;> first | exact hB.trans hc₂ | exact hB.trans hc₂.symm
      exact congrArg Sum.inl ((List.Nodup.get_inj_iff (sideIncs_nodup _ hnd)).mp
        (Prod.ext he (Prod.ext hro hz)))
    | inr k₂ =>
      simp only [ridOf] at heq
      have h1 := hrole_lt ((sideIncs (words r.work)).get k₁).2.1
      have h2 := (hdiv _ _ _ 0 (by omega) (by omega) (heq.trans (Nat.add_zero _).symm)).2
      omega
  | inr k₁ =>
    cases k₂ with
    | inl k₂ =>
      simp only [ridOf] at heq
      have h2 := hrole_lt ((sideIncs (words r.work)).get k₂).2.1
      have h1 := (hdiv _ _ 0 _ (by omega) (by omega) ((Nat.add_zero _).trans heq)).2
      omega
    | inr k₂ =>
      simp only [ridOf] at heq
      have hpiv_eq := (hdiv _ _ 0 0 (by omega) (by omega) (((Nat.add_zero _).trans heq).trans (Nat.add_zero _).symm)).1
      set v₁ := (dirIncs (words r.work)).get k₁
      set v₂ := (dirIncs (words r.work)).get k₂
      have hv₁_d : v₁ ∈ dirIncs (words r.work) := List.get_mem _ k₁
      have hv₂_d : v₂ ∈ dirIncs (words r.work) := List.get_mem _ k₂
      have hv₁ : v₁ ∈ words r.work := (List.mem_filter.mp hv₁_d).1
      have hv₂ : v₂ ∈ words r.work := (List.mem_filter.mp hv₂_d).1
      have hp₁ := (hword_piv v₁ hv₁).2 hv₁_d
      have hp₂ := (hword_piv v₂ hv₂).2 hv₂_d
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        rcases words_sep L p x w hR hg hfin hv₁ hv₂ hne with hlt | hlt
        · have hp1 := mem_Icc.mp hp₁; have hp2 := mem_Icc.mp hp₂; omega
        · have hp1 := mem_Icc.mp hp₁; have hp2 := mem_Icc.mp hp₂; omega
      have hdnd : (dirIncs (words r.work)).Nodup := hnd.filter _
      exact congrArg Sum.inr ((List.Nodup.get_inj_iff hdnd).mp hv_eq)

theorem outputs_mat_props (x : Instc d) {w : Word d x.t} {j : ℕ} {s : Fin d} {lab : RowD}
    (hlab : lab ∈ D4.outputs x w j s) (hm : lab.ch = .mat) :
    ∃ q e : D8.Dart x, q ≠ e ∧ lab.matIO = some (D4.dart q, D4.dart e) := by
  unfold D4.outputs at hlab
  obtain ⟨path, _, hl⟩ := List.mem_flatMap.mp hlab
  rcases List.mem_cons.mp hl with rfl | hl
  · simp [D4.vacant] at hm
  · obtain ⟨q, _, hl⟩ := List.mem_flatMap.mp hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp at hm
    · obtain ⟨⟨e, test⟩, _, hl⟩ := List.mem_filterMap.mp hl
      by_cases hqe : q = e
      · simp [hqe] at hl
      · simp only [hqe, ↓reduceIte, Option.some.injEq] at hl
        subst hl; exact ⟨q, e, hqe, rfl⟩

/-- Key invariants on every option `q ∈ optList x w r js k`. -/
theorem opt_props (x : Instc d) (w : Word d x.t) {r : Replay d x.t} {js : List (Option ℕ)}
    (k : Inc r) {q : D4.Inc d} (hq : q ∈ optList x w r js k) :
    q.2.rid = ridOf x r k ∧ q.2.wd = wdOf x r k ∧
      q.1.tgt = none ∧ q.2.out = .none ∧ q.2.rcv = none ∧
      (q.1.ch = .mat → ∃ a e : D8.Dart x, a ≠ e ∧ q.1.matIO = some (D4.dart a, D4.dart e) ∧
        outRow x q = a ∧ inRow x q = e) := by
  have hat : ∀ (wd piv : ℕ) (nm : Option (TieName d)) (s : Fin d) (q : D4.Inc d),
      q ∈ S6.atSlotL x w wd piv nm s →
      q.2.rid = piv * (d + 5) + (nm.map fun n => D4.roleNo n.role).getD 0 ∧
      q.2.wd = wd ∧ q.1.tgt = none ∧ q.2.out = .none ∧ q.2.rcv = none ∧
      (q.1.ch = .mat → ∃ a e : D8.Dart x, a ≠ e ∧ q.1.matIO = some (D4.dart a, D4.dart e) ∧
        outRow x q = a ∧ inRow x q = e) := by
    intro wd piv nm s q hq
    obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hq
    have hp := (labelsAt_props x w hlab).1
    refine ⟨by simp [D4.annotate, hp], rfl, ?_, rfl, rfl, fun hm => ?_⟩
    · rcases List.mem_cons.mp hlab with rfl | hlab
      · rfl
      · unfold D4.outputs at hlab
        obtain ⟨path, _, hl⟩ := List.mem_flatMap.mp hlab
        rcases List.mem_cons.mp hl with rfl | hl
        · rfl
        · obtain ⟨q', _, hl⟩ := List.mem_flatMap.mp hl
          rcases List.mem_cons.mp hl with rfl | hl
          · rfl
          · obtain ⟨⟨e, test⟩, _, hl⟩ := List.mem_filterMap.mp hl
            by_cases hqe : q' = e <;> simp [hqe] at hl
            subst hl; rfl
    · rcases List.mem_cons.mp hlab with rfl | hlab
      · simp [D4.annotate, D4.vacant] at hm
      · obtain ⟨a, e, hne, hio⟩ := outputs_mat_props x hlab hm
        exact ⟨a, e, hne, hio, by simp [outRow, D4.annotate, hio, undart_dart],
          by simp [inRow, D4.annotate, hio, undart_dart]⟩
  cases k with
  | inl k =>
    unfold optList at hq
    have hmenu := (List.mem_filter.mp hq).1
    unfold S6.sideMenuL at hmenu
    split at hmenu
    · obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp hmenu
      simpa [ridOf, wdOf] using hat _ _ _ _ q hl
    · simp at hmenu
  | inr k =>
    unfold optList at hq
    rcases List.mem_append.mp hq with h1 | h2
    · obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp h1
      simpa [ridOf, wdOf] using hat _ _ _ _ q hs
    · unfold S6.stoppedL at h2
      split at h2
      · rw [List.mem_singleton.mp h2]
        refine ⟨by simp [D4.annotate, D4.vacant, ridOf], rfl, rfl, rfl, rfl, fun hm => by
          simp [D4.annotate, D4.vacant] at hm⟩
      · simp at h2

/-- Every admissible `(J, π, c)` is fixed-point-free on `J` (since `outRow ≠ inRow`). -/
theorem adm_no_fixed (x : Instc d) (w : Word d x.t) {r : Replay d x.t} {js : List (Option ℕ)}
    {J : Finset (Inc r)} {π : Equiv.Perm J} {c : Choice x w r js}
    (hA : Adm (fun k => (optList x w r js k).length)
      (fun k o => isMatRow ((optList x w r js k).get o))
      (fun k o => outRow x ((optList x w r js k).get o))
      (fun k o => inRow x ((optList x w r js k).get o)) J π c) :
    ∀ a : J, π a ≠ a := by
  intro ⟨k, hk⟩ hfix
  have hmat : (rowAt x w c k).1.ch = .mat := by
    have := (hA.1 k).mp hk; simpa [isMatRow, rowAt] using this
  obtain ⟨a, e, hne, _, hout, hin⟩ := (opt_props x w k (List.get_mem _ (c k))).2.2.2.2.2 hmat
  have hio := hA.2.2 k hk
  rw [hfix] at hio

  exact hne (hout.symm.trans (hio.symm.trans hin))

end RidAndProps

end CritFPTAS.CA1V2J.P7K.S6.G.CX
