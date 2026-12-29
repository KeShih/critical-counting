import CritFPTAS.CA1V2_P16K_P3a_cx_Majorant
import CritFPTAS.CA1V2_P16K_P2_cx
import CritFPTAS.CA1V2_P16_alt_agy_OptFore

/-!
# Time sites needed for errors and matrix collisions

In the time gas a dart can be discarded unless some time-disjoint
partner uses it. A simultaneous pair requires four disjoint pads,
even if only one of its darts is shared. A nonempty stretch and a
self-hit each need room for two words.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P3acx
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy altAgy.DartHardCore Classical
set_option maxHeartbeats 220000
set_option maxRecDepth 4096

section Prune
variable {ι D Ω : Type} [DecidableEq ι] [DecidableEq D]
  (F : Ω → Finset ι) (Q : Ω → Finset D)

/-- Darts with a potential rival on the complement of the time support. -/
def contested (γ : Ω) : Finset D :=
  (Q γ).filter fun q => ∃ β, Disjoint (F γ) (F β) ∧ q ∈ Q β

omit [DecidableEq ι] [DecidableEq D] in
lemma contested_sub (γ : Ω) : contested F Q γ ⊆ Q γ := filter_subset _ _

omit [DecidableEq ι] [DecidableEq D] in
lemma adm_contested (A : Finset Ω) (U : Finset ι) :
    DartAdm F (contested F Q) ∅ U A ↔ DartAdm F Q ∅ U A := by
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨fun γ hγ => ⟨(h γ hγ).1, disjoint_empty_right _⟩, ?_⟩
    intro γ hγ β hβ hne
    obtain ⟨hf, hq⟩ := hp hγ hβ hne
    exact ⟨hf, disjoint_left.mpr fun {q} h₁ h₂ => disjoint_left.mp hq
      (mem_filter.mpr ⟨h₁, β, hf, h₂⟩) (mem_filter.mpr ⟨h₂, γ, hf.symm, h₁⟩)⟩
  · rintro ⟨h, hp⟩
    refine ⟨fun γ hγ => ⟨(h γ hγ).1, disjoint_empty_right _⟩, ?_⟩
    intro γ hγ β hβ hne
    obtain ⟨hf, hq⟩ := hp hγ hβ hne
    exact ⟨hf, hq.mono (contested_sub F Q γ) (contested_sub F Q β)⟩

omit [DecidableEq ι] [DecidableEq D] in
lemma prune [DecidableEq Ω] (P : Finset Ω) (w : Ω → ℂ) :
    dartPartSum P F (contested F Q) w ∅ = dartPartSum P F Q w ∅ := by
  funext U
  unfold dartPartSum
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [mem_filter, adm_contested]

end Prune

section Concrete
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "g₀" => (PhiConst2.g (Plan.block L₀))
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "F₀" => (cutOptF hd Q ε h p x w)
local notation "Q₀" => (cutOptQ hd Q ε h p x w)
local notation "C₀" => (contested F₀ Q₀)

/-- Sites left for pads after removing the end buffers and permanent obstacles. -/
def space (g : ℕ) : Finset ℕ := Icc g (x.t - 2) \ obsOf g (permanents x.P w)

local notation "U₀" => (space x w g₀)

lemma space_le {g : ℕ} (hg : 1 ≤ g) : (space x w g).card ≤ x.t - (g + 1) := by
  refine (card_le_card (show space x w g ⊆ Icc g (x.t - 2) from sdiff_subset)).trans ?_
  rw [Nat.card_Icc]
  omega

lemma pad_subset (γ : Γ) (i : Fin γ.1.1.2.length) :
    let I := (D4.placed γ.1.1.2 i).base
    I.pad (L₀).block.toV1 ⊆ U₀ ∩ ((F₀ γ).image Fin.val) := by
  have hv := (P2cx.placed_valid hd Q ε h p x w γ).2
  have hg : 1 ≤ g₀ := le_trans (by decide : 1 ≤ 2) (two_le_plan_g hd Q ε h)
  obtain ⟨h1,h2,h3⟩ := P2cx.bounds hg hv γ.2.1 i
  have ho := (hv.1 _ (List.get_mem γ.1.1.2 i)).2.2
  rw [if_neg (P2cx.nonwall γ.2.1 (List.get_mem γ.1.1.2 i))] at ho
  intro I j hj
  have hpad : (D4.placed γ.1.1.2 i).base.first - 1 ≤ j ∧
      j ≤ (D4.placed γ.1.1.2 i).base.last + g₀ - 1 := mem_Icc.mp hj
  have hbounds : g₀ ≤ j ∧ j ≤ x.t - 2 := by omega
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr hbounds, disjoint_left.mp ho hj⟩, ?_⟩
  refine mem_image.mpr ⟨⟨j,by omega⟩, ?_, rfl⟩
  exact (W2.mem_footprint_iff L₀ _ _).mpr ⟨_, List.get_mem γ.1.1.2 i,
    mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_union_left _ hj)⟩)⟩

lemma pad_size (γ : Γ) (i : Fin γ.1.1.2.length) :
    let I := (D4.placed γ.1.1.2 i).base
    (I.pad (L₀).block.toV1).card = g₀ + 1 + (I.last - I.first) := by
  have hv := (P2cx.placed_valid hd Q ε h p x w γ).2
  have hg : 1 ≤ g₀ := le_trans (by decide : 1 ≤ 2) (two_le_plan_g hd Q ε h)
  obtain ⟨h1,h2,h3⟩ := P2cx.bounds hg hv γ.2.1 i
  change (Icc ((D4.placed γ.1.1.2 i).base.first - 1)
    ((D4.placed γ.1.1.2 i).base.last + g₀ - 1)).card = _
  rw [Nat.card_Icc]
  omega

lemma pair_size (γ : Γ) {i j : Fin γ.1.1.2.length} (hne : i ≠ j) :
    2 * (g₀ + 1) ≤ (U₀ ∩ (F₀ γ).image Fin.val).card := by
  have hv := (P2cx.placed_valid hd Q ε h p x w γ).2
  have hp := hv.2.2.1 i (mem_univ _) j (mem_univ _) hne
  refine le_trans ?_ (card_le_card (union_subset
    (pad_subset hd Q ε h p x w γ i) (pad_subset hd Q ε h p x w γ j)))
  rw [card_union_of_disjoint hp, pad_size, pad_size]
  omega

lemma dart_size (γ : Γ) {q : D8.Dart x} (hq : q ∈ Q₀ γ) :
    2 * (g₀ + 1) ≤ (U₀ ∩ (F₀ γ).image Fin.val).card := by
  obtain ⟨i,e,he,hch,-⟩ := P2cx.row_of_dart hq
  obtain ⟨j,hne,-⟩ := P2cx.receiver (P2cx.placed_valid hd Q ε h p x w γ).2 he hch
  exact pair_size hd Q ε h p x w γ hne

private lemma two_pairs {t k : ℕ} {A B : Finset (Fin t)} {U : Finset ℕ}
    (hdj : Disjoint A B) (ha : 2*k ≤ (U ∩ A.image Fin.val).card)
    (hb : 2*k ≤ (U ∩ B.image Fin.val).card) : 4*k ≤ U.card := by
  have hs : Disjoint (A.image Fin.val) (B.image Fin.val) := by
    refine disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨k, hk, he⟩ := mem_image.mp hk
    exact disjoint_left.mp hdj hi ((Fin.ext he : k = i) ▸ hk)
  have hh : ((U ∩ A.image Fin.val) ∪ (U ∩ B.image Fin.val)).card ≤ U.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint (hs.mono inter_subset_right inter_subset_right)] at hh
  omega

private lemma prune_small {t k : ℕ} {Ω D : Type}
    (F : Ω → Finset (Fin t)) (Q : Ω → Finset D) (U : Finset ℕ)
    (hQ : ∀ γ, ∀ {q}, q ∈ Q γ → 2 * k ≤ (U ∩ (F γ).image Fin.val).card)
    (ht : U.card < 4 * k) (γ : Ω) : contested F Q γ = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨h₁,β,hdj,h₂⟩ := mem_filter.mp hq
  exact ht.not_ge (two_pairs hdj (hQ γ h₁) (hQ β h₂))

theorem contested_empty (ht : (U₀).card < 4 * (g₀ + 1)) (γ : Γ) : C₀ γ = ∅ :=
  prune_small (k := g₀ + 1) F₀ Q₀ U₀ (dart_size hd Q ε h p x w) ht γ

lemma space_small (k : ℕ) (hk : 0 < k) (ht : x.t < (k+1) * (g₀ + 1)) :
    (U₀).card < k * (g₀ + 1) := by
  have hh := space_le x w (le_trans (by decide : 1 ≤ 2) (two_le_plan_g hd Q ε h))
  rw [Nat.add_mul, one_mul] at ht
  have : 0 < k * (g₀ + 1) := by positivity
  omega

lemma no_pair (ht : (U₀).card < 2 * (g₀ + 1)) (γ : Γ)
    (i j : Fin γ.1.1.2.length) : i = j := by
  by_contra hne
  exact ht.not_ge ((pair_size hd Q ε h p x w γ hne).trans (card_le_card inter_subset_left))

/-- The first word of a nonempty stretch and the terminal word are
separated in the original replay, before splitting into parts. -/
lemma stretch_span (hr : 1 ≤ p.R) (γ : Γ) {I : Part d x.t} (hi : I ∈ γ.1.1.2)
    (hs : I.recd.base.str ≠ []) :
    I.recd.base.first + g₀ < I.recd.base.last := by
  obtain ⟨⟨hn,hsp⟩,-⟩ := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
  have hnw := P2cx.nonwall γ.2.1 hi
  obtain ⟨v,_,he,hstr,hterm,_⟩ := P12.split_marks hsp hi hnw
  obtain ⟨_,l,r,hseg⟩ := P21.split_segment hsp hi hnw
  rw [he] at hseg
  have hv := (P3.layer_valid p x L₀ w hr (two_le_plan_g hd Q ε h)
    (P21.Slice.final_mem hn)).1
  have hh := P3.separated hv.gap hv.lohi
  have ho := hv.lohi
  rw [hseg] at hh ho
  have hb := (List.pairwise_append.mp (List.pairwise_append.mp hh).1).2.1
  rw [List.pairwise_map] at hb
  cases hu : D4.stretch I.hist with
  | nil => simp [hstr,hu] at hs
  | cons u us =>
    rw [hu] at hb ho hstr
    have huv : u.e + g₀ < v.s := (List.pairwise_cons.mp hb).1 v (by simp)
    have hu' : u.s ≤ u.e := ho (.wd u) (by simp)
    have hv' : v.s ≤ v.e := ho (.wd v) (by simp)
    rw [IRec.first, hstr, IRec.last, hterm]
    change u.s + g₀ < v.e
    omega

lemma no_stretch (hr : 1 ≤ p.R) (ht : (U₀).card < 2 * (g₀ + 1))
    (γ : Γ) {I : Part d x.t} (hi : I ∈ γ.1.1.2) : I.recd.base.str = [] := by
  by_contra hs
  have hg := stretch_span hd Q ε h p x w hr γ hi hs
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  have hh := card_le_card ((pad_subset hd Q ε h p x w γ i).trans inter_subset_left)
  rw [pad_size] at hh
  change (D4.placed γ.1.1.2 i).base.first + g₀ < (D4.placed γ.1.1.2 i).base.last at hg
  omega

lemma no_short (hr : 1 ≤ p.R) (ht : (U₀).card < 2 * (g₀ + 1))
    (γ : Γ) {I : Part d x.t} (hi : I ∈ γ.1.1.2) {q : D4.Inc d}
    (hq : q ∈ D4.rows I.recd) : D4.short q.1 = false := by
  have hs := no_stretch hd Q ε h p x w hr ht γ hi
  have hv := (P2cx.placed_valid hd Q ε h p x w γ).2
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  have hrow : q.1 ∈ (D4.placed γ.1.1.2 i).base.rows := (List.of_mem_zip hq).1
  by_contra hn
  have hc : q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat := by
    cases he : q.1.ch <;> simp [D4.short,he] at hn ⊢
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp
    (hv.2.2.2.2.1 i (mem_univ _) _ hrow hc)
  have hmem : k ∈ (D4.placed γ.1.1.2 i).base.tgts :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hrow,hk⟩)
  obtain ⟨j,_,hj⟩ := hv.2.2.2.2.2.1 i (mem_univ _) k hmem
  rw [no_pair hd Q ε h p x w ht γ j i] at hj
  exact (hv.2.1 i (mem_univ _) q hq (hk.trans (congrArg some hj.symm))).2 hs

theorem short_empty (hr : 1 ≤ p.R) (ht : (U₀).card < 2 * (g₀ + 1)) :
    shortOrMultiOptComps hd Q ε h p x w = ∅ := by
  refine eq_empty_of_forall_notMem fun γ hγ => ?_
  rcases (mem_filter.mp hγ).2 with hl | ⟨I,hi,q,hq,hs⟩
  · have := no_pair hd Q ε h p x w ht γ ⟨0, by omega⟩ ⟨1, by omega⟩
    exact Nat.zero_ne_one (congrArg Fin.val this)
  · rw [no_short hd Q ε h p x w hr ht γ hi hq] at hs
    contradiction


/-- A terminal row that is not a short row can only be a forecast.
The only correction menu at a forecast is N16. -/
lemma terminal_ne_link {L : Plan d} {wd i : ℕ} {nm : Option (TieName d)} {s : Fin d}
    {q : D4.Inc d} (hq : q ∈ D4.atSlot L x w wd i nm s) (hs : D4.short q.1 = false)
    (g k : ℕ) : q.1.term ≠ .u4E g k := by
  unfold D4.atSlot at hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨r₁,h₁,h₂⟩ := List.mem_flatMap.mp hr
  obtain ⟨r₀,h₀,h₁⟩ := List.mem_flatMap.mp h₁
  change D4.short r = false at hs
  change r.term ≠ _
  have hch := (terms_ch' L x w s nm.isNone 0 h₂).trans (alternatives_ch' x.t nm.isNone h₁)
  rcases List.mem_cons.mp h₀ with rfl | hout
  · have halt : D4.alternatives x.t nm.isNone (D4.vacant i s .fore) =
        [D4.vacant i s .fore] := by cases nm <;> rfl
    rw [halt] at h₁
    rcases List.mem_singleton.mp h₁ with rfl
    unfold D4.terms at h₂
    dsimp only at h₂
    rcases List.mem_cons.mp h₂ with rfl | h₂
    · intro he; cases he
    rcases List.mem_append.mp h₂ with hc | hc
    · rcases List.mem_append.mp hc with hj | hn
      · split at hj
        · cases hj
        rcases List.mem_singleton.mp hj with rfl
        intro he; cases he
      · obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hn
        rcases List.mem_cons.mp hl with rfl | hl
        · intro he; cases he
        rcases List.mem_singleton.mp hl with rfl
        intro he; cases he
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp hc
      intro he; cases he
  · obtain ⟨ha,hb⟩ := outputs_ch_ne' x w i s hout
    cases he : r₀.ch <;> simp [D4.short,hch,he] at ha hb hs

open P7K in
lemma undecorate_link {I : Part d x.t} (hdc : [I] ∈ D4.decorate L₀ p x w [I.hist])
    (hst : I.recd.base.str = []) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1 = false) (g k : ℕ) : q.1.term ≠ .u4E g k := by
  obtain ⟨fs,wired,hfs,hwire,_,he⟩ := S1.mem_decorate.mp hdc
  obtain ⟨F,hF,rfl⟩ : ∃ F ∈ D4.frames L₀ p x w I.hist, fs = [F] := by
    cases hfs with | cons hh ht => cases ht; exact ⟨_,hh,rfl⟩
  obtain ⟨G,hG,rfl⟩ : ∃ G ∈ D4.wire x w
      ([F].flatMap fun F => D4.declarations L₀ x w F.hist F.recd)
      ([F].flatMap fun F => D4.rows F.recd) F, wired = [G] := by
    cases hwire with | cons hh ht => cases ht; exact ⟨_,hh,rfl⟩
  have hI := (List.cons.inj he).1
  obtain ⟨qs,hqs,rfl⟩ := S3w.wire_rows hG
  rw [hI] at hq hst
  change q ∈ D4.rows (D4.project F.recd.base qs) at hq
  rw [rows_project_eq'] at hq
  obtain ⟨q₀,h₀,harr⟩ := forall2_mem_right'' hqs hq
  have ha := S3w.arrows_same harr
  rw [ha.term]
  have hs₀ : D4.short q₀.1 = false := by
    unfold D4.short at hs ⊢
    rwa [ha.ch] at hs
  unfold D4.frames at hF
  obtain ⟨s,_,hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨front,hfront,hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hF
  change (D4.stretch I.hist).map WWord.toRec = [] at hst
  have hnil := List.map_eq_nil_iff.mp hst
  have hfr : front = [] := by
    simpa [D4.stopMenus,D4.skeleton,hnil,D4.product] using hfront
  simp only [rows_project_eq',hfr,List.nil_append] at h₀
  obtain ⟨_,_,_,_,hat⟩ := S1.atSlot_of_terminal hback _ h₀
  exact terminal_ne_link x w hat hs₀ g k

theorem links_empty (hr : 1 ≤ p.R) (ht : (U₀).card < 2 * (g₀ + 1)) :
    u4EOptComps hd Q ε h p x w = ∅ := by
  refine eq_empty_of_forall_notMem fun γ hγ => ?_
  obtain ⟨_,hl,hrows⟩ := mem_filter.mp hγ
  obtain ⟨I,hI⟩ := List.length_eq_one_iff.mp hl
  have hi : I ∈ γ.1.1.2 := hI ▸ List.mem_cons_self
  obtain ⟨hs,q,hq,g,k,hlink⟩ := hrows I hi
  have hdc := (P2cx.placed_valid hd Q ε h p x w γ).1
  rw [hI] at hdc
  exact undecorate_link hd Q ε h p x w hdc (no_stretch hd Q ε h p x w hr ht γ hi)
    hq (hs q hq) g k hlink

end Concrete
end CritFPTAS.CA1V2J.P16.P16K.P3acx
