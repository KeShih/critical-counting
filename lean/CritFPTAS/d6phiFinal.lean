import CritFPTAS.d6phiDefs
import CritFPTAS.d6phiN_lemmaI
import CritFPTAS.d6phiN_lemmaX
import CritFPTAS.d6phiN_lemmaT_pot
import CritFPTAS.d6phiN_lemmaT_word
import CritFPTAS.d6phiN_lemmaC
import CritFPTAS.d6phiN_lemmaN
import CritFPTAS.d6phiN_lemmaB_inj
import CritFPTAS.d6phiN_lemmaB_image
import CritFPTAS.d6phiN_filter_splice
import CritFPTAS.d6phiN_filter_a
import CritFPTAS.d6phiN_filter_b
import CritFPTAS.d6phiN_filter_d

/-!
# D6/D7 assembly: D6A-LEM, LENGTH, CERT, FILTER proved from the node files (`d6phiFinal`)

Obligation `d6phi`.  Design log: `reports/SCPHI-design.md` §12.5.5 (plan) and §12.9 (assembly, round 1).

From `namespace CritFPTAS.SC.Phi` to the end, this file is the frozen skeleton `SCPhiNodes.lean` (v1,
sha256 `0598cc6e04a19e18675ad75c6ef648b794a2f844b0f2d8a2b87806a45839d9a8`, copies in
`frozen/d6phi/` and `frozen-snapshots/d6phi/`) **verbatim**, docstrings included, except that each of
the 12 frozen node proofs `by sorry` is replaced by the node theorem of `d6phiN_<node>.lean`, applied
to the restated nodes it assumes (topological order of the `may_assume` graph):

* `lemmaI` := `N.lemmaI` (assumes nothing);
* `lemmaX` := `N.lemmaX`, given `lemmaI`;
* `lemmaT_pot` := `N.lemmaT_pot` and `lemmaT_word` := `N.lemmaT_word` (assume nothing);
* `lemmaC`, `lemmaN`, `lemmaB_image` := `N.lemmaC`, `N.lemmaN`, `N.lemmaB_image`, given `lemmaI`;
* `lemmaB_inj` := `N.lemmaB_inj`, given `lemmaI` and `lemmaT_pot`;
* `Filter.filter_splice`, `Filter.filter_b`, `Filter.filter_d` := `Filter.N.<node>` (assume nothing);
* `Filter.filter_a` := `Filter.N.filter_a`, given `filter_splice`.

The seven targets (`finals_finished`, `final_facts`, `lemmaC_bound`, `d6a_lem`, `length_name`,
`cert_issued`, `Filter.filter_exact`) keep their frozen proofs verbatim; they now rest on the
restated (proved) nodes.  The file contains no `sorry`.  `cert_issued` keeps its frozen named input
`hV : CertVanish K In t certEv` (a hypothesis of the statement, R-G8 S13).  This file never imports
`SCPhiNodes` (a template that never enters the root).
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## 2. D6A-LEM: frozen nodes (W-L §2.3–§2.8, R01 §3, CORRECTIONS R-G7) -/

/-- **W-L Lemma I (invariants)**, "Along every branch: (I1) The gap rule holds. (I2) The left
neighbour of the current word is an untouched original word or an obstacle. The right neighbour is
completed or an obstacle. (I3) `args(w) ⊆ [s_w−1, e_w+1]` … (I4) Each state satisfies its
precondition", in positional form (`Inv`). (I3) and (I5) are **not** covered (statement review v1, P7; the v0
docstring wrongly called them spin-level): they are positional facts about argument sets, which
`WWord` does not track, and are open SC-WORDS / D6-VALS obligations (design log §12.4). -/
theorem lemmaI {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') : Inv g c' :=
  N.lemmaI hc hg hr


/-- **W-L Lemma X (closure)**: "Every reachable configuration has exactly one applicable row. Every
outcome is a state in the table or an attachment" — no stage reaches an unlisted case. -/
theorem lemmaX {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') : none ∉ step g c' :=
  N.lemmaX (fun hc hg hr => lemmaI hc hg hr) hc hg hr

/-- **W-L Theorem T (potential)**: "Let Pot = (#free words) + (#unfinished words). Then every stage
decreases Pot by at least 1." -/
theorem lemmaT_pot {g c₁ : ℕ} {c c' c'' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') (hs : some c'' ∈ step g c') : pot c'' < pot c' :=
  N.lemmaT_pot hc hg hr hs

/-- **W-L Theorem T (per word)**: "stages(w) ≤ 2N_w − 1 ≤ 2k_w − 1, runs(w) ≤ 2·stages(w),
word-joins(w) ≤ N_w − 1" for free final words; for attached pieces "(a) ≤ N_w, counting the attaching
stage, and (b) ≤ N_w − 1", and "up to N_w + 1 joins" (Lemma C). -/
theorem lemmaT_word {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.stg + 1 ≤ 2 * w.N ∧ w.rn ≤ 2 * w.stg ∧ w.jn + 1 ≤ w.N) ∧
      (∀ r ∈ attached f, r.stg + 1 ≤ 2 * r.N ∧ r.rn ≤ 2 * r.stg ∧ r.jn ≤ r.N + 1) :=
  N.lemmaT_word hc hg hf

/-- **W-L Lemma C (span bound of (W3))**: "span(w) ≤ Σ_{o∈A_w} span(o) + g·joins(w) + l_w +
#successes(w)", for final words free or attached, with "Every original interval has input degree
≥ 1" (`N ≤ deg`), the original span constant (`osp ≤ c₁ deg`), and successes at most runs. -/
theorem lemmaC {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.span ≤ w.osp + g * w.jn + w.l + w.sc ∧ w.osp ≤ c₁ * w.deg ∧ 1 ≤ w.N ∧
        w.N ≤ w.deg ∧ w.sc ≤ w.rn) ∧
      (∀ r ∈ attached f, r.span ≤ r.osp + g * r.jn + r.l + r.sc ∧ r.osp ≤ c₁ * r.deg ∧ 1 ≤ r.N ∧
        r.N ≤ r.deg ∧ r.sc ≤ r.rn) :=
  N.lemmaC (fun hc hg hr => lemmaI hc hg hr) hc hg hf

/-- **W-L Lemma N (the structural claim behind the description count)**: "The intervals W_j belong
to distinct pieces, are pairwise disjoint, and lie in the final span" (at most one per original
piece). The count `C^{k}·A^{2k}·binom(l+4k,4k)·Π_j (d·|W_j|+1)` is the elementary consequence used
by (W3) in SC-WORDS. -/
theorem lemmaN {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ w ∈ words f, w.wint.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) ∧
      (∀ I ∈ w.wint, w.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ w.e) ∧ w.wint.length ≤ w.N :=
  N.lemmaN (fun hc hg hr => lemmaI hc hg hr) hc hg hf


/-- **W-L Lemma B (the (W2) correspondence), injectivity** (W-L §2.8: "Map each pair (original
placement, rightmost-first branch) to its final configuration … This map is injective"; R01 §3.4
consequence (a)): two original placements of the same shapes with a common final configuration
coincide, and the final configuration arises from exactly one branch. -/
theorem lemmaB_inj {g c₁ : ℕ} {c c' f : List (Item d)} (hc : InitOK g c₁ c) (hc' : InitOK g c₁ c')
    (hg : 2 ≤ g) (hsh : c.map Item.shape = c'.map Item.shape) (hf : some f ∈ finals g c)
    (hf' : some f ∈ finals g c') : c = c' ∧ (finals g c).count (some f) = 1 :=
  N.lemmaB_inj (fun hc hg hr => lemmaI hc hg hr)
    (fun hc hg hr hs => lemmaT_pot hc hg hr hs) hc hc' hg hsh hf hf'

/-- **W-L Lemma B (the (W2) correspondence), image** (W-L §2.8: "Its image is exactly the set of
tuples of component descriptions … placed with final gaps ≥ g, with attachments at their recorded
offsets"; R01 Lemma B′: "The set of position tuples reachable with that shape is exactly the set of
tuples whose consecutive gaps are all ≥ g"): translating final free words to any positions keeping
the gap rule is again a final configuration of an original placement of the same shapes. -/
theorem lemmaB_image {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) (δ : ℕ → ℤ)
    (hpos : ∀ i w, f[i]? = some (Item.wd w) → 1 ≤ (w.s : ℤ) + δ i)
    (hgap : GapRule g (shiftItems δ f)) :
    ∃ c', InitOK g c₁ c' ∧ c'.map Item.shape = c.map Item.shape ∧
      some (shiftItems δ f) ∈ finals g c' :=
  N.lemmaB_image (fun hc hg hr => lemmaI hc hg hr) hc hg hf δ hpos hgap

/-! ## 3. D6A-LEM: assemblies (proved from the nodes) -/

/-- **Theorem T (termination)**: "the reduction terminates after at most 2k stages on every branch":
every leaf of `exec g (pot c) c` is a finished configuration (no unlisted case). Proved from
`lemmaX` and `lemmaT_pot` (`finals_finished_of`). -/
theorem finals_finished {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g) :
    ∀ o ∈ finals g c, ∃ f, o = some f ∧ unfinishedAny f = false :=
  finals_finished_of (fun _ hr => lemmaX hc hg hr) (fun _ _ hr hs => lemmaT_pot hc hg hr hs)

/-- The invariants at a final configuration (from `lemmaI` and `reach_exec`). -/
theorem final_facts {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) : Inv g f :=
  final_facts_of (fun _ hr => lemmaI hc hg hr) hf

/-- **The (W3) span bound with constants** (W-L Lemma C: "span(w) ≤ … ≤ (c_1 + g + 4)·k_w + l_w"),
in the form with the slack `g + 2` for free words and `c₁ + 2g + 4` for attached pieces ("For an
attached piece that connects two obstacles … the constant becomes c_1 + 2g + 4"). Proved from
`lemmaC` and `lemmaT_word` (`lemmaC_bound_of`). -/
theorem lemmaC_bound {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.span + g + 2 ≤ (c₁ + g + 4) * w.deg + w.l ∧ 1 ≤ w.deg) ∧
      (∀ r ∈ attached f, r.span ≤ (c₁ + 2 * g + 4) * r.deg + r.l) :=
  lemmaC_bound_of (lemmaC hc hg hf) (lemmaT_word hc hg hf)

/-- **D6A-LEM**, proved from the nodes (v1: with Lemma T per word and both halves of Lemma B). -/
theorem d6a_lem {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g) :
    D6ALem g c₁ c :=
  ⟨fun _ hr => lemmaI hc hg hr, fun _ hr => lemmaX hc hg hr,
    fun _ _ hr hs => lemmaT_pot hc hg hr hs, finals_finished hc hg,
    fun _ hf => ⟨(lemmaT_word hc hg hf).1, (lemmaT_word hc hg hf).2,
      (lemmaC_bound hc hg hf).1, (lemmaC_bound hc hg hf).2, lemmaN hc hg hf,
      (lemmaB_inj hc hc hg rfl hf hf).2,
      fun _ hc' hsh hf' => (lemmaB_inj hc hc' hg hsh.symm hf hf').1,
      fun δ hpos hgap => lemmaB_image hc hg hf δ hpos hgap⟩⟩

/-! ## 4. LENGTH (proved from the nodes) -/

/-- **LENGTH** (`readout.md:29–31`: "For a preceding stretch put `G` equal to the distance from its
first `D` issuer to its final stop … If `k` is the summed original degree and `l` the summed number
of continuations, then `k ≥ 1, 0 ≤ G ≤ m, m ≤ G+l+Ck`"; R-G1: "Then state the padded-length lemma
`m − G ≤ l + (c₁+2g+4)k` (W-L Lemma C; reviewer A)"; `readout.md:72, 83`: for class `D`, `G` is at
most the offset of the pivot), for every interval record with provenance whose terminal is a free
word (every name, and every recorded interval with a free terminal), with `m` the padded length of
Convention P. **Proved** from `final_facts` and `lemmaC_bound`. -/
theorem length_name (K : PhiConst) (hK : K.Ok) (I : IRec d) (hI : I.ProvOK K)
    (hfree : I.tkind ≠ OKind.wall) :
    1 ≤ I.kDeg ∧ I.Gst ≤ I.padLen K ∧
      I.padLen K ≤ I.Gst + I.lCont + (K.c₁ + 2 * K.g + 4) * I.kDeg ∧
      (I.tkind = OKind.D → I.Gst ≤ I.offS K) := by
  obtain ⟨src, f, hsrc, hf, -, pre, suf, ws, hws, hstr, hpiv, hterm⟩ := hI
  have hg : 2 ≤ K.g := by obtain ⟨h, -⟩ := hK; omega
  have hinv := final_facts hsrc hg hf
  obtain ⟨hCw, -⟩ := lemmaC_bound hsrc hg hf
  rcases hterm with ⟨tw, hfeq, htrec, htfin, htk, htm⟩ | ⟨a, b, att, -, hwall, -⟩
  swap
  · exact absurd hwall hfree
  -- the terminal
  have htw_mem : tw ∈ words f := mem_words (by rw [hfeq]; simp)
  obtain ⟨htC, htdeg⟩ := hCw tw htw_mem
  obtain ⟨hts1, htpos⟩ := hinv.pos tw htw_mem
  have hspan_tw : tw.span = tw.e + 1 - tw.s := rfl
  -- the terminal mark lies in `[s − 1, e]`
  have hmark : tw.s ≤ I.tmark + 1 ∧ I.tmark ≤ tw.e ∧ (I.tkind = OKind.D → tw.s ≤ I.tmark) := by
    unfold WWord.StPos at htpos
    cases hst : tw.st with
    | CD j =>
      rw [hst] at htpos htm htk
      simp only [WSt.cdPiv] at htm
      refine ⟨by omega, by omega, fun _ => by omega⟩
    | CO x y =>
      rw [hst] at htpos htm htk
      simp only [WSt.cdPiv] at htm
      refine ⟨by omega, by omega, fun h => by simp [kindOf] at htk; rw [htk] at h; cases h⟩
    | CP x =>
      rw [hst] at htpos htm htk
      simp only [WSt.cdPiv] at htm
      refine ⟨by omega, by omega, fun h => by simp [kindOf] at htk; rw [htk] at h; cases h⟩
    | U1 x => rw [hst] at htfin; simp [WSt.unfinished] at htfin
    | U2 i L => rw [hst] at htfin; simp [WSt.unfinished] at htfin
    | U3 x i => rw [hst] at htfin; simp [WSt.unfinished] at htfin
  have hlast : I.last = tw.e := by unfold IRec.last; rw [← htrec]
  cases ws with
  | nil =>
    -- empty stretch
    have hfirst : I.first = tw.s := by
      unfold IRec.first; rw [hstr]; simp only [List.map_nil]; rw [← htrec]
    have hG : I.Gst = 0 := by unfold IRec.Gst; rw [hpiv]; rfl
    have hk : I.kDeg = tw.deg := by unfold IRec.kDeg; rw [hstr, ← htrec]; simp
    have hl : I.lCont = tw.l := by unfold IRec.lCont; rw [hstr, ← htrec]; simp
    have hm : I.padLen K = tw.e + K.g + 1 - tw.s := by
      unfold IRec.padLen IRec.padStart ell0; rw [hlast, hfirst]; omega
    have hgk : K.g ≤ K.g * tw.deg := by
      have := Nat.mul_le_mul_left K.g htdeg; rwa [Nat.mul_one] at this
    have e3 : (K.c₁ + 2 * K.g + 4) * tw.deg = (K.c₁ + K.g + 4) * tw.deg + K.g * tw.deg := by ring
    refine ⟨by omega, by omega, ?_, fun _ => by rw [hG]; exact Nat.zero_le _⟩
    rw [hm, hG, hk, hl, e3]
    omega
  | cons D₁ rest =>
    obtain ⟨j₁, hj₁⟩ := hws D₁ List.mem_cons_self
    have hD_mem : D₁ ∈ words f := mem_words (by rw [hfeq]; simp)
    obtain ⟨hDC, hDdeg⟩ := hCw D₁ hD_mem
    obtain ⟨hDs1, hDpos⟩ := hinv.pos D₁ hD_mem
    have hDpiv : D₁.s ≤ j₁ ∧ j₁ ≤ D₁.e := by
      unfold WWord.StPos at hDpos; rw [hj₁] at hDpos; exact hDpos
    -- ordering: `D₁` precedes the terminal by at least `g`
    have hord : D₁.e + K.g < tw.s := by
      have hgr : GapRule K.g (Item.wd D₁ :: (rest.map Item.wd ++ Item.wd tw :: suf)) := by
        have := hinv.gap
        rw [hfeq] at this
        have h2 : pre ++ List.map Item.wd (D₁ :: rest) ++ Item.wd tw :: suf =
            pre ++ (Item.wd D₁ :: (rest.map Item.wd ++ Item.wd tw :: suf)) := by simp
        rw [h2] at this
        exact gapRule_append this
      have hlh : ∀ it ∈ rest.map Item.wd ++ Item.wd tw :: suf, it.lo ≤ it.hi := fun it hit =>
        hinv.lohi it (by rw [hfeq]; simp only [List.mem_append, List.mem_cons, List.map_cons] at hit ⊢; tauto)
      have := gapRule_tail hgr hlh (Item.wd tw) (by simp)
      simpa [Item.hi, Item.lo] using this
    have hfirst : I.first = D₁.s := by unfold IRec.first; rw [hstr]; rfl
    have hi₁ : I.Gst = I.tmark - j₁ := by
      unfold IRec.Gst; rw [hpiv]; simp only [List.map_cons, hj₁, WSt.cdPiv, Option.getD_some]
    have hk : D₁.deg + tw.deg ≤ I.kDeg := by
      unfold IRec.kDeg; rw [hstr, ← htrec]; simp only [List.map_cons, List.sum_cons]; omega
    have hl : D₁.l + tw.l ≤ I.lCont := by
      unfold IRec.lCont; rw [hstr, ← htrec]; simp only [List.map_cons, List.sum_cons]; omega
    have hm : I.padLen K = tw.e + K.g + 1 - D₁.s := by
      unfold IRec.padLen IRec.padStart ell0; rw [hlast, hfirst]; omega
    have hspan_D : D₁.span = D₁.e + 1 - D₁.s := rfl
    have hgk : K.g ≤ K.g * I.kDeg := by
      have := Nat.mul_le_mul_left K.g (show 1 ≤ I.kDeg by omega); rwa [Nat.mul_one] at this
    have e3 : (K.c₁ + 2 * K.g + 4) * I.kDeg = (K.c₁ + K.g + 4) * I.kDeg + K.g * I.kDeg := by ring
    have e4 : (K.c₁ + K.g + 4) * (D₁.deg + tw.deg) ≤ (K.c₁ + K.g + 4) * I.kDeg :=
      Nat.mul_le_mul_left _ hk
    have e5 : (K.c₁ + K.g + 4) * (D₁.deg + tw.deg) =
        (K.c₁ + K.g + 4) * D₁.deg + (K.c₁ + K.g + 4) * tw.deg := by ring
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hi₁, hm]; omega
    · rw [hm, hi₁, e3]; omega
    · intro hD
      have := hmark.2.2 hD
      unfold IRec.offS IRec.padStart ell0
      rw [if_pos hD, hi₁, hfirst]
      omega

/-! ## 5. CERT (proved from `cert_comb` and the named input `CertVanish`) -/

section Cert

variable {Pth : Type} (K : PhiConst) (In : PhiIn d Pth)

/-- **CERT** (G8 S13: "every nonzero non-implicit piece kind carries one of the certificates in the
W-D §3.3 table"; N2: "a nonzero record without a certificate would never be issued, and (R24) would
lose it. Exhaustiveness is therefore load-bearing for the **identity**"; M2's field `cert`): every
candidate cluster with nonzero recorded weight is issued. **Proved** from `cert_comb` and the
vanishing half `CertVanish`. The count half (`CertCount`, the same predicate; S13's `CertSpec`) is
not used here; it is RD14's input (design log §12.1, P3). -/
theorem cert_issued (t : ℕ) (certEv : Pth → In.Hid → ℕ → ℕ → Prop) (hV : CertVanish K In t certEv)
    (p : Pth) (η : In.Hid) (a : In.A20H K) :
    ∀ c ∈ (In.pdCore K t p η a).candidates, (In.pdCore K t p η a).wrec c.1 ≠ 0 →
      c ∈ In.issued K certEv t p η a := by
  intro c hc hw
  unfold PhiIn.issued
  simp only [Finset.mem_filter]
  refine ⟨hc, ?_⟩
  by_cases h1 : c.1 = ∅
  · right
    refine ⟨h1, fun n hn => ?_⟩
    have hcand := (AH.PlacementData.mem_candidates (𝒟 := In.pdCore K t p η a)).mp hc
    obtain ⟨-, -, -, -, hforb⟩ := hcand
    rcases hforb n hn with hp | ⟨r, hr, -⟩
    · exact hp
    · rw [h1] at hr; exact absurd hr (Finset.notMem_empty r)
  · left
    obtain ⟨x, hx, hfeat, hv⟩ := cert_comb K In t p η a c hc h1 hw
    refine ⟨x, hx, hV p x.1.1 η ?_ hfeat hv⟩
    have hx1 := x.2
    unfold PhiIn.pieceSetR at hx1
    rw [Finset.mem_product, Finset.mem_filter] at hx1
    exact hx1.1.1

end Cert

/-! ## 6. FILTER (Lemma F of R04 with F1–F4) -/

namespace Filter

variable {V : Type*} [DecidableEq V]

/-- **R04 Lemma C (splice lemma)**: "Let e < l. Let E be a walk issued at e and L a walk issued at l,
with: L empty or L_1 ≠ v_{l−1}; n(E) ≤ l − e − D − 1. Then for all p ≤ |E|, q ≤ |L| and every walk κ
from E_p to L_q with |κ| ≤ D, the walk R := E[0..p] ⋆ κ ⋆ L[0..q]^rev is not the natural route
N := (v_e, …, v_l)." -/
theorem filter_splice (v : ℕ → V) (N e l D : ℕ) (E L κ : List V) (p q : ℕ) (hel : e < l)
    (hlN : l ≤ N) (hvinj : ∀ k k', k ≤ N → k' ≤ N → v k = v k' → k = k')
    (hE0 : E.head? = some (v e)) (hL0 : L.head? = some (v l))
    (hLa : L.length ≤ 1 ∨ L[1]? ≠ some (v (l - 1))) (hEb : natRun v N e E + D + 1 ≤ l - e)
    (hp : p < E.length) (hq : q < L.length) (hκ0 : κ.head? = E[p]?) (hκ1 : κ.getLast? = L[q]?)
    (hκ : κ ≠ []) (hκl : κ.length ≤ D + 1) :
    splice E κ L p q ≠ natRoute v e l :=
  CritFPTAS.SC.Phi.Filter.N.filter_splice v N e l D E L κ p q hel hlN hvinj hE0 hL0 hLa hEb
    hp hq hκ0 hκ1 hκ hκl

/-- **Lemma F (a) — unshifted** (R04 §3: "For every unshifted witness (E, L) … with issuing positions
`e < l`: (U-a) and (U-b) hold; for all `p ≤ |E|`, `q ≤ |L|` and every walk κ from `E_p` to `L_q`
with `|κ| ≤ D_c`, `E[0..p] ⋆ κ ⋆ L[0..q]^rev ≠ (v_e, v_{e+1}, …, v_l)`"). -/
theorem filter_a (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r₁ r₂ : X.Row) (E L : List V)
    (hw : X.IsUnW Dc r₁ r₂ E L) (hlt : X.pos r₁ < X.pos r₂) :
    X.Fun Dc r₁ r₂ E L ∧ ∀ p q (κ : List V), p < E.length → q < L.length → IsWalk X.G κ →
      κ.head? = E[p]? → κ.getLast? = L[q]? → κ.length ≤ Dc + 1 →
        splice E κ L p q ≠ natRoute X.v (X.pos r₁) (X.pos r₂) :=
  N.filter_a (fun v N e l D E L κ p q => filter_splice v N e l D E L κ p q) X hX r₁ r₂ E L hw
    hlt

/-- **Lemma F (b) — shifted, other owners** (R04 §3: "For every shifted witness (A, k, ω) … into a
set not owned by the preceding stretch of the row's own interval: `k ∉ {i, …, i + n(A)}`"), for
star witnesses (F2/F3) and stretch witnesses of other intervals. -/
theorem filter_b (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row) (A : List V)
    (k : ℕ) (Ω : X.Own) :
    (X.IsStarW r A k Ω → X.Fsh r A k) ∧ (X.IsStrW r A k Ω → Ω ≠ X.owner r → X.Fsh r A k) :=
  N.filter_b X hX r A k Ω

/-- **Lemma F (d) — departure** (R04 §3: "For every genuine leg A issued at i with `|A| > n(A)`,
writing `n = n(A)`: `a_{n+1} ∉ {v_{i+n−1}, v_{i+n+1}}` (`v_{−1}` is void)"). -/
theorem filter_d (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row) (A : List V)
    (hA : A ∈ X.legs r) (hlong : X.nrun r A + 1 < A.length) :
    A[X.nrun r A + 1]? ≠ some (X.v (X.pos r + X.nrun r A + 1)) ∧
      (1 ≤ X.pos r + X.nrun r A → A[X.nrun r A + 1]? ≠ some (X.v (X.pos r + X.nrun r A - 1))) :=
  N.filter_d X hX r A hA hlong

/-- **Lemma F (e) — exactness** (R04 §3: "`𝟙_F(T, 𝔞) = 1`"): the filter indicator of any family of
named records that are witnesses (unshifted with `e < l`; shifted star, other-stretch or own-stretch)
is one. **Proved** from (a), (b), (c). -/
theorem filter_exact (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β)
    (un : List (X.Row × X.Row × List V × List V)) (sh : List (X.Row × List V × ℕ))
    (hun : ∀ x ∈ un, X.IsUnW Dc x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ X.pos x.1 < X.pos x.2.1)
    (hsh : ∀ y ∈ sh, ∃ Ω, X.IsStarW y.1 y.2.1 y.2.2 Ω ∨ (X.IsStrW y.1 y.2.1 y.2.2 Ω ∧ Ω ≠ X.owner y.1) ∨
      (X.IsStrW y.1 y.2.1 y.2.2 Ω ∧ Ω = X.owner y.1)) :
    X.filterInd Dc un sh = 1 := by
  classical
  unfold FGeom.filterInd
  rw [if_pos]
  refine ⟨fun x hx => (filter_a X hX _ _ _ _ (hun x hx).1 (hun x hx).2).1, fun y hy => ?_⟩
  obtain ⟨Ω, h | ⟨h, hne⟩ | ⟨h, heq⟩⟩ := hsh y hy
  · exact (filter_b X hX _ _ _ Ω).1 h
  · exact (filter_b X hX _ _ _ Ω).2 h hne
  · rw [heq] at h
    exact Or.inl (filter_c X hX _ _ _ h)

end Filter

end CritFPTAS.SC.Phi
