import CritFPTAS.SCPhiRead

/-!
# D6/D7 freeze (obligation `d6phi`): the shared definitions and proved helpers (sorry-free)

Design log: `formalization/reports/SCPHI-design.md` §12 (statement review v1 and the parallel
proving plan).  This module collects every definition and proved helper that the frozen node
statements (`SCPhiNodes.lean`, the skeleton) use, so that node proof files
`lean/CritFPTAS/d6phiN_<node>.lean` can import a **sorry-free** module.  It was split out of the v0
file `SCPhiNodes.lean` without changing any definition body, except the v1 statement changes
recorded in the design log §12.1:
* `Inv`: docstring only (P7: W-L (I3), (I5) are **not** covered; open obligation);
* `D6ALem`: exports also Lemma T per word, the cross-placement half of Lemma B and Lemma B's image
  (P5);
* `CertVanish`: horizon `t`, certificate events read the hidden data (P3); new: `certSum`,
  `CertCount` (the count half of S13, P3), `CertSpec`, and the non-vacuity lemma
  `certCount_true_excluded` (P16 rule 5: the trivial predicate is excluded);
* `filter_mul_sum`, `filter_g9`, `i2_buffer`: relabelled as helpers (P6).

New proved helpers (conditional forms of the v0 assemblies, for provers that may assume nodes):
`finals_finished_of`, `final_facts_of`, `lemmaC_bound_of`.

## Contents

* D6a helpers: `WWord.StPos`, `pot_pos_of_unf`, `mem_words`, `gapRule_tail`, `gapRule_append`,
  `reach_exec`, `Inv`, `finals_finished_of`, `final_facts_of`, `lemmaC_bound_of`.
* Lemma B objects: `Item.shape`, `Side.shift`, `WSt.shift`, `WWord.shift`, `shiftItems`; the target
  predicate `D6ALem`.
* CERT: `CertVanish`, `certSum`, `CertCount`, `CertSpec`, `cert_comb` (CERT-COMB, proved),
  `certCount_true_excluded` (proved).
* FILTER: `Filter.filterA_runs` (R04 Lemma A, proved), `Filter.filter_c` (Lemma F (c), proved),
  helpers `Filter.filter_mul_sum`, `Filter.filter_g9`, `i2_buffer`.
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## 1. D6a helpers (proved) -/

/-- The state positions of a word lie in its span (W-L (I4) at the level of positions; (W2): "`x, y`
distinct side leaves"). -/
def WWord.StPos (w : WWord d) : Prop :=
  match w.st with
  | .U1 x => w.s ≤ x.piv ∧ x.piv ≤ w.e
  | .U2 i _ => w.s ≤ i ∧ i ≤ w.e
  | .U3 x i => w.s ≤ x.piv ∧ x.piv < i ∧ i ≤ w.e
  | .CO x y => x ≠ y ∧ w.s ≤ x.piv ∧ x.piv ≤ w.e ∧ w.s ≤ y.piv ∧ y.piv ≤ w.e
  | .CP x => w.s ≤ x.piv ∧ x.piv ≤ w.e
  | .CD i => w.s ≤ i ∧ i ≤ w.e

theorem pot_pos_of_unf {c : List (Item d)} (h : unfinishedAny c = true) : 1 ≤ pot c := by
  unfold unfinishedAny at h
  unfold pot
  obtain ⟨it, hit, hu⟩ := List.any_eq_true.mp h
  have h1 : 1 ≤ it.free + it.unf := by
    cases it with
    | ob a b att => simp [Item.isUnf] at hu
    | wd w => simp [Item.free]
  exact le_trans h1 (List.le_sum_of_mem (List.mem_map_of_mem hit))

theorem mem_words {c : List (Item d)} {w : WWord d} (h : Item.wd w ∈ c) : w ∈ words c := by
  unfold words
  exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem gapRule_tail {g : ℕ} :
    ∀ {A : Item d} {l : List (Item d)}, GapRule g (A :: l) → (∀ it ∈ l, it.lo ≤ it.hi) →
      ∀ B ∈ l, A.hi + g < B.lo
  | _, [], _, _, B, hB => absurd hB List.not_mem_nil
  | A, C :: l, h, hlh, B, hB => by
      obtain ⟨hAC, hrest⟩ := h
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact hAC
      · have h2 := gapRule_tail hrest (fun it hit => hlh it (List.mem_cons_of_mem _ hit)) B hB'
        have hC := hlh C List.mem_cons_self
        omega

theorem gapRule_append {g : ℕ} :
    ∀ {l₁ l₂ : List (Item d)}, GapRule g (l₁ ++ l₂) → GapRule g l₂
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: B :: l₁, _, h => gapRule_append (l₁ := B :: l₁) h.2

/-- Leaves of the execution are reached by stages. -/
theorem reach_exec {g : ℕ} {c : List (Item d)} :
    ∀ (n : ℕ) (c' f : List (Item d)), Reach g c c' → some f ∈ exec g n c' → Reach g c f
  | 0, c', f, h, hf => by
      simp only [exec, List.mem_singleton, Option.some.injEq] at hf
      subst hf; exact h
  | n + 1, c', f, h, hf => by
      simp only [exec] at hf
      split_ifs at hf with hu
      · obtain ⟨o, ho, hfo⟩ := List.mem_flatMap.mp hf
        cases o with
        | none => simp at hfo
        | some c'' => exact reach_exec n c'' f (Reach.tail h ho) hfo
      · simp only [List.mem_singleton, Option.some.injEq] at hf
        subst hf; exact h

/-- **Theorem T (termination), conditional form**: if no reachable configuration meets an unlisted
case and every stage decreases `Pot` (the conclusions of the nodes `lemmaX`, `lemmaT_pot`), every
leaf of `finals g c` is a finished configuration. -/
theorem finals_finished_of {g : ℕ} {c : List (Item d)}
    (hX : ∀ c', Reach g c c' → none ∉ step g c')
    (hT : ∀ c' c'', Reach g c c' → some c'' ∈ step g c' → pot c'' < pot c') :
    ∀ o ∈ finals g c, ∃ f, o = some f ∧ unfinishedAny f = false := by
  have key : ∀ n (c' : List (Item d)), Reach g c c' → pot c' ≤ n →
      ∀ o ∈ exec g n c', ∃ f, o = some f ∧ unfinishedAny f = false := by
    intro n
    induction n with
    | zero =>
      intro c' _ hp o ho
      simp only [exec, List.mem_singleton] at ho
      subst ho
      refine ⟨c', rfl, ?_⟩
      by_contra hu
      have := pot_pos_of_unf (Bool.eq_true_of_not_eq_false hu)
      omega
    | succ n ih =>
      intro c' hr hp o ho
      simp only [exec] at ho
      split_ifs at ho with hu
      · obtain ⟨o', ho', hoo⟩ := List.mem_flatMap.mp ho
        cases o' with
        | none => exact absurd ho' (hX c' hr)
        | some c'' =>
          have hlt := hT c' c'' hr ho'
          exact ih c'' (Reach.tail hr ho') (by omega) o hoo
      · simp only [List.mem_singleton] at ho
        exact ⟨c', ho, by simpa using hu⟩
  exact key _ c Reach.refl le_rfl

/-- **The positional invariants** (W-L Lemma I): (I1) the gap rule; items are intervals; the end
sentinels stay obstacles; (I2) the neighbours of the current word; (I4) at the level of
positions (state positions inside the span; the first word position is at least `1`).
**Not covered** (statement review v1, P7): W-L (I3) ("`args(w) ⊆ [s_w−1, e_w+1]`", argument sets of
distinct words disjoint) and (I5) (no run integrates a site read by a multiplier). They are
positional facts about argument sets, which `WWord` does not track; they are open obligations of
SC-WORDS / D6-VALS (the (W5)/(W8) hypotheses of each stage; design log §12.4). -/
structure Inv (g : ℕ) (c : List (Item d)) : Prop where
  gap : GapRule g c
  lohi : ∀ it ∈ c, it.lo ≤ it.hi
  head : ∃ a b att, c.head? = some (Item.ob a b att)
  last : ∃ a b att, c.getLast? = some (Item.ob a b att)
  nbrL : ∀ pre L w R suf, focus c = some (pre, L, w, R, suf) →
    ∀ x, L = Item.wd x → x.st.unfinished = true ∧ x.stg = 0
  nbrR : ∀ pre L w R suf, focus c = some (pre, L, w, R, suf) →
    ∀ x, R = Item.wd x → x.st.unfinished = false
  pos : ∀ w ∈ words c, 1 ≤ w.s ∧ w.StPos

/-- The invariants at a final configuration, conditional form (from the conclusion of the node
`lemmaI` and `reach_exec`). -/
theorem final_facts_of {g : ℕ} {c f : List (Item d)} (hI : ∀ c', Reach g c c' → Inv g c')
    (hf : some f ∈ finals g c) : Inv g f :=
  hI f (reach_exec _ c f Reach.refl hf)

/-- **The (W3) span bound with constants**, conditional form (from the conclusions of the nodes
`lemmaC` and `lemmaT_word` at one final configuration `f`). -/
theorem lemmaC_bound_of {g c₁ : ℕ} {f : List (Item d)}
    (hC : (∀ w ∈ words f, w.span ≤ w.osp + g * w.jn + w.l + w.sc ∧ w.osp ≤ c₁ * w.deg ∧ 1 ≤ w.N ∧
        w.N ≤ w.deg ∧ w.sc ≤ w.rn) ∧
      (∀ r ∈ attached f, r.span ≤ r.osp + g * r.jn + r.l + r.sc ∧ r.osp ≤ c₁ * r.deg ∧ 1 ≤ r.N ∧
        r.N ≤ r.deg ∧ r.sc ≤ r.rn))
    (hT : (∀ w ∈ words f, w.stg + 1 ≤ 2 * w.N ∧ w.rn ≤ 2 * w.stg ∧ w.jn + 1 ≤ w.N) ∧
      (∀ r ∈ attached f, r.stg + 1 ≤ 2 * r.N ∧ r.rn ≤ 2 * r.stg ∧ r.jn ≤ r.N + 1)) :
    (∀ w ∈ words f, w.span + g + 2 ≤ (c₁ + g + 4) * w.deg + w.l ∧ 1 ≤ w.deg) ∧
      (∀ r ∈ attached f, r.span ≤ (c₁ + 2 * g + 4) * r.deg + r.l) := by
  obtain ⟨hC, hCa⟩ := hC
  obtain ⟨hT, hTa⟩ := hT
  refine ⟨fun w hw => ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hC w hw
    obtain ⟨t1, t2, t3⟩ := hT w hw
    refine ⟨?_, le_trans h3 h4⟩
    have e1 : g * w.jn + g ≤ g * w.N := by
      have := Nat.mul_le_mul_left g t3; rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have e2 : g * w.N ≤ g * w.deg := Nat.mul_le_mul_left g h4
    have e3 : (c₁ + g + 4) * w.deg = c₁ * w.deg + g * w.deg + 4 * w.deg := by ring
    omega
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hCa r hr
    obtain ⟨t1, t2, t3⟩ := hTa r hr
    have e1 : g * r.jn ≤ g * r.N + g := by
      have := Nat.mul_le_mul_left g t3; rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have e2 : g * r.N ≤ g * r.deg := Nat.mul_le_mul_left g h4
    have e2' : g ≤ g * r.deg := by
      have := Nat.mul_le_mul_left g (le_trans h3 h4); rwa [Nat.mul_one] at this
    have e3 : (c₁ + 2 * g + 4) * r.deg = c₁ * r.deg + g * r.deg + g * r.deg + 4 * r.deg := by ring
    omega

/-! ## 2. Lemma B objects and the D6A-LEM target predicate -/

/-- The shape of an initial item: positions of words erased (span length, mark, degree, state type
`U1` with its label or `U2(·,F)`), obstacles kept. -/
def Item.shape : Item d → (ℕ × ℕ) ⊕ (ℕ × Bool × ℕ × Option (Fin (d - 1)))
  | .ob a b _ => .inl (a, b)
  | .wd w => .inr (w.e - w.s, w.mrk, w.deg,
      match w.st with
      | .U1 x => some x.lab
      | _ => none)

/-- Shifting all positions of a side by `δ`. -/
def Side.shift (δ : ℤ) (x : Side d) : Side d := ⟨(x.piv + δ).toNat, x.lab⟩

/-- Shifting all positions of a state by `δ`. -/
def WSt.shift (δ : ℤ) : WSt d → WSt d
  | .U1 x => .U1 (x.shift δ)
  | .U2 i L => .U2 ((i + δ).toNat) L
  | .U3 x i => .U3 (x.shift δ) ((i + δ).toNat)
  | .CO x y => .CO (x.shift δ) (y.shift δ)
  | .CP x => .CP (x.shift δ)
  | .CD i => .CD ((i + δ).toNat)

/-- Translating a free word by `δ` (descriptions are relative, `Ev`; working intervals move). -/
def WWord.shift (δ : ℤ) (w : WWord d) : WWord d :=
  let wi := w.wint.map fun I => ((I.1 + δ).toNat, (I.2 + δ).toNat)
  { w with s := (w.s + δ).toNat, e := (w.e + δ).toNat, st := w.st.shift δ, wint := wi }

/-- Translating the free words of a configuration by the amounts `δ i` (obstacles and their
attached pieces fixed). -/
def shiftItems (δ : ℕ → ℤ) (c : List (Item d)) : List (Item d) :=
  c.mapIdx fun i it => match it with
    | .ob a b att => .ob a b att
    | .wd w => .wd (w.shift (δ i))

/-- **D6A-LEM** (the target: W-L Lemmas I, X, T, C, N, B on the frozen algorithm), as one
conjunction for every valid original placement. v1 (statement review P5): it also exports Lemma T
per word (`stages ≤ 2N − 1`, `runs ≤ 2·stages`, joins; consumed by the (W3) description count),
the cross-placement half of Lemma B (same-shape placements with a common final are equal) and
Lemma B's image (translation closure under the gap rule), which together are the (W2)
correspondence. -/
def D6ALem (g c₁ : ℕ) (c : List (Item d)) : Prop :=
  (∀ c', Reach g c c' → Inv g c') ∧
  (∀ c', Reach g c c' → none ∉ step g c') ∧
  (∀ c' c'', Reach g c c' → some c'' ∈ step g c' → pot c'' < pot c') ∧
  (∀ o ∈ finals g c, ∃ f, o = some f ∧ unfinishedAny f = false) ∧
  (∀ f, some f ∈ finals g c →
    (∀ w ∈ words f, w.stg + 1 ≤ 2 * w.N ∧ w.rn ≤ 2 * w.stg ∧ w.jn + 1 ≤ w.N) ∧
    (∀ r ∈ attached f, r.stg + 1 ≤ 2 * r.N ∧ r.rn ≤ 2 * r.stg ∧ r.jn ≤ r.N + 1) ∧
    (∀ w ∈ words f, w.span + g + 2 ≤ (c₁ + g + 4) * w.deg + w.l ∧ 1 ≤ w.deg) ∧
    (∀ r ∈ attached f, r.span ≤ (c₁ + 2 * g + 4) * r.deg + r.l) ∧
    (∀ w ∈ words f, w.wint.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) ∧
      (∀ I ∈ w.wint, w.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ w.e) ∧ w.wint.length ≤ w.N) ∧
    (finals g c).count (some f) = 1 ∧
    (∀ c', InitOK g c₁ c' → c'.map Item.shape = c.map Item.shape → some f ∈ finals g c' →
      c = c') ∧
    (∀ δ : ℕ → ℤ, (∀ i w, f[i]? = some (Item.wd w) → 1 ≤ (w.s : ℤ) + δ i) →
      GapRule g (shiftItems δ f) →
      ∃ c', InitOK g c₁ c' ∧ c'.map Item.shape = c.map Item.shape ∧
        some (shiftItems δ f) ∈ finals g c'))

/-! ## 3. CERT: the two halves of S13, CERT-COMB (proved) -/

section Cert

variable {Pth : Type} (K : PhiConst) (In : PhiIn d Pth)

/-- **The named source input of CERT: the vanishing rows of the W-D §3.3 table** ("Every record must
carry a positive certificate whose count obeys (R10)": "(Z1) change D_O … all-path witness ⇒
`F_i ≤ C₊(2r+C₀+2)`" (shortening §4; geometry (G2)); "A_i(r) with `H_i ≤ r < ℓ`, or E_i(r) with
`F_i ≤ r < H_i` | cycle or excess lag within `r/C_∓`" (levels §5); "A_i(r) with `ℓ ≤ r < H_i` | hidden
static gate" (packets §4.1(4)); "Short window `J_i` | `R* ≤ C₁(1+m)`" (levels §4.3); "Wall decoration
… end, missing slot, identification" (words §5); "Arrow or contact … nonnatural splice" (cover §4)):
a record of the universe at horizon `t` with a record-forcing feature whose value does not vanish
identically carries a certificate event (read on the path and the hidden data; statement review v1,
P3). This is the **vanishing half** of S13; the count half is `CertCount`. -/
def CertVanish (t : ℕ) (certEv : Pth → In.Hid → ℕ → ℕ → Prop) : Prop :=
  ∀ p I η, I ∈ In.pieceSet K t → I.features ≠ [] → (∃ v, In.val p I η v ≠ 0) →
    I.Certified certEv p η

/-- **CERT-COMB** (**proved**): the combinatorial exhaustiveness of the W-D §3.3 table ("I traced
every record-forcing feature to a certificate"; `packets.md:102` "These are exhaustive"): every
candidate cluster with a nonempty recorded part and nonzero recorded weight contains a record with
a record-forcing feature whose value does not vanish identically (a recorded implicit-shaped
interval is joined to its record by an incoming arrow, whose source row is a contact feature). -/
theorem cert_comb (t : ℕ) (p : Pth) (η : In.Hid) (a : In.A20H K) :
    ∀ c ∈ (In.pdCore K t p η a).candidates, c.1 ≠ ∅ → (In.pdCore K t p η a).wrec c.1 ≠ 0 →
      ∃ x ∈ c.1, x.1.1.features ≠ [] ∧ ∃ v, In.val p x.1.1 η v ≠ 0 := by
  intro c hc hne hw
  classical
  have hcand := (AH.PlacementData.mem_candidates (𝒟 := In.pdCore K t p η a)).mp hc
  obtain ⟨-, -, hvalid, -, -⟩ := hcand
  obtain ⟨-, -, hdem, -, -, himp⟩ := hvalid
  -- every recorded factor is nonzero, hence its value does not vanish identically
  have hfac : ∀ x ∈ c.1, ∃ v, In.val p x.1.1 η v ≠ 0 := by
    intro x hx
    have hx0 : In.wRet K p x.1.1 x.1.2 η a ≠ 0 := by
      intro h0
      apply hw
      exact Finset.prod_eq_zero hx h0
    by_contra hall
    push Not at hall
    apply hx0
    have hz : In.val p x.1.1 η = 0 := funext hall
    unfold PhiIn.wRet PhiIn.tcoef
    rw [hz, iteratedDeriv_const_zero]
    simp
  obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hne
  by_cases hf : x.1.1.features = []
  · -- a featureless recorded record has the implicit shape, so an incoming arrow joins it (L3)
    have hrows : ∀ r ∈ x.1.1.rows, r.features = [] := by
      intro r hr
      have h1 : x.1.1.rows.flatMap RowD.features = [] := by
        unfold IRec.features at hf
        simp only [List.append_eq_nil_iff] at hf
        exact hf.1.1
      rw [List.flatMap_eq_nil_iff] at h1
      exact h1 r hr
    have hshape : x.1.1.implicitShape = true := by
      unfold IRec.features at hf
      simp only [List.append_eq_nil_iff] at hf
      obtain ⟨⟨-, hw1⟩, ha1⟩ := hf
      have hnw : ¬ (x.1.1.tkind = OKind.wall ∨ 0 < x.1.1.dec) := by
        intro h; rw [if_pos h] at hw1; exact List.cons_ne_nil _ _ hw1
      have hna : ¬ 0 < x.1.1.aux := by
        intro h; rw [if_pos h] at ha1; exact List.cons_ne_nil _ _ ha1
      push Not at hnw hna
      unfold IRec.implicitShape
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨hnw.1, fun r hr => ?_⟩, by omega⟩, by omega⟩
      have hrf := hrows r hr
      unfold RowD.features at hrf
      simp only [List.append_eq_nil_iff] at hrf
      obtain ⟨⟨htg, hterm⟩, halt⟩ := hrf
      have htn : r.tgt.isSome = false := by
        by_contra h; simp only [Bool.not_eq_false] at h; rw [if_pos h] at htg
        exact List.cons_ne_nil _ _ htg
      have han : r.alt.isSome = false := by
        by_contra h; simp only [Bool.not_eq_false] at h; rw [if_pos h] at halt
        exact List.cons_ne_nil _ _ halt
      have hst : r.term = CTerm.static := by
        cases htm : r.term <;> rw [htm] at hterm <;> simp at hterm ⊢
      have hch : r.ch = RowCh.fore ∨ r.ch = RowCh.stop := by
        have hd := hdem x hx r hr
        cases hc' : r.ch
        · exact Or.inl rfl
        · exact Or.inr rfl
        all_goals (rw [hc'] at hd; simp at hd; rw [hd] at htn; cases htn)
      unfold RowD.isStatic
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Option.isNone_iff_eq_none]
      refine ⟨⟨⟨hst, ?_⟩, ?_⟩, hch⟩
      · cases h : r.alt <;> simp_all
      · cases h : r.tgt <;> simp_all
    obtain ⟨j, hj, hjt⟩ := himp x hx hshape
    refine ⟨j, hj, ?_, hfac j hj⟩
    unfold IRec.tgts at hjt
    rw [List.mem_toFinset, List.mem_filterMap] at hjt
    obtain ⟨r, hr, hrt⟩ := hjt
    unfold IRec.features
    intro hnil
    simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hnil
    have := hnil.1.1 r hr
    unfold RowD.features at this
    simp [hrt] at this
  · exact ⟨x, hx, hf, hfac x hx⟩

open Classical in
/-- The `B`-weighted number of certificate events at the path `p` and hidden data `η`:
`∑_{1 ≤ h ≤ H+1} B^{-h} · #{i ≤ t : certEv p η i h}` (radii `h ≤ H + 1` are those used by
`IRec.Certified` on retained records: a row charge or decoration is at most the cost `≤ H`). -/
noncomputable def certSum (t : ℕ) (Bc : ℝ) (certEv : Pth → In.Hid → ℕ → ℕ → Prop) (p : Pth)
    (η : In.Hid) : ℝ :=
  ∑ h ∈ Icc 1 (K.Hc + 1), Bc⁻¹ ^ h * (((range (t + 1)).filter fun i => certEv p η i h).card : ℝ)

/-- **The count half of CERT** (statement review v1, P3; G8 S13: "each certificate kind has count
`≤ C^q Z` pathwise (geometric) or the (N18) static form"; W-D §3.4 Step 2: "A certificate event of
radius h at pivot i is one of (N5), an end, a missing slot or a short window … Hence `I_q^geo ≤ C^q Z`
pathwise. So `c₀Σ_q B^{-q}I_q^geo ≤ 2c₀(C/B)Z ≤ (c*/2)Z`"; Step 3, the static gates: "log E_μ e^F =
sup_ν(E_ν F − K) ≤ ε_B Z"), at the level of certificate events: at every path `p`, the exponential
moment over the hidden data of `c₀ · certSum` is at most `e^{c·Z(p)}`, with `Z = Zq` the (Q1)/(B26)
score of the path. RD14 uses it with `c₀` first, then any target rate `c > 0` (a fraction of the
(B26) rate `c*`), then every base `Bc ≥ B₀(c₀, c)` (`Bc` is the request base `B` up to the fixed
power of W-D §3.4 Step 2: a radius-`h` certificate certifies requests of length `q ≥ h/C`).  A
**named input** on the certificate predicate (to be discharged for the concrete predicate of
D7-Q by RD14 with SC-LEVELS' (N18) and (N5)); together with `CertVanish` it is S13's one
certificate lemma (`CertSpec`).  The trivial predicate is excluded (`certCount_true_excluded`). -/
def CertCount (t : ℕ) (c₀ Bc c : ℝ) (Zq : Pth → ℝ) (certEv : Pth → In.Hid → ℕ → ℕ → Prop) :
    Prop :=
  ∀ p, MeasureTheory.Integrable (fun η => Real.exp (c₀ * certSum K In t Bc certEv p η)) In.μH ∧
    ∫ η, Real.exp (c₀ * certSum K In t Bc certEv p η) ∂In.μH ≤ Real.exp (c * Zq p)

/-- **S13's one certificate lemma, as the specification of the certificate predicate**: the
vanishing half (`CertVanish`, used by RD4 through `cert_issued`) and the count half (`CertCount`,
used by RD14) for the **same** predicate. -/
def CertSpec (t : ℕ) (c₀ Bc c : ℝ) (Zq : Pth → ℝ) (certEv : Pth → In.Hid → ℕ → ℕ → Prop) : Prop :=
  CertVanish K In t certEv ∧ CertCount K In t c₀ Bc c Zq certEv

/-- **Non-vacuity of the count half** (P16 rule 5; statement review v1, P3): the trivial predicate
`certEv := True` violates `CertCount` at every path whose score is small against its length
(`c·Z(p) < c₀ B⁻¹ (t+1)`), under a probability law of the hidden data. **Proved.** -/
theorem certCount_true_excluded (t : ℕ) (c₀ Bc c : ℝ) (Zq : Pth → ℝ)
    [MeasureTheory.IsProbabilityMeasure In.μH] (hc₀ : 0 < c₀) (hBc : 0 < Bc) (p : Pth)
    (hZ : c * Zq p < c₀ * (Bc⁻¹ * ((t : ℝ) + 1))) :
    ¬ CertCount K In t c₀ Bc c Zq (fun _ _ _ _ => True) := by
  intro h
  obtain ⟨-, hle⟩ := h p
  set S0 : ℝ := ∑ h ∈ Icc 1 (K.Hc + 1), Bc⁻¹ ^ h * ((t : ℝ) + 1) with hS0
  have hcs : ∀ η, certSum K In t Bc (fun _ _ _ _ => True) p η = S0 := by
    intro η
    unfold certSum
    refine Finset.sum_congr rfl fun h _ => ?_
    beta_reduce
    rw [Finset.filter_congr_decidable, Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.card_range]
    push_cast
    ring
  have hint : ∫ η, Real.exp (c₀ * certSum K In t Bc (fun _ _ _ _ => True) p η) ∂In.μH =
      Real.exp (c₀ * S0) := by
    simp only [hcs]
    simp
  rw [hint, Real.exp_le_exp] at hle
  have hS : Bc⁻¹ * ((t : ℝ) + 1) ≤ S0 := by
    have hmem : (1 : ℕ) ∈ Icc 1 (K.Hc + 1) := by simp
    have := Finset.single_le_sum (f := fun h => Bc⁻¹ ^ h * ((t : ℝ) + 1))
      (fun h _ => by positivity) hmem
    simpa [hS0] using this
  have := mul_le_mul_of_nonneg_left hS hc₀.le
  linarith


end Cert

/-! ## 4. FILTER: R04 Lemma A, Lemma F (c) (proved) and helpers -/

namespace Filter

variable {V : Type*} [DecidableEq V]

/-- **R04 Lemma A (natural runs)** (proved): "For every genuine leg A of a row at i: n(A) = 0 if A is not on a
designated successor slot; n(A) ≤ max(0, s_i − i − β) otherwise." -/
theorem filterA_runs (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row) (A : List V)
    (hA : A ∈ X.legs r) :
    (A ∉ X.succSlot r → X.nrun r A = 0) ∧ (A ∈ X.succSlot r → X.nrun r A ≤ X.stop r - X.pos r - β) := by
  refine ⟨fun hns => ?_, fun hs => hX.i2 r A hs⟩
  have h3 := hX.i3 r A hA hns
  unfold FGeom.nrun
  match A, h3 with
  | _ :: b :: rest, h3 =>
      simp only [natRun]
      rw [if_neg]
      rintro ⟨hb, -⟩
      apply h3
      simp [hb]
  | [_], _ => simp [natRun]
  | [], _ => simp [natRun]

/-- **Lemma F (c) — self-hit** (proved; R04 §3: "For every shifted witness into the preceding stretch of the
row's own interval: `k < i`"). -/
theorem filter_c (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row) (A : List V)
    (k : ℕ) (hw : X.IsStrW r A k (X.owner r)) : k < X.pos r := by
  obtain ⟨hA, -, hk2, z, hz, hzk⟩ := hw
  have hμ := hX.d5_issue r
  by_contra hge
  have hk : k = X.pos r := by omega
  rcases hzk with hzv | hlt
  · have h1b := hX.i1b r A hA
    rw [hz, hzv, hk] at h1b
    exact h1b rfl
  · omega

/-- **Helper for Lemma F (e′)** (statement review v1, P6: relabelled; this is `Finset.mul_sum`).
R04 §3: "`𝟙_F` depends only on the records … So it is the same for all (U2), (B22) and (Z4) pieces of
a label, and can be carried through those expansions as a multiplier". Only the arithmetic shell is
here: inserting a record-level indicator commutes with a finite sum. The content of (e′) — that the
true filter indicator is a function of records, hence constant across the (U2), (B22) and (Z4)
pieces of a label — is **not** proved here; it is an open FGEOM / D6-VALS obligation (design log
§12.4). -/
theorem filter_mul_sum (X : FGeom V) (Dc : ℕ) (un : List (X.Row × X.Row × List V × List V))
    (sh : List (X.Row × List V × ℕ)) {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    ∑ i ∈ s, (X.filterInd Dc un sh : ℂ) * c i = (X.filterInd Dc un sh : ℂ) * ∑ i ∈ s, c i := by
  rw [Finset.mul_sum]

/-- **Helper for Lemma F (f) — (G9), arithmetic part** (statement review v1, P6: relabelled; the
geometric premise `htri : dist ≤ m + D_c` and the (I4) premise are hypotheses on a free real, so (f)
is **not** proved until it is stated on `FGeom` and the records — open FGEOM obligation) (R04 §3: "If in addition (I4) holds, then every
unshifted witness whose arriving row is ordinary, with arm length m and receiving prefix of depth t,
satisfies `t ≤ C_1(1+m)`, where `C_1 = (D_c + C_Z + 1)/δ`"; §4.9: "dist(v_o, w) ≤ m + D_c. … (I4)
gives dist(w, v_o) ≥ δt − C_Z"): with the two distance facts as hypotheses, the (G9) test passes at
`C₁ = ⌈(D_c + C_Z + 1)/δ⌉`. -/
theorem filter_g9 (δ CZ : ℝ) (hδ : 0 < δ) (hCZ : 0 ≤ CZ) (Dc m t : ℕ) (dist : ℝ)
    (hI4 : δ * t - CZ ≤ dist) (htri : dist ≤ m + Dc) :
    FGeom.FG9 ⌈((Dc : ℝ) + CZ + 1) / δ⌉₊ m t := by
  unfold FGeom.FG9
  have h1 : (t : ℝ) ≤ ((Dc : ℝ) + CZ + 1) / δ * (1 + m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith
  have h2 : ((Dc : ℝ) + CZ + 1) / δ * (1 + m) ≤ (⌈((Dc : ℝ) + CZ + 1) / δ⌉₊ : ℝ) * (1 + m) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast le_trans h1 h2

end Filter

/-- **Helper: (I2) with `β = 4B_buf + 3 − B`, arithmetic part only** (statement review v1, P6:
relabelled; its premise `n ≤ λ + B + 1` is an SC-PROJECTION input, node FGEOM) (R04 §5.2: "In all cases
`n(A) ≤ λ + B + 1 ≤ g − (4B_buf + 3 − B) = s_i − i − β`", with `λ := (1−ω)g − 4B_buf − 4`): from
the case reading of (K4) and the block layout (`n ≤ λ + B + 1`, an SC-PROJECTION input) and
`λ + 4B_buf + 4 ≤ g` (`ω ≥ 0`), the natural run is at most `g − β`. -/
theorem i2_buffer (K : PhiConst) (hK : K.Ok) (lam n gap : ℕ) (hlam : lam + 4 * K.Bbuf + 4 ≤ gap)
    (hn : n ≤ lam + K.Blast + 1) : n + K.beta ≤ gap := by
  obtain ⟨-, -, -, hB, -⟩ := hK
  unfold PhiConst.beta
  omega

end CritFPTAS.SC.Phi
