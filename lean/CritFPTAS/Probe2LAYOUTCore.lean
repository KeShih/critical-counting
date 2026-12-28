import CritFPTAS.Probe2LAYOUTTree
import CritFPTAS.ProbeG9Core
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Probe 2, track LAYOUT, part 2: the arithmetic of the layout facts (`Probe2LAYOUTCore`)

Probe round 2, track LAYOUT.  Report: `reports/simplify/probe2/LAYOUT-lean.md`.  Outside the root;
imports `Probe2LAYOUTTree`, the round-1 probe core `ProbeG9Core` (compiled into the private farm)
and Mathlib.

**Status: FORMAL-COND.**  Each structure below lists layout facts as named hypotheses.  Each
field is one step of the informal argument and cites its source line (`proof/*.md`) or the
derivations `reports/simplify/probe2/LAYOUT-derivation-A.md` (A) and `-B.md` (B).  The
theorems derive what the consumers (G9, K5, R04, cover §4) use.  §5 then **discharges** the
block-layout fields from the explicit tree model of `Probe2LAYOUTTree`, so those become FORMAL
relative to that model.  The padding and buffer fields stay hypotheses (definitions of
`cover.md:7, 21`).

## Named hypotheses

`SiteLayout L b kind mn mx disp` (one trajectory vertex, displacement `disp` from its piece root;
`mn`, `mx` = minimum / maximum pin depth at the piece root in the pre-promotion tree `T⁰`):
* `balanced` — `cuts.md:3, 47` (Lemma BAL; A §2.2, B B1): `mx ≤ 4·mn`.
* `rule_reg`, `rule_last` — `projection.md:19` ("use a regular block if the minimum pin depth is at
  least `L+b+2`, and a last piece otherwise"), read on `T⁰` (LA-2 / LR2).
* `disp_reg` — `projection.md:19` (a regular block is the set of vertices at distance `< L`).
* `disp_last` — a last piece is the whole subtree of its root; `T₂ ⊆ T⁰` because promotions
  (`projection.md:104`) and shortening (`shortening.md:13`) only delete.
* `disp_short` — `shortening.md:13` ("the full piece with pins `b+1` steps below the root").

`PromSite b mnA mxA` (a promoted vertex `a`):
* `parent_of_pin` — `projection.md:12, 104` (a real terminal occurrence `(v,a)`: `a` is the parent
  of the pin `v`, so `mn(a) = 1`);
* `balanced` — `cuts.md:47`.

`RegularAfter L b mn0 mn1 mn2` (a regular root, before / after shortening / after promotions):
* `regular` — `projection.md:19` on `T⁰`;
* `short` — `shortening.md:13` (stops at relative depth `≥ L`, pins `b+1` below the stopped root);
* `prom` — `projection.md:104` (one-step promotions).

`PadFacts` (`cover.md:7`, R-G1): `ell0` (`ℓ₀ = 1`), `gpos`, `span`, `disjoint` (padded spans
`[α−ℓ₀, ω+g−ℓ₀]` pairwise disjoint), `markD` ("A mark of a `D` word is its issuing pivot"),
`markOP` ("its first path site including a possible predecessor pin"), `wall` (the terminal wall,
end conventions), `issD` / `issOP` (issuing positions of the owners).

`BufFacts Blast D0 Bbuf g` (`cover.md:7, 21, 26`; R04 §2.3): `cover`, `buf`, `gap`.
-/

namespace CritFPTAS.Probe2Layout

open PTree

/-! ## 1. Block-layout lengths and the site displacement `h₀` -/

/-- **`B_last := K_bal(L+b+1)` with `K_bal = 4`** (repair LA-1 / LR1; `cuts.md:47`,
`projection.md:19`). -/
def Blast (L b : ℕ) : ℕ := 4 * (L + b + 1)

/-- The kinds of piece of the layout (`projection.md:19`, `shortening.md:13`). -/
inductive PieceKind
  | regular
  | last
  | short
  deriving DecidableEq

/-- **The layout facts at one trajectory vertex** (named steps; see the module docstring). -/
structure SiteLayout (L b : ℕ) (kind : PieceKind) (mn mx disp : ℕ) : Prop where
  /-- `cuts.md:3, 47` (Lemma BAL): `T⁰` is `4`-balanced at the piece root. -/
  balanced : mx ≤ 4 * mn
  /-- `projection.md:19`, on `T⁰` (LA-2): a regular root has minimum pin depth `≥ L+b+2`. -/
  rule_reg : kind = .regular → L + b + 2 ≤ mn
  /-- `projection.md:19`, on `T⁰` (LA-2): otherwise the root is a last piece. -/
  rule_last : kind = .last → mn ≤ L + b + 1
  /-- `projection.md:19`: a regular block is the set of vertices at distance `< L`. -/
  disp_reg : kind = .regular → disp + 1 ≤ L
  /-- A last piece is the whole subtree of its root; `T₂ ⊆ T⁰` (`projection.md:104`,
  `shortening.md:13` only delete). -/
  disp_last : kind = .last → disp ≤ mx
  /-- `shortening.md:13`: "the full piece with pins `b+1` steps below the root". -/
  disp_short : kind = .short → disp ≤ b + 1

/-- **`h₀ ≤ B_last`** (A §2.5 (v), B §3.2 (f)): every trajectory vertex lies within
`B_last = 4(L+b+1)` of its piece root, pins included.  So `h₀ ≤ B_last + 1` (round 1) holds with one
unit of slack. -/
theorem site_disp_le {L b mn mx disp : ℕ} {kind : PieceKind} (h : SiteLayout L b kind mn mx disp) :
    disp ≤ Blast L b := by
  unfold Blast
  cases kind with
  | regular => have := h.disp_reg rfl; omega
  | last => have := h.disp_last rfl; have := h.rule_last rfl; have := h.balanced; omega
  | short => have := h.disp_short rfl; omega

theorem site_disp_le_succ {L b mn mx disp : ℕ} {kind : PieceKind}
    (h : SiteLayout L b kind mn mx disp) : disp ≤ Blast L b + 1 := by
  have := site_disp_le h; omega

/-- **`h₀ = max(L−1, B_last, b+1) = B_last`** (A §2.5 (v)). -/
theorem h0_eq (L b : ℕ) : max (L - 1) (max (Blast L b) (b + 1)) = Blast L b := by
  unfold Blast; omega

/-- **The literal `B = b+L+2` fails** (A §2.5 (ii), B X1).  The tight last piece has depth
`B_last > (b+L+2) + 1`, so `h₀ ≤ B+1` is false.  Moreover `B_last > 2(b+L+2) + 1`, so "within
`2B+1` steps" (`shortening.md:32`) is false.  The tight piece is `PTree.last_piece_tight`. -/
theorem literal_B_fails (L b : ℕ) (hLb : 1 ≤ L + b) :
    (b + L + 2) + 1 < Blast L b ∧ 2 * (b + L + 2) + 1 < Blast L b := by
  unfold Blast; omega

/-- **The repaired consumers of `B := B_last`** (LA-1 / LR1):
* G9 S1: `L + h₀ ≤ 3B+3` with `h₀ = B_last + 1` (the witness-free radius of `D_* = d^{3B+3}`,
  `shortening.md:11`);
* `shortening.md:32` "within `2B+1` steps": `L + h₀ ≤ 2B + 1`;
* `projection.md:19`: `B ≥ b + L + 2`. -/
theorem blast_consumers (L b : ℕ) :
    L + (Blast L b + 1) ≤ 3 * Blast L b + 3 ∧ L + (Blast L b + 1) ≤ 2 * Blast L b + 1 ∧
      b + L + 2 ≤ Blast L b := by
  unfold Blast; omega

/-! ## 2. Promotions and the post-promotion invariant -/

/-- **The facts at a promoted vertex `a`** (named steps). -/
structure PromSite (mnA mxA : ℕ) : Prop where
  /-- `projection.md:12, 104`: `a` is the parent of a pin, so its minimum pin depth is `1`. -/
  parent_of_pin : mnA = 1
  /-- `cuts.md:47`: balance at `a`. -/
  balanced : mxA ≤ 4 * mnA

/-- **(iii) Promotions** (A §2.5 (iii), B §3.2 (d)): the deleted subtree has depth `≤ 4`; `a` is
never a regular root (`mn ≥ L+b+2`) and never a shell site of a regular block (`mn ≥ b+2`,
`b ≥ 1`). -/
theorem prom_site {L b mnA mxA : ℕ} (h : PromSite mnA mxA) (hb : 1 ≤ b) :
    mxA ≤ 4 ∧ mnA < L + b + 2 ∧ mnA < b + 2 := by
  have := h.parent_of_pin; have := h.balanced; omega

/-- **The regular-root invariant across shortening and promotions** (named steps). -/
structure RegularAfter (L b : ℕ) (mn0 mn1 mn2 : ℕ) : Prop where
  /-- `projection.md:19`, on `T⁰`: the root is regular. -/
  regular : L + b + 2 ≤ mn0
  /-- `shortening.md:13`: stopped roots lie at relative depth `≥ L`, pins `b+1` below them. -/
  short : min mn0 (L + b + 1) ≤ mn1
  /-- `projection.md:104`: one-step promotions move every pin up by at most one. -/
  prom : mn1 ≤ mn2 + 1

/-- **LA-3 / LR3**: after shortening and promotions every pin below a regular root is at depth
`≥ L+b`, so every shell site has `b` complete levels (`t_s ∈ I_b`). The stronger `≥ L+b+1` of
K5-VERDICT R4 is refuted by `PTree.off_by_one`. -/
theorem regular_after {L b mn0 mn1 mn2 : ℕ} (h : RegularAfter L b mn0 mn1 mn2) : L + b ≤ mn2 := by
  have := h.regular; have := h.short; have := h.prom; omega

/-! ## 3. Padding and stop placement (`cover.md:7`, R-G1 `ℓ₀ = 1`) -/

/-- **The padding facts** for a finite family of owners (words and obstacles) on the backbone,
with integer positions.  Each field cites `cover.md:7` or R-G1. -/
structure PadFacts {ι : Type*} (owners : Finset ι) (g ℓ₀ wall : ℤ) (α ω μ : ι → ℤ)
    (isD : ι → Prop) (iss : ι → ℤ → Prop) : Prop where
  /-- R-G1 (PARAMS-SC #56): `ℓ₀ = 1` ("padding the left of each interval by at least one time"). -/
  ell0 : ℓ₀ = 1
  /-- `cover.md:7` "the minimum unused gap larger than `4B_buf+4`": in particular `g ≥ 1`. -/
  gpos : 1 ≤ g
  /-- `cover.md:7` ("the right by the rest of the gap"): `ℓ₀ ≤ g`. -/
  ell0_le : ℓ₀ ≤ g
  span : ∀ o ∈ owners, α o ≤ ω o
  /-- `cover.md:7` "so that disjointness implements the rule": the padded spans
  `[α−ℓ₀, ω+g−ℓ₀]` are pairwise disjoint. -/
  disjoint : ∀ o ∈ owners, ∀ o' ∈ owners, o ≠ o' →
    ω o + g - ℓ₀ < α o' - ℓ₀ ∨ ω o' + g - ℓ₀ < α o - ℓ₀
  /-- `cover.md:7` "A mark of a `D` word is its issuing pivot" (inside its span). -/
  markD : ∀ o ∈ owners, isD o → α o ≤ μ o ∧ μ o ≤ ω o
  /-- `cover.md:7` "An `O,P` word or obstacle can use its first path site including a possible
  predecessor pin". -/
  markOP : ∀ o ∈ owners, ¬ isD o → α o - 1 ≤ μ o ∧ μ o ≤ α o
  /-- `cover.md:7` "Include the terminal wall" (end conventions: after every span by `≥ g`). -/
  wall : ∀ o ∈ owners, ω o + g ≤ wall
  /-- `cover.md:7` "A `D` word with padding is still a single insertion point": its only issuing
  position is its pivot. -/
  issD : ∀ o ∈ owners, isD o → ∀ k, iss o k → k = μ o
  /-- Issuing positions of `O,P` words and obstacles lie in their spans. -/
  issOP : ∀ o ∈ owners, ¬ isD o → ∀ k, iss o k → α o ≤ k ∧ k ≤ ω o

/-- The set of marks (all owners' marks and the terminal wall). -/
def marks {ι : Type*} (owners : Finset ι) (wall : ℤ) (μ : ι → ℤ) : Set ℤ :=
  {m | m = wall ∨ ∃ o ∈ owners, μ o = m}

/-- **Marks lie in their padded spans** (`cover.md:7` "the marks lie in the padded span"), given
`ℓ₀ = 1`. -/
theorem marks_in_padded {ι : Type*} {owners : Finset ι} {g ℓ₀ wall : ℤ} {α ω μ : ι → ℤ}
    {isD : ι → Prop} {iss : ι → ℤ → Prop} (h : PadFacts owners g ℓ₀ wall α ω μ isD iss) :
    ∀ o ∈ owners, α o - ℓ₀ ≤ μ o ∧ μ o ≤ ω o + g - ℓ₀ := by
  intro o ho
  have e := h.ell0; have hg := h.ell0_le; have hs := h.span o ho
  by_cases hD : isD o
  · have := h.markD o ho hD; constructor <;> omega
  · have := h.markOP o ho hD; constructor <;> omega

/-- **`ℓ₀ ≥ 1` is necessary** for "the marks lie in the padded span": with `ℓ₀ = 0` an `O,P` owner
whose mark is a predecessor pin (`μ = α − 1`) has its mark outside `[α−ℓ₀, ω+g−ℓ₀]`. -/
theorem ell0_needed {α μ : ℤ} (hμ : μ = α - 1) : ¬ (α - 0 ≤ μ) := by omega

/-- **(D4\*) and the default-stop lower bound** (A §2.6 Pad-3, B §4; R04 F1, G9 R-7).  Let `W` be
a `D` owner whose pivot `i = μ W` issues a direction, and let `s ∈ marks` be the next mark after
`i` (the (K4) stop, `cover.md:7` "The next mark after a direction determines the stop").  Then
* `s ≤ k` for every issuing position `k > i` of another owner (D4\*);
* `i + g ≤ s` (the default stop is at least `g` ahead). -/
theorem pad_stop {ι : Type*} {owners : Finset ι} {g ℓ₀ wall : ℤ} {α ω μ : ι → ℤ}
    {isD : ι → Prop} {iss : ι → ℤ → Prop} (h : PadFacts owners g ℓ₀ wall α ω μ isD iss)
    {W : ι} (hW : W ∈ owners) (hWD : isD W) {i s : ℤ} (hi : i = μ W)
    (hs : s ∈ marks owners wall μ) (his : i < s)
    (hfirst : ∀ m ∈ marks owners wall μ, i < m → s ≤ m) :
    (∀ o ∈ owners, o ≠ W → ∀ k, iss o k → i < k → s ≤ k) ∧ i + g ≤ s := by
  have hWspan := h.markD W hW hWD
  have hg := h.gpos
  constructor
  · intro o ho hne k hk hik
    -- `o` lies after `W`: otherwise its issuing positions precede `i`
    have hside := h.disjoint W hW o ho hne.symm
    have hafter : ω W + g < α o := by
      rcases hside with h1 | h1
      · omega
      · exfalso
        have hso := h.span o ho
        by_cases hD : isD o
        · have := h.issD o ho hD k hk; have := h.markD o ho hD; omega
        · have := h.issOP o ho hD k hk; omega
    -- its mark is a mark after `i`, and it precedes `k`
    have hμk : μ o ≤ k := by
      by_cases hD : isD o
      · have := h.issD o ho hD k hk; omega
      · have := h.issOP o ho hD k hk; have := h.markOP o ho hD; omega
    have hμi : i < μ o := by
      by_cases hD : isD o
      · have := h.markD o ho hD; omega
      · have := h.markOP o ho hD; omega
    exact le_trans (hfirst (μ o) (Or.inr ⟨o, ho, rfl⟩) hμi) hμk
  · rcases hs with hsw | ⟨o, ho, hos⟩
    · have := h.wall W hW; omega
    · by_cases hne : o = W
      · subst hne; omega
      · have hside := h.disjoint W hW o ho (Ne.symm hne)
        rcases hside with h1 | h1
        · by_cases hD : isD o
          · have := h.markD o ho hD; omega
          · have := h.markOP o ho hD; omega
        · exfalso
          have hso := h.span o ho
          by_cases hD : isD o
          · have := h.markD o ho hD; omega
          · have := h.markOP o ho hD; omega

/-- The next mark exists (the wall is a mark after `i`), so the stop of `pad_stop` is well defined:
the least mark after `i`. -/
theorem exists_first_mark {ι : Type*} {owners : Finset ι} {g ℓ₀ wall : ℤ} {α ω μ : ι → ℤ}
    {isD : ι → Prop} {iss : ι → ℤ → Prop} (h : PadFacts owners g ℓ₀ wall α ω μ isD iss)
    {W : ι} (hW : W ∈ owners) (hWD : isD W) {i : ℤ} (hi : i = μ W) :
    ∃ s ∈ marks owners wall μ, i < s ∧ ∀ m ∈ marks owners wall μ, i < m → s ≤ m := by
  classical
  -- the marks after `i` form a finite nonempty set of integers
  set S : Finset ℤ := (insert wall (owners.image μ)).filter (fun m => i < m) with hS
  have hwS : wall ∈ S := by
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    have := h.wall W hW; have := h.markD W hW hWD; have := h.gpos; omega
  have hne : S.Nonempty := ⟨wall, hwS⟩
  have hsS := Finset.mem_filter.1 (S.min'_mem hne)
  refine ⟨S.min' hne, ?_, hsS.2, fun m hm him => ?_⟩
  · rcases Finset.mem_insert.1 hsS.1 with h1 | h2
    · exact Or.inl h1
    · obtain ⟨o, ho, h3⟩ := Finset.mem_image.1 h2
      exact Or.inr ⟨o, ho, h3⟩
  · have hmS : m ∈ S := by
      refine Finset.mem_filter.2 ⟨?_, him⟩
      rcases hm with h1 | ⟨o, ho, h2⟩
      · exact Finset.mem_insert.2 (Or.inl h1)
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨o, ho, h2⟩))
    exact S.min'_le m hmS

/-! ## 4. Buffer, the (K4) bound and the consumers -/

/-- **The buffer facts** (named steps). -/
structure BufFacts (Blast D0 Bbuf g : ℕ) : Prop where
  /-- `cover.md:21` "This covers all block and last-piece displacements": `D₀ ≥ B_last`. -/
  cover : Blast ≤ D0
  /-- `cover.md:7` "chosen larger than the maximal block displacements by a sufficiently large
  constant"; R04 §2.3: `B_buf ≥ B_last + D_c`, `D_c = D₀ + 1`; `cover.md:26` (`D₀` before
  `B_buf`). -/
  buf : Blast + (D0 + 1) ≤ Bbuf
  /-- `cover.md:7` "Take the minimum unused gap larger than `4B_buf+4`". -/
  gap : 4 * Bbuf + 4 < g

/-- **The (K4) bound** `λ = (1−ω)g − 4B_buf − 4` (`projection.md:66–67`). -/
noncomputable def lamK (ω : ℝ) (g Bbuf : ℕ) : ℝ := (1 - ω) * g - 4 * Bbuf - 4

/-- **The depth of the last block boundary `a`** (`projection.md:68`: "the depth `l` from `x` is a
multiple of `L` and `1+l` is within this bound"). -/
noncomputable def la (L : ℕ) (lam : ℝ) : ℕ := L * ⌊(lam - 1) / L⌋₊

/-- `1 + l_a ≤ λ` whenever a boundary exists (`λ ≥ 1`), and `l_a` is the largest multiple of `L`
with this property. -/
theorem la_spec {L : ℕ} (hL : 1 ≤ L) {lam : ℝ} (hlam : 1 ≤ lam) :
    1 + (la L lam : ℝ) ≤ lam ∧ lam < 1 + (L * (⌊(lam - 1) / L⌋₊ + 1) : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h0 : 0 ≤ (lam - 1) / L := div_nonneg (by linarith) hL'.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((lam - 1) / L)
  unfold la
  push_cast
  constructor
  · have : (L : ℝ) * ⌊(lam - 1) / L⌋₊ ≤ L * ((lam - 1) / L) := mul_le_mul_of_nonneg_left h1 hL'.le
    rw [mul_div_cancel₀ _ hL'.ne'] at this
    linarith
  · have : (L : ℝ) * ((lam - 1) / L) < L * (⌊(lam - 1) / L⌋₊ + 1) := mul_lt_mul_of_pos_left h2 hL'
    rw [mul_div_cancel₀ _ hL'.ne'] at this
    linarith

/-- **The (K4) natural-run bound feeds G9's `succ_upper`** (B §3.2 (h); G9 `RootSteps.succ_upper`
with `β = 4B_buf + 4`): a natural run `N ≤ 1 + l_a` gives `N + (4B_buf+4) ≤ (1−ω)g`. -/
theorem succ_upper_of_la {L g Bbuf N : ℕ} (hL : 1 ≤ L) {ω : ℝ} (hlam : 1 ≤ lamK ω g Bbuf)
    (hN : N ≤ 1 + la L (lamK ω g Bbuf)) : (N : ℝ) + (4 * Bbuf + 4) ≤ (1 - ω) * g := by
  have := (la_spec hL hlam).1
  have hN' : (N : ℝ) ≤ 1 + la L (lamK ω g Bbuf) := by exact_mod_cast hN
  have hl : lamK ω g Bbuf = (1 - ω) * g - 4 * Bbuf - 4 := rfl
  linarith

/-- **The buffer consumers** (A §2.6 Buf, B §4):
* G9 S3: `β′ = 4B_buf + 4 > 0`;
* R04 (I2): `β = 4B_buf + 3 − B_last ≥ D_c + 2` with `D_c = D₀ + 1`;
* cover §4 (`cover.md:56`, "The earlier one cannot follow the natural path for `j−i−D₀−1`
  steps"): `4B_buf + 3 − B_last > D₀ + 1`;
* PARAMS-SC #51: `g > 4B_buf + 4`, and `g ≥ 6` once `B_buf ≥ 1`. -/
theorem buffer_consumers {Blast D0 Bbuf g : ℕ} (h : BufFacts Blast D0 Bbuf g) :
    0 < 4 * Bbuf + 4 ∧ (D0 + 1) + 2 ≤ 4 * Bbuf + 3 - Blast ∧ D0 + 1 < 4 * Bbuf + 3 - Blast ∧
      Blast ≤ Bbuf := by
  have := h.cover; have := h.buf; omega

/-- **The cover §4 run restriction** (`cover.md:56`; A §2.6): with `g_K ≤ j − i` and
`λ_K = (1−ω)g_K − 4B_buf − 4`, a last piece of height `≤ B_last` entered before the boundary leaves
the natural path before `j − i − D₀ − 1` steps: `λ_K + B_last + 1 < j − i − D₀ − 1`. -/
theorem cover_run {Blast D0 Bbuf g gK : ℕ} (h : BufFacts Blast D0 Bbuf g) {ω : ℝ} (hω : 0 ≤ ω)
    {ji : ℕ} (hgK : gK ≤ ji) :
    lamK ω gK Bbuf + Blast + 1 < (ji : ℝ) - D0 - 1 := by
  have hc := buffer_consumers h
  unfold lamK
  have h1 : (1 - ω) * (gK : ℝ) ≤ gK := by nlinarith [(Nat.cast_nonneg gK : (0 : ℝ) ≤ gK)]
  have h2 : (gK : ℝ) ≤ ji := by exact_mod_cast hgK
  have h3 : (D0 : ℝ) + 1 + Blast < 4 * Bbuf + 3 := by
    have : D0 + 1 + Blast < 4 * Bbuf + 3 := by have := h.buf; omega
    exact_mod_cast this
  linarith

/-- **`K₉ = D_c + C_Z`** with `C_Z = (1+δ)h₀ + δ`, `h₀ = B_last + 1`, `D_c = D₀ + 1` (G9-VERDICT
R1; PARAMS-SC row `B.K9`). -/
noncomputable def K9 (δ : ℝ) (D0 Blast : ℕ) : ℝ := (D0 + 1 : ℝ) + CritFPTAS.ProbeG9.CZ δ (Blast + 1)

/-- **The layout feeds G9's `SiteSteps`** with `h₀ = B_last + 1`: a site at pivot depth
`r = ry + disp` on the tree route of its piece root (`dy ≤ ds + disp` by the triangle
inequality) satisfies `SiteSteps (B_last + 1)`. -/
theorem siteSteps_of_layout {L b mn mx disp : ℕ} {kind : PieceKind}
    (h : SiteLayout L b kind mn mx disp) {r ry ds dy : ℕ} (hr : r = ry + disp)
    (htri : dy ≤ ds + disp) : CritFPTAS.ProbeG9.SiteSteps (Blast L b + 1) r ry ds dy := by
  have := site_disp_le h
  exact ⟨by omega, by omega, by omega⟩

/-- **The consumer bundle** (FORMAL-COND on the named layout, buffer and (K4) facts).  For a
trajectory vertex with layout facts `hs`, a regular root with `hr`, a promoted vertex with `hp`
and buffer facts `hb`:
* `disp ≤ h₀ = B_last + 1` and the repaired radii (`blast_consumers`);
* shell values in `I_b` (`L+b ≤ mn₂`);
* the deleted piece at a promotion has depth `≤ 4`, and `a` is no regular root or shell site;
* the buffer inequalities of G9 / R04 / cover §4. -/
theorem layout_consumers {L b : ℕ} (hb1 : 1 ≤ b) {kind : PieceKind} {mn mx disp mn0 mn1 mn2 mnA mxA
    D0 Bbuf g : ℕ} (hs : SiteLayout L b kind mn mx disp) (hr : RegularAfter L b mn0 mn1 mn2)
    (hp : PromSite mnA mxA) (hbuf : BufFacts (Blast L b) D0 Bbuf g) :
    disp ≤ Blast L b + 1 ∧ L + (Blast L b + 1) ≤ 3 * Blast L b + 3 ∧ L + b ≤ mn2 ∧
      (mxA ≤ 4 ∧ mnA < L + b + 2 ∧ mnA < b + 2) ∧
      (0 < 4 * Bbuf + 4 ∧ (D0 + 1) + 2 ≤ 4 * Bbuf + 3 - Blast L b) := by
  refine ⟨site_disp_le_succ hs, (blast_consumers L b).1, regular_after hr, prom_site hp hb1, ?_⟩
  have := buffer_consumers hbuf
  exact ⟨this.1, this.2.1⟩

/-! ## 5. Discharge of the block-layout fields in the tree model -/

/-- **The tree model provides `SiteLayout`** at a last-piece root of a `4`-balanced `T⁰`, for every
vertex of the piece (path `p` below the root, `disp = |p|`). -/
theorem siteLayout_last_of_tree {n L b : ℕ} {t s : PTree n} (hb : Balanced 4 t)
    (hl : ¬ PTree.IsRegular L b t) (p : List (Fin (n + 1))) (hp : sub t p = some s) :
    SiteLayout L b .last (mn t) (mx t) p.length := by
  have h1 := length_add_mx_sub_le p hp
  unfold PTree.IsRegular at hl
  exact ⟨hb.mx_le, (fun h => nomatch h), fun _ => by omega, (fun h => nomatch h),
    fun _ => by omega, (fun h => nomatch h)⟩

/-- **The tree model provides `SiteLayout`** at a block vertex of a regular root (`|p| < L`). -/
theorem siteLayout_reg_of_tree {n L b : ℕ} {t : PTree n} (hb : Balanced 4 t)
    (hr : PTree.IsRegular L b t) (p : List (Fin (n + 1))) (hpL : p.length + 1 ≤ L) :
    SiteLayout L b .regular (mn t) (mx t) p.length :=
  ⟨hb.mx_le, fun _ => hr, (fun h => nomatch h), fun _ => hpL, (fun h => nomatch h),
    (fun h => nomatch h)⟩

/-- **The tree model provides `SiteLayout`** in a shortened piece (`shortening.md:13`): the
stopped root `t` is replaced by `cap (b+1) t`, and every vertex of it is within `b+1` (the
regularity of `t` is not needed for this field). -/
theorem siteLayout_short_of_tree {n L b : ℕ} {t s : PTree n} (hb : Balanced 4 t)
    (p : List (Fin (n + 1))) (hp : sub (cap (b + 1) t) p = some s) :
    SiteLayout L b .short (mn t) (mx t) p.length := by
  have h1 := length_add_mx_sub_le p hp
  have h2 := mx_cap_le t (b + 1)
  exact ⟨hb.mx_le, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
    (fun h => nomatch h), fun _ => by omega⟩

/-- **The tree model provides `PromSite`** at a promoted vertex of a `4`-balanced tree. -/
theorem promSite_of_tree {n : ℕ} {c : Fin (n + 1) → PTree n} {i : Fin (n + 1)}
    (hb : Balanced 4 (node c)) (h : c i = leaf) : PromSite (mn (node c)) (mx (node c)) :=
  ⟨mn_cut h, hb.mx_le⟩

/-- **The tree model provides `RegularAfter`** for a regular root of `T⁰` shortened at relative
depth `≥ L` and then promoted. -/
theorem regularAfter_of_tree {n L b : ℕ} {t t₁ t₂ : PTree n} (hr : PTree.IsRegular L b t)
    (hs : Short b L t t₁) (hp : Prom t₁ t₂) : RegularAfter L b (mn t) (mn t₁) (mn t₂) :=
  ⟨hr, mn_short hs, mn_le_prom hp⟩

/-- **The literal K5-R4 form of `RegularAfter`'s conclusion fails** in the tree model: there are a
regular root, a shortening and a promotion with `RegularAfter` satisfied but `mn₂ = L+b`, so
`L+b+1 ≤ mn₂` is false (`PTree.off_by_one`). -/
theorem regularAfter_sharp {n : ℕ} (L b : ℕ) :
    ∃ mn0 mn1 mn2 : ℕ, RegularAfter L b mn0 mn1 mn2 ∧ ¬ (L + b + 1 ≤ mn2) := by
  obtain ⟨t, t₁, t₂, hr, hs, hp, he, -⟩ := PTree.off_by_one (n := n) L b
  exact ⟨_, _, _, regularAfter_of_tree hr hs hp, by omega⟩

/-- **`B_last` is attained** in the tree model (`PTree.last_piece_tight`): there is a `SiteLayout`
instance of a last piece with `disp = B_last` exactly, so `site_disp_le` is sharp. -/
theorem site_disp_sharp {n : ℕ} (L b : ℕ) :
    ∃ mn mx : ℕ, SiteLayout L b .last mn mx (Blast L b) := by
  obtain ⟨t, hb, hl, -, hmx⟩ := PTree.last_piece_tight (n := n) L b
  refine ⟨mn t, mx t, ?_⟩
  have := hb.mx_le
  unfold PTree.IsRegular at hl
  unfold Blast
  exact ⟨this, (fun h => nomatch h), fun _ => by omega, (fun h => nomatch h), fun _ => by omega,
    (fun h => nomatch h)⟩

/-! ## 6. Exact thresholds and non-vacuity -/

/-- **The exact R04 threshold** (A §2.6): `β = 4B_buf + 3 − B_last ≥ D_c + 2` iff
`B_last + D_c ≤ 4B_buf + 1`.  So A's `B_buf ≥ (B_last + D_c)/4` suffices, and so does B's
`B_buf ≥ B_last + D_c`. -/
theorem r04_beta_iff (Blast Dc Bbuf : ℕ) :
    Dc + 2 ≤ 4 * Bbuf + 3 - Blast ↔ Blast + Dc ≤ 4 * Bbuf + 1 := by omega

/-- **`PromSite` is realized**: the parent of a pin in the complete tree of depth `1`. -/
theorem promSite_nonvacuous {n : ℕ} :
    PromSite (mn (full 1 : PTree n)) (mx (full 1 : PTree n)) := by
  have hb : Balanced 4 (full 1 : PTree n) := by
    refine ⟨?_, fun _ => trivial⟩
    have h1 := mx_node_le (c := fun _ : Fin (n + 1) => (leaf : PTree n)) (k := 0) (fun _ => le_rfl)
    show mx (node fun _ => (leaf : PTree n)) ≤ 4 * mn (node fun _ => (leaf : PTree n))
    have h2 := one_le_mn_node (fun _ : Fin (n + 1) => (leaf : PTree n))
    omega
  exact promSite_of_tree (c := fun _ => leaf) (i := 0) hb rfl

/-- **`BufFacts` is realized** at the frozen choices `D₀ = B_last`, `B_buf = B_last + D₀ + 1`,
`g = 4B_buf + 5`. -/
theorem bufFacts_nonvacuous (L b : ℕ) :
    BufFacts (Blast L b) (Blast L b) (Blast L b + (Blast L b + 1))
      (4 * (Blast L b + (Blast L b + 1)) + 5) := ⟨le_rfl, le_rfl, by omega⟩

/-- **`PadFacts` is realized, and `pad_stop` is non-vacuous**: a `D` word on `[0,2]` with pivot `1`
and an `O` word on `[10,12]` whose mark is its predecessor pin `9`; `g = 5`, `ℓ₀ = 1`, wall `20`.
The padded spans `[−1,6]` and `[9,16]` are disjoint.  The stop after `i = 1` is the mark `9`, with
`1 + g ≤ 9 ≤ k` for every issuing position `k ∈ [10,12]` of the `O` word. -/
theorem padFacts_nonvacuous :
    PadFacts (Finset.univ : Finset (Fin 2)) 5 1 20 ![0, 10] ![2, 12] ![1, 9] (fun o => o = 0)
      (fun o k => (o = 0 ∧ k = 1) ∨ (o = 1 ∧ 10 ≤ k ∧ k ≤ 12)) ∧
    (9 : ℤ) ∈ marks (Finset.univ : Finset (Fin 2)) 20 ![1, 9] ∧
    (∀ m ∈ marks (Finset.univ : Finset (Fin 2)) 20 ![1, 9], (1 : ℤ) < m → 9 ≤ m) := by
  refine ⟨⟨rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inr ⟨1, by simp, rfl⟩,
    ?_⟩
  · intro o _; fin_cases o <;> simp
  · intro o _ o' _ hne
    fin_cases o <;> fin_cases o' <;> simp_all
  · intro o _ hD; fin_cases o <;> simp_all
  · intro o _ hD; fin_cases o <;> simp_all
  · intro o _; fin_cases o <;> simp
  · intro o _ hD k hk; fin_cases o <;> simp_all
  · intro o _ hD k hk; fin_cases o <;> simp_all
  · rintro m (rfl | ⟨o, -, rfl⟩) hm
    · norm_num
    · fin_cases o <;> simp_all

end CritFPTAS.Probe2Layout
