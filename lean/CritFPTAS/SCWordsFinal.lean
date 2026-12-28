import CritFPTAS.SCWordsCount
import CritFPTAS.SCWordsRun
import CritFPTAS.SCWordsCat
import CritFPTAS.SCWordsLocal
import CritFPTAS.SCWordsDefs
import CritFPTAS.SCWordsN_w9
import CritFPTAS.SCWordsN_w4_osc
import CritFPTAS.SCWordsN_l_run
import CritFPTAS.SCWordsN_lemmaN_att
import CritFPTAS.SCWordsN_rec_hist
import CritFPTAS.SCWordsN_rec_off
import CritFPTAS.SCWordsN_orig_shape_count
import CritFPTAS.SCWordsN_w3_tree
import CritFPTAS.SCWordsN_w2_mark
import CritFPTAS.SCWordsN_catP_leaf
import CritFPTAS.SCWordsN_w4_pb_in
import CritFPTAS.SCWordsN_w4_pb_far
import CritFPTAS.SCWordsN_w4_pb_adj
import CritFPTAS.SCWordsN_w4_blk_cover
import CritFPTAS.SCWordsN_w4_lip
import CritFPTAS.SCWordsN_w4_blk_eq
import CritFPTAS.SCWordsN_w4_blk_norm

/-!
# SC-WORDS assembly (`SCWordsFinal`): the skeleton with the proved node files substituted

Obligation `scwords`. Design log: `reports/SCWORDS-design.md` (§10 statement review, §11 the
round-1 proving plan).

From `namespace CritFPTAS.SC.Words` to the end, this file restates the frozen skeleton
`SCWordsNodes.lean` v1 verbatim, with every open node body replaced by its existing node proof.
The three original substitutions use `N.l_run`, `N.w4_osc`, `N.witness_sorted`, and
`N.sortedIn_card`; the remaining fourteen use the corresponding root-namespace `<node>_proof`
theorems from `SCWordsN_*.lean`. Dependencies are imported directly, including the W3 and W4
sub-node chains. All frozen nodes are now proved. This file never imports `SCWordsNodes`.
Not in the root.
-/

namespace CritFPTAS.SC.Words

open Real Finset

/-! ## 1. Frozen nodes -/

open CritFPTAS.SC.Phi in
/-- **LEMMA-N-ATT** (frozen, open; new in v1, design log §8 R1(b): the attached-piece Lemma N that
`w3_tree` needs). Source, `words.md:132–134`:
"The lengths at these possibly nonconstant choices thus use disjoint positions of the original
intervals and consumed gaps"; W-L Lemma N: "The intervals `W_j` belong to distinct pieces, are
pairwise disjoint, and lie in the final span". The root `lemmaN` (`d6phiFinal`) covers final free
words only; this is the same statement for the attached pieces ("Their treatment is in §5",
`words.md:32`).

For every final configuration, the working intervals of every attached piece are pairwise disjoint,
lie in its span and number at most its count `N` of original pieces. -/
theorem lemmaN_att {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ r ∈ attached f, r.wint.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) ∧
      (∀ I ∈ r.wint, r.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ r.e) ∧ r.wint.length ≤ r.N := by
  exact lemmaN_att_proof hc hg hf

open CritFPTAS.SC.Phi in
/-- **REC-HIST** (frozen, open; new in v1, statement review P3). Source, `packets.md:96`: "The
history of a decorated word costs `O(k+l)` letters by (W3) and its description proof"; W-L Lemma N:
"one bounded-alphabet record per stage; one nonnegative length per run"; `words.md:132`: "With
`O(1+k)` nonnegative lengths of total `l`".

For every final configuration, every free word and every attached piece records at most four events
per stage plus one per join (`hist.length ≤ 4·stg + jn`), and the run lengths of its history sum to
its continuation length (`runSum hist = l`). -/
theorem rec_hist {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.hist.length ≤ 4 * w.stg + w.jn ∧ runSum w.hist = w.l) ∧
      (∀ r ∈ attached f, r.hist.length ≤ 4 * r.stg + r.jn ∧ runSum r.hist = r.l) := by
  exact rec_hist_proof hc hg hf

open CritFPTAS.SC.Phi in
/-- **REC-OFF** (frozen, open; new in v1, statement review P3). Source, W-L Lemma N: "at each
nonconstant leaf choice (rows B1, C1, C3), a position in the current working interval";
`SCPhiWords.Ev`: "positions stored **relative** to the start of the working interval"; `words.md` §3
as quoted in `SCPhiWords.applyRun`: "Extend the specified span enough to include this success pivot"
(spans only grow).

For every final configuration, every offset recorded in the history of a free word or of an attached
piece is smaller than its final span, and every attached piece has `s ≤ e`. -/
theorem rec_off {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, ∀ ev ∈ w.hist, evOff ev < w.span) ∧
      (∀ r ∈ attached f, r.s ≤ r.e ∧ ∀ ev ∈ r.hist, evOff ev < r.span) := by
  exact rec_off_proof hc hg hf

/-- **ORIG-SHAPE-COUNT** (frozen, open; new in v1, statement review P1(b)). Source, `pivots.md:131`
(the originals' data, "at most exponential in `1+k`"); W-L §2.1: "Every original interval has input
degree `≥ 1`"; W-L Lemma C: "`c_1` bounds the span per unit degree of the original intervals".

There is `C_s ≥ 1` (depending on `d, c₁` only) such that for every `k` the original-shape lists of
total input degree `k` (`origShapes`) are finite and number at most `C_s^k`. This bounds the number
of placements' shape lists that can share one final record (`SCWordsDefs.origShape_mem`). -/
theorem orig_shape_count (d c₁ : ℕ) :
    ∃ Cs : ℕ, 1 ≤ Cs ∧ ∀ k : ℕ,
      (origShapes d c₁ k).Finite ∧ (origShapes d c₁ k).ncard ≤ Cs ^ k := by
  exact orig_shape_count_proof d c₁

open CritFPTAS.SC.Phi in
/-- **W3-TREE** (frozen, open). Source, `words.md:132–134`: "A continuation, apart from its length,
records only the success or exhaustion alternative and boundedly many choices at the end. … Each new
choice in (W5) costs a bounded factor per specified leaf. … Hence there is at most one factor
`C(1+m)` depending on the current length `m` before completion of this growing piece. … The lengths
at these possibly nonconstant choices thus use disjoint positions of the original intervals and
consumed gaps. Their sum is at most `C(1+k)+l`"; `pivots.md:131` (the originals' data, "at most
exponential in `1+k`"); W3X-lean §6 item 1: "The description tree is the root history [SKETCH]".

For `d ≥ 2`, `g ≥ 2` there are constants `Cv, A, Dp ≥ 1` (depending on `d, g, c₁` only) such that for
every `k, l` the normalized final free words (`descSet`) and the normalized attached pieces (`attSet`)
of degree `k` and continuation length `l` are finite and are covered by the leaves at length `l` of a
description tree whose stage nodes have at most `A` options and whose leaves satisfy the path
hypotheses (D1) `ao ≤ Cv^k`, (T), (N2), (N) and (C) with `C₀ = c₁ + 2g + 4` (`PathHyps`).

v1 (statement review P6; statement unchanged): this is a **pure cardinality node**. It asserts only
`ncard ≤ count` for some tree obeying the path hypotheses; it carries no map between leaves and
descriptions, and any injection of the descriptions into the leaves discharges it. The counters that
(K4) uses come from `descSet_counters` / `attSet_counters`, not from the tree. The identification of
the root history with a description tree (W3X-lean §6 item 1) is the expected *proof*, not the
statement. -/
theorem w3_tree {d g c₁ : ℕ} (hd : 2 ≤ d) (hg : 2 ≤ g) :
    ∃ Cv A Dp : ℕ, 1 ≤ Cv ∧ 1 ≤ A ∧ 1 ≤ Dp ∧ ∀ k l : ℕ,
      (∃ t : DTree, StageOK A t ∧ PathHyps Dp Cv (c₁ + 2 * g + 4) k l t ∧
        (descSet (d := d) g c₁ k l).Finite ∧ (descSet (d := d) g c₁ k l).ncard ≤ count Dp t l) ∧
      (∃ t : DTree, StageOK A t ∧ PathHyps Dp Cv (c₁ + 2 * g + 4) k l t ∧
        (attSet (d := d) g c₁ k l).Finite ∧ (attSet (d := d) g c₁ k l).ncard ≤ count Dp t l) := by
  exact w3_tree_proof hd hg

/-- **L-RUN** (frozen, open). Source, `words.md:104`: "Integrate the `a` intervening pivots with all
other spins held fixed. This replaces their vacancy product by the reciprocal of the partition function
of the intervening path with vacant ends and given sides. The unblocked sites split into path segments
of lengths `b`"; W3X-VERDICT §5.1: "SC-WORDS.L-RUN: On a clean segment:
`E[∏_{j≤a}V_{x_j} | rest] = 1/Z_a(β)`, with both ends vacant".

On an induced path `xs` of `G` inside the site set `S`, for every independent configuration `τ` of the
other sites, the hard-core weight at `λ_c` of the configurations agreeing with `τ` off the path is
`λ_c^{|τ|}·Z_a(β)`, where `β` is the blocked pattern of `xs` against `τ` (occupied outer path
neighbours count as blocking, which is the general form of "vacant ends"). -/
theorem l_run {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) (xs : List V) (hP : InducedPath G xs) (hxs : ∀ x ∈ xs, x ∈ S)
    (τ : Finset V) (hτ : τ ∈ indepSets G (S \ xs.toFinset)) :
    condSum G (lamc d) S xs τ = lamc d ^ τ.card * pathZb d (blockedPat G xs τ) :=
  N.l_run G d S xs hP hxs τ hτ

open CritFPTAS.SC.Phi in
/-- **W2-MARK** (frozen, open). Source, `words.md:25`: "Type `P` additionally has a nonempty product
of centered priority factors at distinct named departures within its span. Types `D,O` have none";
`SCPhiWords.lean` (root): the mark `μ` is "whether `w` carries a centered priority factor".

Every final free word of the root reduction of type `O` or `D` is unmarked, and every one of type `P`
is marked. -/
theorem w2_mark {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ w ∈ words f, (∀ x y, w.st = WSt.CO x y → w.mrk = false) ∧
      (∀ i, w.st = WSt.CD i → w.mrk = false) ∧ (∀ x, w.st = WSt.CP x → w.mrk = true) := by
  exact w2_mark_proof hc hg hf

/-- **CAT-P-LEAF** (frozen, open; new in v1, statement review P7). Source, `words.md:36`: "In
particular given a leaf parent vacant the leaf has occupation `p`"; `words.md:47`: "A leaf term
equals `Y_{u,x} f_x` where `f_x` omits the leaf `x`, taking the difference of `h_x` at vacant and
occupied `x` with parent vacant, and using zero at an occupied parent"; `Y_{u,x}=p(1-σ_u)-σ_x`,
`p = 1/d` (`words.md:7`).

On the formal path system, for an unfixed leaf `x` (second coordinate `≠ 0`) with parent pivot
`u = (x.1, 0)`, every function `h` satisfies
`(h − P_x h)(I) = Y_{u,x}(I)·(h(I with x vacant) − h(I with x occupied))`, the values off the
configuration space being `0` (`gExt`); at an occupied parent both sides vanish. -/
theorem catP_leaf {d m : ℕ} (hd : 2 ≤ d) {D : Finset (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : x ∈ Cat.catFree d m D) (hleaf : x.2 ≠ 0) (h : Cat.CatΩ d m D → ℝ) (I : Cat.CatΩ d m D) :
    h I - Cat.catP d m D x h I =
      yInc d (if (x.1, 0) ∈ I.1 then 1 else 0) (if x ∈ I.1 then 1 else 0) *
        (SCAn.Poisson.gExt (Cat.catGraph d m) h (I.1.erase x) -
          SCAn.Poisson.gExt (Cat.catGraph d m) h (insert x I.1)) := by
  exact catP_leaf_proof hd hx hleaf h I

/-- **W4-INV** (proved). Source, `words.md:43`: "The integral `h=∫_0^∞ e^{t𝓛}W dt` converges by the
zero mean and finite diameter, solves `-𝓛h=W`". The fixed solver `w4Solve` inverts `Σ_B (I − P_B)` on
mean-zero `W` (root POISSON-INV `poisson_inv` with the blocks as sites; connectivity from `hc_conn`,
every single flip lying inside the block of its pivot). -/
theorem w4_inv {d : ℕ} (hd : 2 ≤ d) {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (D : Finset (ℕ × ℕ))
    (W : Cat.CatΩ d m D → ℝ) (hW : Cat.MeanZero d m D W) :
    SCAn.Poisson.poissonOp (Cat.catWt d m D) (Cat.blkAgree d m D L) (Cat.blkIdx m L)
      (Cat.w4Solve d m D L W) = W := by
  have hμ : ∀ I, 0 < Cat.catWt d m D I := fun I =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d m) (fun v _ => Cat.catLam_pos hd v) I
  have hs : ∀ a ∈ Cat.blkIdx m L, Equivalence (Cat.blkAgree d m D L a) := fun a _ =>
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have hconn : ∀ x y : Cat.CatΩ d m D, Relation.ReflTransGen
      (fun x y => ∃ a ∈ Cat.blkIdx m L, Cat.blkAgree d m D L a x y) x y := by
    intro x y
    refine Relation.ReflTransGen.mono (fun I J hIJ' => ?_) _ _
      (SCAn.Poisson.hc_conn (Cat.catGraph d m) (Cat.catFree d m D) x y)
    obtain ⟨v, hv, hIJ⟩ := hIJ'
    have hvS : v ∈ Cat.catSites d m := (Finset.mem_sdiff.mp hv).1
    obtain ⟨ha, hvB⟩ := Cat.mem_blk_self hL hvS
    refine ⟨v.1, ha, ?_⟩
    unfold Cat.blkAgree
    unfold SCAn.Poisson.hcAgree at hIJ
    ext z
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hzB⟩
      have hzv : z ≠ v := fun h => hzB (h ▸ hvB)
      have h1 : z ∈ I.1.erase v := Finset.mem_erase.mpr ⟨hzv, hz⟩
      rw [hIJ] at h1
      exact ⟨(Finset.mem_erase.mp h1).2, hzB⟩
    · rintro ⟨hz, hzB⟩
      have hzv : z ≠ v := fun h => hzB (h ▸ hvB)
      have h1 : z ∈ J.1.erase v := Finset.mem_erase.mpr ⟨hzv, hz⟩
      rw [← hIJ] at h1
      exact ⟨(Finset.mem_erase.mp h1).2, hzB⟩
  exact (SCAn.Poisson.poisson_inv (𝕜 := ℝ) hμ hs hconn W hW).1

/-- **W4-PB-IN** (frozen, open; new in v1, sub-node of `w4_lip`). Source, `words.md:43`: "Given a
pair of configurations differing by one spin, `L` updates coalesce them".

If two configurations differ exactly at a site `z` of the block `B`, the block update gives them the
same value (they agree off `B`). -/
theorem w4_pb_in {d m : ℕ} {D : Finset (ℕ × ℕ)} (L a : ℕ) (f : Cat.CatΩ d m D → ℝ)
    (I J : Cat.CatΩ d m D) (z : ℕ × ℕ) (hIJ : I.1 \ J.1 ∪ J.1 \ I.1 = {z})
    (hz : z ∈ Cat.blkSites d m L a) :
    Cat.catPB d m D L a f I = Cat.catPB d m D L a f J := by
  exact w4_pb_in_proof L a f I J z hIJ hz

/-- **W4-PB-FAR** (frozen, open; new in v1, sub-node of `w4_lip`). Source, `words.md:43`: "Apart from
these only two can have different conditional laws, when the disagreement is at a neighboring
pivot".

If two configurations differ exactly at a site `z` outside the block `B` and adjacent to no site of
`B`, then for every `f` with one-flip bound `K` the two block updates differ by at most `K` (the
conditional laws of the block coincide, and the two exteriors differ by one flip). -/
theorem w4_pb_far {d m : ℕ} {D : Finset (ℕ × ℕ)} (hd : 2 ≤ d) (L a : ℕ) (f : Cat.CatΩ d m D → ℝ)
    {K : ℝ} (hf : Cat.LipLe f K) (I J : Cat.CatΩ d m D) (z : ℕ × ℕ)
    (hIJ : I.1 \ J.1 ∪ J.1 \ I.1 = {z}) (hz : z ∉ Cat.blkSites d m L a)
    (hfar : ∀ b ∈ Cat.blkSites d m L a, ¬ (Cat.catGraph d m).Adj z b) :
    |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| ≤ K := by
  exact w4_pb_far_proof hd L a f hf I J z hIJ hz hfar

/-- **W4-PB-ADJ** (frozen, open; new in v1, sub-node of `w4_lip`; the coupling estimate). Source,
`words.md:43`: "In such a block expose pivots successively starting at that end, using a common
uniform draw at each step. Occupancy conditional on a vacant predecessor has probability at most
`λ_c/(1+λ_c)<1`. Once the two spins agree all further draws can agree. Leaves coupled at equal parent
spins agree as well. Hence the expected number of new differences is at most `C_d`. Pins only
shorten the coupling. The graph of feasible flips has Hamming distance as its metric by removing
occupations before adding them".

There is `C_d ≥ 0` (depending on `d` only, chosen before the span, the pins, the block length and the
block) such that if two configurations differ exactly at a site `z` outside the block `B`, then for
every `f` with one-flip bound `K` the two block updates differ by at most `(1 + C_d)·K`. -/
theorem w4_pb_adj {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ) (f : Cat.CatΩ d m D → ℝ) (K : ℝ),
      Cat.LipLe f K → ∀ (I J : Cat.CatΩ d m D) (z : ℕ × ℕ), I.1 \ J.1 ∪ J.1 \ I.1 = {z} →
        z ∉ Cat.blkSites d m L a →
          |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| ≤ (1 + Cd) * K := by
  exact w4_pb_adj_proof hd

/-- **W4-BLK-COVER** (frozen, open; new in v1, sub-node of `w4_lip`). Source, `words.md:45`: "Each
site belongs to `L` blocks"; `words.md:43`: "Apart from these only two can have different conditional
laws".

For `L ≥ 1`, every site of the system lies in exactly `L` blocks, and at most two blocks do not
contain it but contain one of its neighbours. -/
theorem w4_blk_cover {d m L : ℕ} (hL : 1 ≤ L) {z : ℕ × ℕ} (hz : z ∈ Cat.catSites d m) :
    ((Cat.blkIdx m L).filter (fun a => z ∈ Cat.blkSites d m L a)).card = L ∧
      ((Cat.blkIdx m L).filter (fun a => z ∉ Cat.blkSites d m L a ∧
        ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b)).card ≤ 2 := by
  exact w4_blk_cover_proof hL hz

/-- **W4-LIP** (frozen, open; the analytic heart of (W4), the discrete Neumann series R-17). Source,
`words.md:43`: "Given a pair of configurations differing by one spin, `L` updates coalesce them. Apart
from these only two can have different conditional laws, when the disagreement is at a neighboring
pivot. In such a block expose pivots successively starting at that end, using a common uniform draw at
each step. Occupancy conditional on a vacant predecessor has probability at most `λ_c/(1+λ_c)<1`. …
Hence the expected number of new differences is at most `C_d`. Pins only shorten the coupling. … For
fixed `L>2C_d+1`, Poisson averaging gives `Lip(e^{t𝓛}W)≤e^{-t}Lip W`. The integral … has
`Lip h≤2‖W‖_∞`"; W3X-VERDICT §2.2: "**Freeze:** the SC-WORDS (W4) statement must quantify its constant
as `C(d, L)`, uniform in the span `m` and in the pin and deleted-leaf pattern".

There is a block length `L₀ ≥ 1` (depending on `d` only) such that for every `L ≥ L₀`, every span `m`,
every deletion pattern `D` and every mean-zero `W`, the solution `h = w4Solve L W` changes by at most
`2‖W‖_∞` under any single flip. -/
theorem w4_lip {d : ℕ} (hd : 2 ≤ d) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ (m : ℕ) (D : Finset (ℕ × ℕ))
      (W : Cat.CatΩ d m D → ℝ), Cat.MeanZero d m D W → Cat.LipLe (Cat.w4Solve d m D L W) (2 * ‖W‖) := by
  exact w4_lip_proof hd

/-- **W4-OSC** (frozen, open). Source, `words.md:45`: "The right side is bounded by `C‖W‖_∞` by the
Lipschitz estimate"; `words.md:43`: "The graph of feasible flips has Hamming distance as its metric by
removing occupations before adding them".

If every single flip changes `f` by at most `K`, then `f − P_B f` is bounded by `(L·d + 2)·K` (the
block has at most `L·d + 2` sites, and the configurations agreeing off it are joined by at most that
many flips). -/
theorem w4_osc {d m : ℕ} {D : Finset (ℕ × ℕ)} (L a : ℕ) (f : Cat.CatΩ d m D → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hf : Cat.LipLe f K) (hd : 2 ≤ d) (I : Cat.CatΩ d m D) :
    |f I - Cat.catPB d m D L a f I| ≤ ((L : ℝ) * d + 2) * K :=
  N.w4_osc L a f hK hf hd I

/-- **W4-BLK-EQ** (frozen, open; new in v1, sub-node of `w4_blk`). Source, `words.md:45`: "For fixed
exterior of a block solve `Σ_{v∈B}(I-P_v)g_B=(I-P_B)h` on its conditional mean-zero space, omitting
pinned sites. The operator is positive definite there by connectivity of flips".

For every span, deletion pattern, block length and block, the fixed block solver inverts
`Σ_{v ∈ B, unfixed}(I − P_v)` on the functions with `P_B u = 0`. -/
theorem w4_blk_eq {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ)
    (u : Cat.CatΩ d m D → ℝ) (hu : Cat.catPB d m D L a u = 0) :
    ∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
        (Cat.blkSolve d m D L a u - Cat.catP d m D v (Cat.blkSolve d m D L a u)) = u := by
  exact w4_blk_eq_proof hd m D L a u hu

/-- **W4-BLK-NORM** (frozen, open; new in v1, sub-node of `w4_blk`). Source, `words.md:45`: "the
bounded blocks have finitely many possible systems"; input POISSON-INV (M-14, root `SCAnPoisson`,
`snanFinal.hc_poissonConst_uniform`).

For every block length `L` there is `C_b ≥ 0` (depending on `d, L` only, chosen before the span, the
deletion pattern and the block) bounding the fixed block solver in sup norm. -/
theorem w4_blk_norm {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (m : ℕ) (D : Finset (ℕ × ℕ)) (a : ℕ) (u : Cat.CatΩ d m D → ℝ),
      ‖Cat.blkSolve d m D L a u‖ ≤ Cb * ‖u‖ := by
  exact w4_blk_norm_proof hd L

/-- **W4-BLK** (frozen; statement unchanged; v1: **assembled** from `w4_blk_eq` and `w4_blk_norm`).
Source, `words.md:45`: "For fixed exterior of a block solve `Σ_{v∈B}(I-P_v)g_B=(I-P_B)h` on its
conditional mean-zero space, omitting pinned sites. The operator is positive definite there by
connectivity of flips, and the bounded blocks have finitely many possible systems"; input POISSON-INV
(M-14, root `SCAnPoisson`, `snanFinal.hc_poissonConst_uniform`).

For every block length `L` there is `C_b ≥ 0` (depending on `d, L` only) such that for every span,
deletion pattern and block, the fixed block solver inverts `Σ_{v ∈ B, unfixed}(I − P_v)` on the
functions with `P_B u = 0`, with norm at most `C_b`. -/
theorem w4_blk {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (m : ℕ) (D : Finset (ℕ × ℕ)) (a : ℕ) (u : Cat.CatΩ d m D → ℝ),
      Cat.catPB d m D L a u = 0 →
        ∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
            (Cat.blkSolve d m D L a u - Cat.catP d m D v (Cat.blkSolve d m D L a u)) = u ∧
          ‖Cat.blkSolve d m D L a u‖ ≤ Cb * ‖u‖ := by
  obtain ⟨Cb, hCb, H⟩ := w4_blk_norm hd L
  exact ⟨Cb, hCb, fun m D a u hu => ⟨w4_blk_eq hd m D L a u hu, H m D a u⟩⟩

/-- **W9-SORT** (frozen, open). Source, `words.md:136`: "Each separated span uses one witness among the
permanent positions within its `g`-enlargement, with ties fixed deterministically"; `words.md:140`: "by
ordered subset selection".

The witness list of `r` ordered spans (least witness rule `witOf`) is a weakly increasing list of `r`
positions of `Π`. -/
theorem witness_sorted (g : ℕ) (P : Finset ℕ) (r : ℕ) : witnessLists g P r ⊆ SortedIn P r :=
  N.witness_sorted g P r

/-- **W9-INJ** (frozen, open). Source, `words.md:140`: "by ordered subset selection with bounded
multiplicity and the binomial theorem".

The weakly increasing lists of length `r` of positions of `Π` are finitely many, at most the number of
multisets of size `r` from `Π`. -/
theorem sortedIn_card (P : Finset ℕ) (r : ℕ) :
    (SortedIn P r).Finite ∧ (SortedIn P r).ncard ≤ Fintype.card (Sym P r) :=
  N.sortedIn_card P r

/-! ## 2. Targets, proved from the nodes -/

/-- **W3∀ (a), the description count for every `η`** (`words.md:27–32`; W3X-VERDICT §5.1:
"`∀ η ∈ (0,1] ∃ C(d,g,η) ≥ 1`, chosen before `k`, `l` and the history: `#desc(k,l) ≤ C^{1+k}e^{ηl}`";
PROBE3-SYNTHESIS §4.3: "`C(d,g,η) = C(d,g)η^{−5}`"). There is `K ≥ 1` (depending on `d, g, c₁`)
such that for every `η ∈ (0,1]` and all `k, l`, the descriptions of final free words and of attached
pieces of input degree `k` and continuation length `l` are finite and number at most
`(K/η⁵)^{1+k}e^{ηl}`. -/
theorem w3_count_forall {d g c₁ : ℕ} (hd : 2 ≤ d) (hg : 2 ≤ g) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k l : ℕ,
      ((descSet (d := d) g c₁ k l).Finite ∧
        ((descSet (d := d) g c₁ k l).ncard : ℝ) ≤ (K / η ^ 5) ^ (1 + k) * exp (η * l)) ∧
      ((attSet (d := d) g c₁ k l).Finite ∧
        ((attSet (d := d) g c₁ k l).ncard : ℝ) ≤ (K / η ^ 5) ^ (1 + k) * exp (η * l)) := by
  obtain ⟨Cv, A, Dp, hCv, hA, hDp, H⟩ := w3_tree (d := d) (c₁ := c₁) hd hg
  refine ⟨162 * Dp * Cv * (A : ℝ) ^ 2 * exp (((c₁ + 2 * g + 4 : ℕ) : ℝ) / 2), ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ Dp := by exact_mod_cast hDp
    have h2 : (1 : ℝ) ≤ Cv := by exact_mod_cast hCv
    have h3 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hA)
    have h4 : (1 : ℝ) ≤ exp (((c₁ + 2 * g + 4 : ℕ) : ℝ) / 2) := Real.one_le_exp (by positivity)
    have h12 : (1 : ℝ) ≤ Dp * Cv := by nlinarith
    have h123 : (1 : ℝ) ≤ Dp * Cv * (A : ℝ) ^ 2 := by nlinarith
    have h1234 : (1 : ℝ) ≤ Dp * Cv * (A : ℝ) ^ 2 * exp (((c₁ + 2 * g + 4 : ℕ) : ℝ) / 2) := by
      nlinarith
    nlinarith
  · intro η hη hη1 k l
    have key : ∀ t : DTree, StageOK A t → PathHyps Dp Cv (c₁ + 2 * g + 4) k l t →
        (count Dp t l : ℝ) ≤ (162 * Dp * Cv * (A : ℝ) ^ 2 *
          exp (((c₁ + 2 * g + 4 : ℕ) : ℝ) / 2) / η ^ 5) ^ (1 + k) * exp (η * l) := by
      intro t hst hP
      have h1 := w3_count (d := Dp) (Cv := Cv) (A := A) (C0 := c₁ + 2 * g + 4) hDp hA hCv hη hη1
        k l t hst (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.1)
        (fun p hp => (hP p hp).2.2.1) (fun p hp => (hP p hp).2.2.2.1)
        (fun p hp => (hP p hp).2.2.2.2)
      have h2 := Ceta_le (d := Dp) (Cv := Cv) (A := A) (C0 := c₁ + 2 * g + 4) hη hη1
      have h3 := one_le_Ceta (d := Dp) (Cv := Cv) (A := A) (C0 := c₁ + 2 * g + 4) hDp hA hCv hη hη1
      refine le_trans h1 ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact pow_le_pow_left₀ (by linarith) h2 _
    obtain ⟨⟨t1, hs1, hp1, hf1, hn1⟩, ⟨t2, hs2, hp2, hf2, hn2⟩⟩ := H k l
    exact ⟨⟨hf1, le_trans (by exact_mod_cast hn1) (key t1 hs1 hp1)⟩,
      ⟨hf2, le_trans (by exact_mod_cast hn2) (key t2 hs2 hp2)⟩⟩

/-- **W3∀ (a), `∀ η > 0, ∃ C` form** (the shape of the probe's `w3_count_exists`, W3X-lean §7): for
every `η > 0` there is `C ≥ 1`, chosen before `k, l`, with both description counts
`≤ C^{1+k}e^{ηl}`. -/
theorem w3_count_eta {d g c₁ : ℕ} (hd : 2 ≤ d) (hg : 2 ≤ g) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧ ∀ k l : ℕ,
      ((descSet (d := d) g c₁ k l).Finite ∧
        ((descSet (d := d) g c₁ k l).ncard : ℝ) ≤ C ^ (1 + k) * exp (η * l)) ∧
      ((attSet (d := d) g c₁ k l).Finite ∧
        ((attSet (d := d) g c₁ k l).ncard : ℝ) ≤ C ^ (1 + k) * exp (η * l)) := by
  intro η hη
  obtain ⟨K, hK, H⟩ := w3_count_forall (d := d) (c₁ := c₁) hd hg
  have hm : 0 < min η 1 := lt_min hη one_pos
  have hm1 : min η 1 ≤ 1 := min_le_right _ _
  have hC : 1 ≤ K / (min η 1) ^ 5 := by
    rw [le_div_iff₀ (by positivity)]
    have : (min η 1) ^ 5 ≤ 1 := pow_le_one₀ hm.le hm1
    linarith
  refine ⟨K / (min η 1) ^ 5, hC, fun k l => ?_⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := H (min η 1) hm hm1 k l
  have hexp : exp (min η 1 * l) ≤ exp (η * l) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg l)
  have hpow : 0 ≤ (K / (min η 1) ^ 5) ^ (1 + k) := by positivity
  exact ⟨⟨h1, le_trans h2 (mul_le_mul_of_nonneg_left hexp hpow)⟩,
    ⟨h3, le_trans h4 (mul_le_mul_of_nonneg_left hexp hpow)⟩⟩

/-- A finite family inside a finite set of descriptions, each term bounded by `B`. -/
theorem sum_le_of_ncard {α : Type*} {S : Set α} (hS : S.Finite) {B N : ℝ} (hB : 0 ≤ B)
    (hN : (S.ncard : ℝ) ≤ N) (cf : α → ℝ) (hcf : ∀ D ∈ S, |cf D| ≤ B) (F : Finset α)
    (hF : (↑F : Set α) ⊆ S) : ∑ D ∈ F, |cf D| ≤ N * B := by
  have h1 : ∑ D ∈ F, |cf D| ≤ F.card * B := by
    have := Finset.sum_le_card_nsmul F (fun D => |cf D|) B (fun D hD => hcf D (hF hD))
    simpa [nsmul_eq_mul] using this
  have h2 : (F.card : ℝ) ≤ S.ncard := by
    have := Set.ncard_le_ncard hF hS
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  calc ∑ D ∈ F, |cf D| ≤ F.card * B := h1
    _ ≤ N * B := mul_le_mul_of_nonneg_right (le_trans h2 hN) hB

/-- The per-description bound (K4) collapses to `(Ko·Kst²·Krun⁴)^k θ^l` under Lemma T. -/
theorem k4_collapse {k l stg rn : ℕ} {Ko Kst Krun θ : ℝ} (hKo : 0 ≤ Ko) (hKst : 1 ≤ Kst)
    (hKrun : 1 ≤ Krun) (hθ : 0 ≤ θ) (hs : stg ≤ 2 * k) (hr : rn ≤ 2 * stg) :
    Ko ^ k * Kst ^ stg * Krun ^ rn * θ ^ l ≤ (Ko * Kst ^ 2 * Krun ^ 4) ^ k * θ ^ l := by
  have h1 : Kst ^ stg ≤ Kst ^ (2 * k) := pow_le_pow_right₀ hKst hs
  have h2 : Krun ^ rn ≤ Krun ^ (4 * k) := pow_le_pow_right₀ hKrun (by omega)
  have hKst0 : 0 ≤ Kst := by linarith
  have hKrun0 : 0 ≤ Krun := by linarith
  calc Ko ^ k * Kst ^ stg * Krun ^ rn * θ ^ l
      ≤ Ko ^ k * Kst ^ (2 * k) * Krun ^ (4 * k) * θ ^ l := by gcongr
    _ = (Ko * Kst ^ 2 * Krun ^ 4) ^ k * θ ^ l := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k, mul_comm 4 k]

open CritFPTAS.SC.Phi in
/-- **W3∀ (b), the coefficient sum for every `η`** (`words.md:27–30`: "the sum of absolute coefficient
bounds times the sup norms of their functions are bounded … by `C_η^{1+k}e^{ηl}θ^l`"; `words.md:134`:
"In multiplying the norms each old multiplier is used once. Each (W5) costs a constant per selected term
by (W4) independently of the span, and (W8) uses the integrated bound"). There is `K ≥ 1` (its own;
v1, statement review P5: the statement does not certify that it is the `K` of `w3_count_forall` —
both bounds are monotone in `K ≥ 1`, so a consumer takes the maximum, or uses `w3_forall`, which has
one `K` for both) such that for every `η ∈ (0,1]`, per-stage constants `Ko ≥ 0`, `Kst, Krun ≥ 1` and
every coefficient function obeying the per-description product bound (K4)
`|cf D| ≤ Ko^k Kst^{stages} Krun^{runs} θ^l` with `θ = θ_W(d)` exactly, the sum over any finite family
of descriptions of degree `k` and length `l` is at most `(K/η⁵)^{1+k}e^{ηl}(Ko Kst² Krun⁴)^k θ^l`. The
free-word and attached-piece statements are the two conjuncts.

v1 (statement review P1(a); statement unchanged): a description `D` is a normalized final **record**,
which forgets part of the originals' data (distinct placements can have the same final record:
`scratch/scwordsrev/Label.lean`). Hence `cf D` in (K4) must bound the **aggregate** `Σ |coef|·‖f‖` over
all terms whose final record is `D` (all original shape lists, all (V8) data of the originals, merged
branches). The multiplicity is at most `C_s^k·C_V^k`: `C_s^k` by `orig_shape_count` (shape lists of
total degree `k`), `C_V^k` the (V8) data factor owed by D6-UNIV; the map from D6-VALS records to final
records is owed by K-ID / D6-UNIV (design log §10, interface rows I-1, I-2). -/
theorem w3_coef_forall {d g c₁ : ℕ} (hd : 2 ≤ d) (hg : 2 ≤ g) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ (Ko Kst Krun : ℝ), 0 ≤ Ko → 1 ≤ Kst → 1 ≤ Krun →
      ∀ k l : ℕ,
      (∀ (cf : WWord d → ℝ),
        (∀ D ∈ descSet (d := d) g c₁ k l, |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
        ∀ F : Finset (WWord d), (↑F : Set (WWord d)) ⊆ descSet (d := d) g c₁ k l →
          ∑ D ∈ F, |cf D| ≤
            (K / η ^ 5) ^ (1 + k) * exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l)) ∧
      (∀ (cf : Rec d → ℝ),
        (∀ D ∈ attSet (d := d) g c₁ k l, |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
        ∀ F : Finset (Rec d), (↑F : Set (Rec d)) ⊆ attSet (d := d) g c₁ k l →
          ∑ D ∈ F, |cf D| ≤
            (K / η ^ 5) ^ (1 + k) * exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l)) := by
  obtain ⟨K, hK, H⟩ := w3_count_forall (d := d) (c₁ := c₁) hd hg
  refine ⟨K, hK, fun η hη hη1 Ko Kst Krun hKo hKst hKrun k l => ?_⟩
  obtain ⟨⟨hf1, hn1⟩, ⟨hf2, hn2⟩⟩ := H η hη hη1 k l
  have hθ : 0 ≤ thetaW d := (thetaW_pos hd).le
  have hB : 0 ≤ (Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l := by
    have : 0 ≤ Kst := by linarith
    have : 0 ≤ Krun := by linarith
    positivity
  refine ⟨fun cf hcf F hF => ?_, fun cf hcf F hF => ?_⟩
  · refine sum_le_of_ncard hf1 hB hn1 cf (fun D hD => ?_) F hF
    obtain ⟨hk, hl, hs, hr⟩ := descSet_counters hg hD
    refine le_trans (hcf D hD) ?_
    rw [hl]
    exact k4_collapse hKo hKst hKrun hθ hs hr
  · refine sum_le_of_ncard hf2 hB hn2 cf (fun D hD => ?_) F hF
    obtain ⟨hk, hl, hs, hr⟩ := attSet_counters hg hD
    refine le_trans (hcf D hD) ?_
    rw [hl]
    exact k4_collapse hKo hKst hKrun hθ hs hr

open CritFPTAS.SC.Phi in
/-- **W3∀ (a) and (b) with one constant** (v1, statement review P5). There is one `K ≥ 1` (depending
on `d, g, c₁`) for which both the description count of `w3_count_forall` and the coefficient sum of
`w3_coef_forall` hold for every `η ∈ (0,1]`. Proved from `w3_count_forall` (its `K`). -/
theorem w3_forall {d g c₁ : ℕ} (hd : 2 ≤ d) (hg : 2 ≤ g) :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k l : ℕ,
        ((descSet (d := d) g c₁ k l).Finite ∧
          ((descSet (d := d) g c₁ k l).ncard : ℝ) ≤ (K / η ^ 5) ^ (1 + k) * exp (η * l)) ∧
        ((attSet (d := d) g c₁ k l).Finite ∧
          ((attSet (d := d) g c₁ k l).ncard : ℝ) ≤ (K / η ^ 5) ^ (1 + k) * exp (η * l))) ∧
      (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ (Ko Kst Krun : ℝ), 0 ≤ Ko → 1 ≤ Kst → 1 ≤ Krun →
        ∀ k l : ℕ,
        (∀ (cf : WWord d → ℝ),
          (∀ D ∈ descSet (d := d) g c₁ k l, |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
          ∀ F : Finset (WWord d), (↑F : Set (WWord d)) ⊆ descSet (d := d) g c₁ k l →
            ∑ D ∈ F, |cf D| ≤
              (K / η ^ 5) ^ (1 + k) * exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l)) ∧
        (∀ (cf : Rec d → ℝ),
          (∀ D ∈ attSet (d := d) g c₁ k l, |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
          ∀ F : Finset (Rec d), (↑F : Set (Rec d)) ⊆ attSet (d := d) g c₁ k l →
            ∑ D ∈ F, |cf D| ≤
              (K / η ^ 5) ^ (1 + k) * exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l))) := by
  obtain ⟨K, hK, H⟩ := w3_count_forall (d := d) (c₁ := c₁) hd hg
  refine ⟨K, hK, H, fun η hη hη1 Ko Kst Krun hKo hKst hKrun k l => ?_⟩
  obtain ⟨⟨hf1, hn1⟩, ⟨hf2, hn2⟩⟩ := H η hη hη1 k l
  have hθ : 0 ≤ thetaW d := (thetaW_pos hd).le
  have hB : 0 ≤ (Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l := by
    have : 0 ≤ Kst := by linarith
    have : 0 ≤ Krun := by linarith
    positivity
  refine ⟨fun cf hcf F hF => ?_, fun cf hcf F hF => ?_⟩
  · refine sum_le_of_ncard hf1 hB hn1 cf (fun D hD => ?_) F hF
    obtain ⟨hk, hl, hs, hr⟩ := descSet_counters hg hD
    refine le_trans (hcf D hD) ?_
    rw [hl]
    exact k4_collapse hKo hKst hKrun hθ hs hr
  · refine sum_le_of_ncard hf2 hB hn2 cf (fun D hD => ?_) F hF
    obtain ⟨hk, hl, hs, hr⟩ := attSet_counters hg hD
    refine le_trans (hcf D hD) ?_
    rw [hl]
    exact k4_collapse hKo hKst hKrun hθ hs hr

open CritFPTAS.SC.Phi in
/-- **The size of a free-word description** (v1, statement review P3; `packets.md:96`: "The history
of a decorated word costs `O(k+l)` letters by (W3) and its description proof"): every
`D ∈ descSet g c₁ k l` has at most `9k` history events, run lengths summing to `l`, and every
recorded offset inside its span. Proved from `rec_hist`, `rec_off` and the root Lemmas T, C. -/
theorem desc_size {d g c₁ k l : ℕ} (hg : 2 ≤ g) {D : WWord d} (hD : D ∈ descSet (d := d) g c₁ k l) :
    D.hist.length ≤ 9 * k ∧ runSum D.hist = l ∧ ∀ ev ∈ D.hist, evOff ev < D.span := by
  obtain ⟨c, f, w, hc, hf, hw, hk, hl, rfl⟩ := hD
  obtain ⟨h1, h2⟩ := (rec_hist hc hg hf).1 w hw
  have h3 := (rec_off hc hg hf).1 w hw
  obtain ⟨t1, -, t3⟩ := (lemmaT_word hc hg hf).1 w hw
  obtain ⟨-, -, -, c4, -⟩ := (lemmaC hc hg hf).1 w hw
  have hinv := final_facts hc hg hf
  have hle : w.s ≤ w.e := hinv.lohi (Item.wd w) (CritFPTAS.SC.Phi.N.lemmaN_mem_words.mp hw)
  have hs : (descOf w).s = 0 := by
    show ((w.s : ℤ) + -(w.s : ℤ)).toNat = 0; simp
  have he : (descOf w).e = w.e - w.s := by
    show ((w.e : ℤ) + -(w.s : ℤ)).toNat = w.e - w.s; omega
  have hsp : (descOf w).span = w.span := by
    show (descOf w).e + 1 - (descOf w).s = w.e + 1 - w.s
    rw [hs, he]; omega
  have hh : (descOf w).hist = w.hist := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hh]; omega
  · rw [hh, h2, hl]
  · intro ev hev
    rw [hsp]
    exact h3 ev (hh ▸ hev)

open CritFPTAS.SC.Phi in
/-- **The size of an attached-piece description** (v1, statement review P3): every
`D ∈ attSet g c₁ k l` has at most `9k` history events, run lengths summing to `l`, and every recorded
offset inside its span. Proved from `rec_hist`, `rec_off` and the root Lemmas T, C. -/
theorem att_size {d g c₁ k l : ℕ} (hg : 2 ≤ g) {D : Rec d} (hD : D ∈ attSet (d := d) g c₁ k l) :
    D.hist.length ≤ 9 * k ∧ runSum D.hist = l ∧ ∀ ev ∈ D.hist, evOff ev < D.span := by
  obtain ⟨c, f, r, hc, hf, hr, hk, hl, rfl⟩ := hD
  obtain ⟨h1, h2⟩ := (rec_hist hc hg hf).2 r hr
  obtain ⟨hle, h3⟩ := (rec_off hc hg hf).2 r hr
  obtain ⟨t1, -, t3⟩ := (lemmaT_word hc hg hf).2 r hr
  obtain ⟨-, -, c3, c4, -⟩ := (lemmaC hc hg hf).2 r hr
  have hs : (attDescOf r).s = 0 := by
    show ((r.s : ℤ) + -(r.s : ℤ)).toNat = 0; simp
  have he : (attDescOf r).e = r.e - r.s := by
    show ((r.e : ℤ) + -(r.s : ℤ)).toNat = r.e - r.s; omega
  have hsp : (attDescOf r).span = r.span := by
    show (attDescOf r).e + 1 - (attDescOf r).s = r.e + 1 - r.s
    rw [hs, he]; omega
  have hh : (attDescOf r).hist = r.hist := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hh]; omega
  · rw [hh, h2, hl]
  · intro ev hev
    rw [hsp]
    exact h3 ev (hh ▸ hev)

open CritFPTAS.SC.Phi in
/-- **The span clause of W3∀** (PROBE3-SYNTHESIS §4.3: "span `≤ (c₁+2g+4)k + l` with coefficient `1`
on `l`"; §4.4 row 52: "`C₀ = c1WL + 2g + 4` (free and attached pieces)"). **Proved** from the root. -/
theorem w3_span {d g c₁ : ℕ} (hg : 2 ≤ g) {c f : List (Item d)} (hc : InitOK g c₁ c)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.span ≤ (c₁ + 2 * g + 4) * w.deg + w.l) ∧
      (∀ r ∈ attached f, r.span ≤ (c₁ + 2 * g + 4) * r.deg + r.l) :=
  ⟨span_free hc hg hf, span_att hc hg hf⟩

/-- **The rate of (W3)** (`words.md:27`: "There is a fixed `θ<d^{-1/2}`"): `θ_W(d)·√d < 1`. Root
`thetaW_mul_sqrt_lt_one` (F:WORDSRATE). -/
theorem w3_rate {d : ℕ} (hd : 2 ≤ d) : thetaW d * Real.sqrt d < 1 := thetaW_mul_sqrt_lt_one hd

/-- **L-RUN, conditional form** (`words.md:104`: "This replaces their vacancy product by the reciprocal
of the partition function of the intervening path with vacant ends and given sides"): on a clean
segment, `E[∏_{j≤a} V_{x_j} | rest] = 1/Z_a(β)` under the hard-core law at `λ_c`. Proved from `l_run`. -/
theorem l_run_vacant {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (S : Finset V) (xs : List V) (hP : InducedPath G xs) (hxs : ∀ x ∈ xs, x ∈ S)
    (τ : Finset V) (hτ : τ ∈ indepSets G (S \ xs.toFinset)) :
    condVac G (lamc d) S xs τ = 1 / pathZb d (blockedPat G xs τ) := by
  have hnum : ∑ I ∈ (indepSets G S).filter
      (fun I => I \ xs.toFinset = τ ∧ Disjoint I xs.toFinset), lamc d ^ I.card = lamc d ^ τ.card := by
    have hτS : τ ⊆ S \ xs.toFinset := (Finset.mem_powerset.mp (Finset.mem_filter.mp hτ).1)
    have hτi : IsIndep G τ := (Finset.mem_filter.mp hτ).2
    have hfil : (indepSets G S).filter
        (fun I => I \ xs.toFinset = τ ∧ Disjoint I xs.toFinset) = {τ} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h1, h2⟩
        rw [← h1, Finset.sdiff_eq_self_of_disjoint h2]
      · rintro rfl
        have hdis : Disjoint I xs.toFinset :=
          Finset.disjoint_of_subset_left hτS Finset.sdiff_disjoint
        refine ⟨?_, Finset.sdiff_eq_self_of_disjoint hdis, hdis⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (hτS.trans Finset.sdiff_subset), hτi⟩
    rw [hfil, Finset.sum_singleton]
  unfold condVac
  rw [hnum, l_run G d S xs hP hxs τ hτ]
  have h1 : lamc d ^ τ.card ≠ 0 := pow_ne_zero _ (lamc_pos hd).ne'
  have h2 : pathZb d (blockedPat G xs τ) ≠ 0 := (pathZb_pos hd _).ne'
  field_simp

/-- **The integrated run factor (R-W3-1)** (`words.md:104`: "Thus the resulting function has norm at
most `Cθ^a`"): `0 ≤ ∏_{j≤a}A(S_j)/Z_a(β) ≤ θ^a` for every blocked pattern. Promoted `runRatio_le`. -/
theorem run_ratio_bound {d : ℕ} (hd : 2 ≤ d) (β : List Bool) :
    0 ≤ runRatio d β ∧ runRatio d β ≤ thetaW d ^ β.length := runRatio_le hd β

/-- **W4 with a span-uniform constant** (`words.md:36–45`, (W4): "every mean-zero spin function `W`
admits `W=Σ_{v unfixed}(I-P_v)h_v`, `max_v‖h_v‖_∞≤C‖W‖_∞`. The constant is independent of the span
length"; W3X-VERDICT §2.2 freeze: "quantify its constant as `C(d, L)`, uniform in the span `m` and in
the pin and deleted-leaf pattern"). There is `L₀` (depending on `d`) such that for every block length
`L ≥ L₀` there is `C ≥ 0` (depending on `d, L`), chosen before the span `m`, the deletion pattern `D`
and `W`, such that every mean-zero `W` on the formal path system equals
`Σ_{v unfixed}(I − P_v)h_v` for the fixed decomposition `h_v = w4dec L W v`, with `‖h_v‖_∞ ≤ C‖W‖_∞`.
Proved from `w4_inv`, `w4_lip`, `w4_osc`, `w4_blk`. -/
theorem w4_uniform {d : ℕ} (hd : 2 ≤ d) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ), Cat.MeanZero d m D W →
        W = ∑ v ∈ Cat.catFree d m D,
            (Cat.w4dec d m D L W v - Cat.catP d m D v (Cat.w4dec d m D L W v)) ∧
        ∀ v : ℕ × ℕ, ‖Cat.w4dec d m D L W v‖ ≤ C * ‖W‖ := by
  obtain ⟨L₀, hL₀, hlip⟩ := w4_lip hd
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨Cb, hCb, hblk⟩ := w4_blk hd L
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLd : (0 : ℝ) ≤ (L : ℝ) * d + 2 := by positivity
  refine ⟨L * Cb * (((L : ℝ) * d + 2) * 2), by positivity, ?_⟩
  intro m D W hW
  have hL1 : 1 ≤ L := le_trans hL₀ hL
  have hinv := w4_inv hd hL1 m D W hW
  have hl := hlip L hL m D W hW
  have hWn : 0 ≤ ‖W‖ := norm_nonneg _
  have hμ : ∀ I, 0 < Cat.catWt d m D I := fun I =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d m) (fun v _ => Cat.catLam_pos hd v) I
  -- the residuals `u_a = (I − P_B) h` and the block solutions `g_a`
  have hPu : ∀ a, Cat.catPB d m D L a (Cat.w4Solve d m D L W -
      Cat.catPB d m D L a (Cat.w4Solve d m D L W)) = 0 := by
    intro a
    rw [map_sub]
    have hs : Equivalence (Cat.blkAgree d m D L a) :=
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    have := Cat.condExp_idem hμ hs (Cat.w4Solve d m D L W)
    unfold Cat.catPB
    rw [this, sub_self]
  have hdec : ∀ a, ∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
      (Cat.blkSolve d m D L a (Cat.w4Solve d m D L W - Cat.catPB d m D L a (Cat.w4Solve d m D L W)) -
        Cat.catP d m D v (Cat.blkSolve d m D L a (Cat.w4Solve d m D L W -
          Cat.catPB d m D L a (Cat.w4Solve d m D L W)))) =
      Cat.w4Solve d m D L W - Cat.catPB d m D L a (Cat.w4Solve d m D L W) :=
    fun a => (hblk m D a _ (hPu a)).1
  have hWsum : W = ∑ a ∈ Cat.blkIdx m L,
      (Cat.w4Solve d m D L W - Cat.catPB d m D L a (Cat.w4Solve d m D L W)) := by
    conv_lhs => rw [← hinv]
    funext I
    rw [SCAn.Poisson.poissonOp_apply, Finset.sum_apply]
    rfl
  refine ⟨?_, fun v => ?_⟩
  · conv_lhs => rw [hWsum]
    rw [Finset.sum_congr rfl (fun a _ => (hdec a).symm)]
    rw [Finset.sum_comm' (t' := Cat.catFree d m D)
      (s' := fun v => (Cat.blkIdx m L).filter (fun a => v ∈ Cat.blkSites d m L a))
      (fun a v => by simp only [Finset.mem_inter, Finset.mem_filter]; tauto)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    unfold Cat.w4dec
    rw [Finset.sum_sub_distrib, map_sum]
  · unfold Cat.w4dec
    have hu : ∀ a, ‖Cat.w4Solve d m D L W - Cat.catPB d m D L a (Cat.w4Solve d m D L W)‖ ≤
        ((L : ℝ) * d + 2) * (2 * ‖W‖) := by
      intro a
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun I => ?_)
      rw [Real.norm_eq_abs, Pi.sub_apply]
      exact w4_osc L a _ (by positivity) hl hd I
    calc ‖∑ a ∈ (Cat.blkIdx m L).filter (fun a => v ∈ Cat.blkSites d m L a),
          Cat.blkSolve d m D L a (Cat.w4Solve d m D L W -
            Cat.catPB d m D L a (Cat.w4Solve d m D L W))‖
        ≤ ∑ a ∈ (Cat.blkIdx m L).filter (fun a => v ∈ Cat.blkSites d m L a),
          ‖Cat.blkSolve d m D L a (Cat.w4Solve d m D L W -
            Cat.catPB d m D L a (Cat.w4Solve d m D L W))‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ (Cat.blkIdx m L).filter (fun a => v ∈ Cat.blkSites d m L a),
          Cb * (((L : ℝ) * d + 2) * (2 * ‖W‖)) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          refine le_trans (hblk m D a _ (hPu a)).2 ?_
          exact mul_le_mul_of_nonneg_left (hu a) hCb
      _ = (((Cat.blkIdx m L).filter (fun a => v ∈ Cat.blkSites d m L a)).card : ℝ) *
          (Cb * (((L : ℝ) * d + 2) * (2 * ‖W‖))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (Cb * (((L : ℝ) * d + 2) * (2 * ‖W‖))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Cat.card_blocks_containing_le m L d v
      _ = L * Cb * (((L : ℝ) * d + 2) * 2) * ‖W‖ := by ring

/-- **W9∀ on the deterministic witness lists** (`words.md:136–140`: "Each separated span uses one
witness among the permanent positions within its `g`-enlargement, with ties fixed deterministically.
… For a permanent set of size `N`, the additional count of possible witnesses is bounded by
`C_η^{1+k}e^{ηN}`"). For every `η > 0` and every constant `c` there is `C ≥ 1`, chosen before the gap
`g`, the permanent set `Π`, the degree `k` and the number `r ≤ c(1+k)` of separated spans, such that the
possible witness lists are finitely many, at most `C^{1+k}e^{η|Π|}`. Proved from `witness_sorted`,
`sortedIn_card` and `w9_forall`. -/
theorem w9_witness {η : ℝ} (hη : 0 < η) (c : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : ℕ) (P : Finset ℕ) (k r : ℕ), r ≤ c * (1 + k) →
      (witnessLists g P r).Finite ∧ ((witnessLists g P r).ncard : ℝ) ≤ C ^ (1 + k) * exp (η * P.card) := by
  obtain ⟨C, hC, H⟩ := w9_forall hη c
  refine ⟨C, hC, fun g P k r hr => ?_⟩
  obtain ⟨hfin, hcard⟩ := sortedIn_card P r
  have hsub := witness_sorted g P r
  refine ⟨hfin.subset hsub, ?_⟩
  calc ((witnessLists g P r).ncard : ℝ) ≤ (SortedIn P r).ncard := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ Fintype.card (Sym P r) := by exact_mod_cast hcard
    _ ≤ C ^ (1 + k) * exp (η * P.card) := H P k r hr

open CritFPTAS.SC.Phi in
/-- **(W2) forms with marks** (`words.md:17–25`): every final free word is of type `O` (`CO x y`,
`x ≠ y`, unmarked), `P` (`CP x`, marked) or `D` (`CD i`, unmarked), with its incidences in its span.
Proved from `w2_forms` (proved) and `w2_mark`. -/
theorem w2_marks {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ w ∈ words f,
      (∃ x y, w.st = WSt.CO x y ∧ w.mrk = false ∧ x ≠ y ∧ w.s ≤ x.piv ∧ x.piv ≤ w.e ∧
        w.s ≤ y.piv ∧ y.piv ≤ w.e) ∨
      (∃ x, w.st = WSt.CP x ∧ w.mrk = true ∧ w.s ≤ x.piv ∧ x.piv ≤ w.e) ∨
      (∃ i, w.st = WSt.CD i ∧ w.mrk = false ∧ w.s ≤ i ∧ i ≤ w.e) := by
  intro w hw
  obtain ⟨hO, hD, hP⟩ := w2_mark hc hg hf w hw
  rcases w2_forms hc hg hf w hw with ⟨x, y, h, hr⟩ | ⟨x, h, hr⟩ | ⟨i, h, hr⟩
  · exact Or.inl ⟨x, y, h, hO x y h, hr⟩
  · exact Or.inr (Or.inl ⟨x, h, hP x h, hr⟩)
  · exact Or.inr (Or.inr ⟨i, h, hD i h, hr⟩)

end CritFPTAS.SC.Words
