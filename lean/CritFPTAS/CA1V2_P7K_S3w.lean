import CritFPTAS.CA1V2_P7K_S3w_Struct

/-!
# CA-1 v2, P7K, Step 3. The cover partition (cover.md:30–32)

`step3_proof : Step3`. For a residual history and a grouping of it, the stripped classes
of the unfiltered placements (`classesNF`) and the covered valid pre-placements
(`pre.filter covered`) are the same duplicate-free lists up to order:

* `classes_sub`: stripping a placement of `placedNF` gives a valid pre-placement, by the
  strip/emit identity `strip_emit` (`D4.eraseRow`/`D4.eraseOut` reset exactly the data
  written by `D4.land`), and every demand of it is covered by the set it landed in.
* `classes_sup`: a covered valid pre-placement, with one admissible landing per demand
  (`pick`), is a wiring of `D4.decorate`; it strips back, and on the frames of a residual
  grouping (`residual_ctx`: gap rule, end sentinels, closed stretches) every wiring passes
  the unfiltered validity `validNF` (`valid_wired`), the windows and obstacle tests being
  those of the pre-placement.

Hence the two sums of `P7.rawAverage` agree.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

theorem S3w.plan_gap_two (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    2 ≤ (plan hd Q ε h).block.g :=
  le_trans (by decide : 2 ≤ 6) (le_max_left _ _)

theorem S3w.plan_caux (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    1 ≤ (plan hd Q ε h).block.Caux := by
  change 1 ≤ D0.auxPrice d (D0.small hd ε)
  unfold D0.auxPrice
  omega

open Classical in
/-- **Step 3 (cover partition, cover.md:30–32).** -/
theorem step3_proof (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) : Step3 hd Q ε h p x := by
  intro hx w _ ρ r hr bs hbs hs
  have hR : 1 ≤ p.R := hx.1
  have hg := S3w.plan_gap_two hd Q ε h
  have hCaux := S3w.plan_caux hd Q ε h
  have hctx : ∀ fs ∈ D4.product (hs.map (D4.frames (plan hd Q ε h) p x w)),
      S3w.Ctx (plan hd Q ε h) x fs :=
    fun fs hfs => S3w.residual_ctx hd hR hg hr hbs hfs
  have hiff : ∀ e, e ∈ classesNF (plan hd Q ε h) p x w hs ↔
      e ∈ (pre (plan hd Q ε h) p x w hs).filter
        (fun e => decide (covered (plan hd Q ε h) x w e)) := by
    intro e
    simp only [classesNF, List.mem_dedup, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact S3w.classes_sub (plan hd Q ε h) p x w hc
    · rintro ⟨he, hcov⟩
      exact S3w.classes_sup (plan hd Q ε h) p x w hCaux hctx he hcov
  have hperm : (classesNF (plan hd Q ε h) p x w hs).Perm
      ((pre (plan hd Q ε h) p x w hs).filter fun e => decide (covered (plan hd Q ε h) x w e)) :=
    (List.perm_ext_iff_of_nodup (List.nodup_dedup _) ((List.nodup_dedup _).filter _)).mpr hiff
  exact (hperm.map _).sum_eq

end CritFPTAS.CA1V2J.P7K
