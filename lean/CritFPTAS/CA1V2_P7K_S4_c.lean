import CritFPTAS.CA1V2_P7K_S4_c_Partner

/-!
# CA-1 v2, P7K, Step 4, piece 4c: `LocalityRows` (proved)

`localityRows_proof : LocalityRows hd Q ε h p x` (frozen in CA1V2_P7K_S4_I.lean). projection.md:176:
"If such an input is unique and no other factor has it among its declared arguments, the entire
expectation vanishes. For this test include all other physical and auxiliary inputs, … the
displayed physical arguments of the scalar rows, and the arguments and phases of the matched rows."

* The demand entry occurs once in `P7.ordered x e` (`demand_index`: distinct marks of the parts,
  `tmark_inj`; at most one copy among the rows of its part, `demand_count_rows`).
* Auxiliary demand at `qd` (`localityRows_aux`, CA1V2_P7K_S4_c_Aux.lean): no other row reads the
  phase at `qd`.
* Physical demand at `y`, with `y` active and absent from the spins (the pairing context):
  - a stop row of any part reads only inside the stretch sets and at inactive pins
    (`stop_depthEq`, CA1V2_P7K_S4_c_StopDepth.lean);
  - a terminal row of another part reads only inside its declared balls and at inactive pins
    (`other_terminal_row`, CA1V2_P7K_S4_c_OtherRows.lean);
  - the other terminal row of the demand's own `O` pair reads no label of its active N2-separated
    cut equal to `y` (`partner_row`, CA1V2_P7K_S4_c_Partner.lean; uses the liveness hypothesis).

Every statement used is proved; no hypothesis beyond those of `LocalityRows` is assumed.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **4c (`locality_rows`), proved.** -/
theorem localityRows_proof : LocalityRows hd Q ε h p x := by
  intro hx w hw e he
  refine ⟨?_, fun I q qd hU => S4c.localityRows_aux hd Q ε h p x hx hw he hU⟩
  intro I q y hU hlive
  obtain ⟨r, hr, bs, hbs, hpre⟩ := he
  have hdec := pre_mem L₀ p x w hpre
  have hR : 1 ≤ p.R := hx.1
  have hg := S3w.plan_gap_two hd Q ε h
  have hnd := S4c.tmark_inj L₀ p x w hd hR hg hr hbs hdec
  have hdq : D4.demand q.1 = true := S4c.demand_of_tag x hU.2.2.2.1
  obtain ⟨j₀, hj₀, hother⟩ := S4c.demand_index L₀ p x w hdec hnd hU.1 hU.2.1 hdq
  refine ⟨j₀, hj₀, fun j hj η hctx _ => ?_⟩
  obtain ⟨J, hJ, q', hq', hget, hne⟩ := hother j hj
  rw [hget]
  have he : PreOf hd Q ε h p x w e := ⟨r, hr, bs, hbs, hpre⟩
  by_cases hc : q'.1.ch = .stop
  · refine S4c.rowValue_flip L₀ p x w _ η e J.recd q' fun i hi => ?_
    refine ⟨S4c.stop_depthEq hd Q ε h p x hx hw he hU hJ hq' hc hctx hi, fun hf => ?_⟩
    rw [hc] at hf
    cases hf
  · by_cases htm : J.recd.base.tmark = I.recd.base.tmark
    · have hJI : J = I := S4c.part_eq_of_tmark x hnd hJ hU.1 htm
      subst hJI
      exact S4c.partner_row hd Q ε h p x hx hw he hU hlive hq' hc
        (fun h0 => hne (by rw [h0])) hctx
    · exact S4c.other_terminal_row hd Q ε h p x hx hw he hU hJ htm hq' hc hctx

end Piece

end CritFPTAS.CA1V2J.P7K.S4
end
