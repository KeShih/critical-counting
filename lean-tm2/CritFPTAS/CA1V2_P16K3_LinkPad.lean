import CritFPTAS.CA1V2_P16K3_LinkForm

/-! P16. No-short isolated blocks have no matrix output or off-pad windows.
The same footprint bound holds for any allowed U4 corrections. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16 altAgy altAgy.W2
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

theorem footprint_le (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hopt : isOptPart (plan hd Q ε h) p x I) (hns : NoShort I) :
    let L := plan hd Q ε h
    (footprint' L x [I]).card ≤ I.recd.base.Gst +
      (D0.span d (D0.small hd ε) + 2 * L.block.g + 4) * I.recd.base.kDeg +
      I.recd.base.lCont + (L.block.g + 1) + 1 := by
  let L := plan hd Q ε h
  have hF : FreeIso L p x idx I := ⟨hidx, hsp, by rw [hopt.1]; decide⟩
  have hm := single_opt_matDarts_empty L p x w hdec hopt.1
  obtain ⟨front, qb, hrw⟩ := rows_of_decorate hdec hopt hns
  have hnil : ∀ r ∈ I.recd.base.rows, r.alt = none ∧ r.tgt = none := by
    have hrows : I.recd.base.rows = front.map Prod.fst ++ [qb.1] := by
      rw [hrw.recd]; simp [D4.project]
    rw [hrows]
    intro r hr'
    rcases List.mem_append.mp hr' with hf | hb
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
      obtain ⟨_, _, _, he, _⟩ := forall2_mem_left'' hrw.stops hq
      rw [he]
      exact ⟨rfl, rfl⟩
    · rcases List.mem_singleton.mp hb with rfl
      rw [hrw.back.1]
      exact ⟨rfl, rfl⟩
  have hw : I.recd.base.wins = ∅ := by
    unfold IRec.wins
    generalize I.recd.base.rows = rows at hnil ⊢
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons, List.foldr_cons, ih (fun q hq => hnil q (List.mem_cons_of_mem _ hq)),
        union_empty, RowD.suppWin, (hnil r List.mem_cons_self).1]
  have ht : I.recd.base.tgts = ∅ := by
    unfold IRec.tgts
    rw [List.toFinset_eq_empty_iff, List.filterMap_eq_nil_iff]
    exact fun r hr' => (hnil r hr').2
  have hsub : ((univ.filter fun i : Fin (x.t + 1) =>
      i.val ∈ I.recd.base.supp L.block.toV1).image Fin.val) ⊆ I.recd.base.pad L.block.toV1 := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simpa only [IRec.supp, hw, ht, union_empty] using (mem_filter.mp hj).2
  dsimp only
  rw [footprint'_eq_union, hm, image_empty, union_empty, card_image_of_injective _ Sum.inl_injective]
  simp only [Fibre.footprint, List.map_singleton, List.foldr_cons, List.foldr_nil, union_empty]
  unfold Fibre.sites
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  rw [← card_image_of_injective _ Fin.val_injective]
  exact (card_le_card hsub).trans (free_pad_card_le hd Q ε h p x hr hF)

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end
