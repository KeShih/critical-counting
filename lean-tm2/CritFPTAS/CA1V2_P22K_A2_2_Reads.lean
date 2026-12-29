import CritFPTAS.CA1V2_P22K_A2_2_Split
import CritFPTAS.CA1V2_P7_Address

/-!
# CA-1 v2, P22K-A2_2. The read identifiers of one record are distinct (`A2_2a`, proved)

Every row of a placed part is labelled, `rid = pos·(d+5) + role` (`P7.placement_info`), and
the row ids of a placement are distinct (`P7.distinct_rids`). A read address spells the
issuing vertex and, in its header, the role field first. On a live word two equal read
addresses therefore have equal positions (`P7.live_pos`) and equal roles (`P7.read_tally`),
hence equal row ids.

* `reads_nodup` (proved): `ReadsNodup L p x w` for `1 ≤ p.R`, `2 ≤ g` and a live word.
* `a2_2a_proof : A2_2a` (proved).
* `a2_2_of_multi : A2_2b → P22.K.A2.A2_2` and `a2_2_of_split : A2_2b1 → A2_2b2 → P22.K.A2.A2_2`.
* `a2_2_iff_multi : P22.K.A2.A2_2 ↔ A2_2b` (tightness).

Reused: `P7.placement_info`, `P7.distinct_rids`, `P7.live_pos`, `P7.read_tally`, the
`Nat.ofDigits` injectivity step of `P7.address_data` (CA1V2_P7_Address.lean:399),
`Contour.record_data`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

section Reads
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

private theorem nodup_filterMap_key {α β κ : Type} (l : List α) (f : α → Option β) (k : α → κ)
    (hl : (l.map k).Nodup)
    (h : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → k a = k a') :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at hl
    have ih' := ih hl.2 fun a ha a' ha' =>
      h a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha')
    cases hf : f a with
    | none =>
      rw [List.filterMap_cons,hf]
      exact ih'
    | some b =>
      rw [List.filterMap_cons,hf,List.nodup_cons]
      refine ⟨fun hb => ?_,ih'⟩
      obtain ⟨a',ha',hfa'⟩ := List.mem_filterMap.mp hb
      have he := h a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') b hf hfa'
      exact hl.1 (List.mem_map.mpr ⟨a',ha',he.symm⟩)

private theorem readAddr_val {a : ℕ × Tape} {n : D7.ReadAddr L p x}
    (h : D11.readAddr L p x w a = some n) : n.val = D5.rdEnc x w a := by
  unfold D11.readAddr at h
  dsimp only at h
  split at h
  · cases h
    rfl
  · cases h

/-- Equal read addresses on a live word: equal position and equal role. -/
private theorem read_data (hw : x.P.live w) {R R' : IRec2 d} {q q' : D4.Inc d}
    (ht : q.1.pos ≤ x.t) (ht' : q'.1.pos ≤ x.t)
    (he : D5.rdEnc x w (D5.address x R q (D5.window L x w R.base q.1) []) =
      D5.rdEnc x w (D5.address x R' q' (D5.window L x w R'.base q'.1) [])) :
    q.1.pos = q'.1.pos ∧ P7.roleField q = P7.roleField q' := by
  unfold D5.rdEnc D5.address at he
  obtain ⟨hv,ht2⟩ := Nat.pair_eq_pair.mp he
  obtain ⟨hl,hd⟩ := Nat.pair_eq_pair.mp ht2
  have hb : 1 < ConcreteCA1.L.codeAT d := by
    unfold ConcreteCA1.L.codeAT
    exact one_lt_pow₀ (by omega) (by decide)
  have hs (s : List Bool) : ∀ k ∈ s.map Bool.toNat, k < ConcreteCA1.L.codeAT d := by
    intro k hk
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hk
    cases b <;> simp <;> omega
  have htape := Nat.ofDigits_inj_of_len_eq hb hl (hs _) (hs _) hd
  have hf := congrArg (List.map fun i : ℕ => i == 1) htape
  have hinv : (fun i : ℕ => i == 1) ∘ Bool.toNat = id := by
    funext z
    cases z <;> rfl
  simp only [List.map_map,hinv,List.map_id] at hf
  simp only [D5.header,D5.fields,List.flatMap_cons,List.append_assoc] at hf
  exact ⟨P7.live_pos x w hw ht ht' hv,(P7.read_tally _ _ _ _ hf).1⟩

/-- **A2_2a.** The read identifiers of one record of a live word are distinct. -/
theorem reads_nodup (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w) :
    ReadsNodup L p x w := by
  classical
  intro r hrec
  have hc : r.parts ∈ D8.placements L p x w :=
    (List.mem_filter.mp (Contour.record_data p x L w r hrec).1).1
  have hnd := P7.distinct_rids L p x w hc
  let f : IRec2 d × D4.Inc d → Option (D7.ReadAddr L p x) := fun z =>
    (if z.2.1.term = .z4 then
      some (D5.address x z.1 z.2 (D5.window L x w z.1.base z.2.1) []) else none).bind
      (D11.readAddr L p x w)
  have he : (Dictionary.dependencies L p x w r).filterMap id =
      (r.parts.flatMap fun I => (D4.rows I.recd).map (I.recd,·)).filterMap f := by
    unfold Dictionary.dependencies D11.baseReads
    rw [List.filterMap_map,List.filterMap_flatMap,List.filterMap_flatMap]
    refine congrArg (fun F => r.parts.flatMap F) (funext fun I => ?_)
    rw [List.filterMap_filterMap,List.filterMap_map]
    refine List.filterMap_congr rfl fun q _ => ?_
    simp only [Function.comp_apply,f]
    split <;> rfl
  rw [he]
  refine nodup_filterMap_key _ f (fun z => z.2.2.rid) hnd ?_
  intro z hz z' hz' n hfz hfz'
  obtain ⟨I,hI,hzI⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hzI
  obtain ⟨I',hI',hzI'⟩ := List.mem_flatMap.mp hz'
  obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hzI'
  obtain ⟨hl,ht,-⟩ := P7.placement_info L p x w hr hg hc hI hq
  obtain ⟨hl',ht',-⟩ := P7.placement_info L p x w hr hg hc hI' hq'
  simp only [f] at hfz hfz'
  obtain ⟨a₁,e₁,h₁⟩ := Option.bind_eq_some_iff.mp hfz
  obtain ⟨a₂,e₂,h₂⟩ := Option.bind_eq_some_iff.mp hfz'
  have ea₁ : a₁ = D5.address x I.recd q (D5.window L x w I.recd.base q.1) [] := by
    split at e₁
    · exact (Option.some.inj e₁).symm
    · cases e₁
  have ea₂ : a₂ = D5.address x I'.recd q' (D5.window L x w I'.recd.base q'.1) [] := by
    split at e₂
    · exact (Option.some.inj e₂).symm
    · cases e₂
  rw [ea₁] at h₁
  rw [ea₂] at h₂
  have hv := (readAddr_val h₁).symm.trans (readAddr_val h₂)
  obtain ⟨hpos,hrole⟩ := read_data hw ht ht' hv
  have r₁ : q.2.rid = q.1.pos * (d+5) + P7.roleField q := hl
  have r₂ : q'.2.rid = q'.1.pos * (d+5) + P7.roleField q' := hl'
  change q.2.rid = q'.2.rid
  rw [r₁,r₂,hpos,hrole]

end Reads

/-- **A2_2a at the selected design.** -/
theorem a2_2a_proof : A2_2a := by
  intro d m hd Q ε h p x hx w hw
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact reads_nodup hx.1 hg hw

/-- `A2_2` from the multi-component recovery alone. -/
theorem a2_2_of_multi (hb : A2_2b) : A2.A2_2 := a2_2_of_pieces a2_2a_proof hb

/-- Tightness at the selected design: the open piece `A2_2b` is equivalent to the frozen `A2_2`. -/
theorem a2_2_iff_multi : A2.A2_2 ↔ A2_2b := by
  refine ⟨fun h₂ => ?_,a2_2_of_multi⟩
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hdis
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have ht : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact (multiRecovery_iff (by omega) ht hw (empty_once hd Q ε h p x hx w hw)
    (reads_nodup hx.1 hg hw) T hc).mpr (h₂ hd Q ε h p x hx w hw ρ u T hs hc hdis)

/-- `A2_2` from the two injections. -/
theorem a2_2_of_split (hf : A2_2b1) (hb : A2_2b2) : A2.A2_2 := a2_2_of_three a2_2a_proof hf hb

#print axioms reads_nodup
#print axioms a2_2a_proof
#print axioms a2_2_of_multi
#print axioms a2_2_of_split
#print axioms a2_2_iff_multi

end CritFPTAS.CA1V2J.P22.K.A22
end
