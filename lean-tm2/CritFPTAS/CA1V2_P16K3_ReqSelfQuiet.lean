import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Col
import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P7K_S4_c_Rows
import CritFPTAS.CA1V2_P7_Address

/-! A directional frame cannot deliver any label. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem D_unnamed {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) {I : Part d x.t} (hi : I ∈ c)
    (hk : I.recd.base.tkind = .D) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) :
    q.2.nm = none := by
  obtain ⟨fs, wired, hfs, hw, -, he⟩ := P7K.S1.mem_decorate.mp hc
  rw [he] at hi
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hi
  obtain ⟨F, hF, hwF⟩ := P7K.S3w.forall₂_mem hw hW
  obtain ⟨a, -, hFa⟩ := P7K.S3w.forall₂_mem hfs hF
  unfold D4.wire at hwF
  obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hwF
  rw [P7K.S4c.rows_emit_project] at hq
  obtain ⟨r, hr, har⟩ := P7.component_mem hqs hq
  rw [(P7K.S3w.arrows_same har).nm]
  obtain ⟨s, front, hf, back, hb, rows, -, hrec⟩ := P7K.S4c.frame_rows hFa
  rw [rows] at hr
  rcases List.mem_append.mp hr with hrf | hrb
  · unfold D4.stopMenus at hf
    obtain ⟨ij, -, hij⟩ := P7.component_mem hf hrf
    simp only [D4.stopped] at hij
    split at hij
    · obtain ⟨r₀, -, rfl⟩ := List.mem_map.mp hij
      rfl
    · simp at hij
  · change F.recd.base.tkind = .D at hk
    rw [hrec] at hk
    change D4.kind (D4.terminal a) = .D at hk
    obtain ⟨u,hu⟩ := (P7K.S2w.back_ok hb).term (List.ne_nil_of_mem hrb)
    rw [hu,D4.kind] at hk
    have hcd : ∃ i, u.st = .CD i := by
      cases he : u.st <;> simp [he,kindOf] at hk ⊢
    obtain ⟨i,hi⟩ := hcd
    simp only [D4.terminalRows,hu,hi] at hb
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_singleton.mp hrb]
    unfold D4.atSlot at hr₀
    obtain ⟨r₁, -, rfl⟩ := List.mem_map.mp hr₀
    rfl

theorem D_quiet (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (r : PlacedReq hd Q ε h p x w)
    {I : Part d x.t} (hi : I ∈ r.1.1.2) (hk : I.recd.base.tkind = .D) :
    canonDeliveries x w (canonPart (plan hd Q ε h) p I) = ∅ := by
  have hc := ((P21.Occurrence.placed_mem (plan hd Q ε h) p x w).mp r.1.2).2.resolve_left
    (List.ne_nil_of_mem hi)
  exact canonDeliveries_empty_of_no_nm x w _ (fun _ hq => D_unnamed hc.1 hi hk hq)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
