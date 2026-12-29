import CritFPTAS.CA1V2_P16K3_WallPot
import CritFPTAS.CA1V2_P16K3_WallVisible

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 D4 P3 P7.Shuffle P16
open private P16.altAgy.quadrature_nonempty from CritFPTAS.CA1V2_P16_alt_agy_Replay
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem stretch_le (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Replay d x.t} (ha : r ∈ finals L p x (permanents x.P w)) {bs : List (Block d)}
    (hbs : bs ∈ group L.block.g r r.work []) {b : Block d} (hb : b ∈ bs)
    {j e : ℕ} {u : List (SC.Phi.Rec d)} (ht : b.terminal = .ob j e u) :
    b.stretch.length ≤ 2 * altCodex2.degree p.R (restrictTo L.block.g p.R r b).src := by
  obtain ⟨m,⟨Q⟩⟩ := AH.exists_quadrature d
  obtain ⟨i⟩ := P16.altAgy.quadrature_nonempty Q
  let ρ : Fin x.t → Fin m := fun _ => i
  obtain ⟨l,_,he,_⟩ := P7.local_replay Q hd L p x _ (D3.draw w ρ) r ha
  have hal := allocate hd hr hg Q ρ ha he hbs
  have hc := hal.covers_work hd hr hg ha hbs
  have ha' : r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := ha
  obtain ⟨ys,hy,hz⟩ := follows_induction hd hr hg hal.sorted hb
    (fun s hs hcs => init_tracks hd hr hg hal.sorted hb hs hcs) ha' hc
  have hlen (xs : List (Item d)) : ((xs.map face).filterMap id).length ≤ pot xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons y xs ih =>
      cases y with
      | ob => simpa [-List.filterMap_map,pot,face,SC.Phi.N.lemmaB_inj_aux.jw,Item.free,Item.unf] using ih
      | wd u =>
        simp [-List.filterMap_map,pot,face,SC.Phi.N.lemmaB_inj_aux.jw,Item.free] at ih ⊢
        omega
  rw [← get_stretch hd hr hg ha hbs hb ht hz]
  exact (hlen _).trans (final_pot hd hr hg (perm_bound x w) hy)

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
