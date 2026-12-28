import CritFPTAS.CA1V2_P16K3_WallAdded
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Move

/-! At a joining event the gaps determine the near endpoints. The exposed
    words and the event tape thus suffice to decode the new record. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open AH ReadoutAsm CA2 SC.Phi SC.Words D3 P3
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux P7.Shuffle

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d g : ℕ} {xs ys : List (Item d)} {r q : Move d}

theorem decode (hd : 2 ≤ d) (hg : 2 ≤ g) (hx : SC.Phi.Inv g xs) (hy : SC.Phi.Inv g ys)
    (hr : r ∈ moves g xs) (hq : q ∈ moves g ys)
    (hw : r.word = q.word) (he : r.events = q.events)
    (hl : jLE r.events = true → face r.left = face q.left)
    (hk : jRE r.events = true → face r.right = face q.right) :
    face r.result = face q.result ∧ addition r = addition q := by
  obtain ⟨hf,_,hn⟩ := Coordinates.move_focus (l := ⟨xs,fun _ _ => 0,[]⟩) hr
  obtain ⟨hf',_,hn'⟩ := Coordinates.move_focus (l := ⟨ys,fun _ _ => 0,[]⟩) hq
  have hxg := hx.gap
  have hyg := hy.gap
  have hfx : xs = r.pre ++ r.left :: Item.wd r.word :: r.right :: r.post := (focus_spec hf).1
  have hfy : ys = q.pre ++ q.left :: Item.wd q.word :: q.right :: q.post := (focus_spec hf').1
  rw [hfx] at hxg
  rw [hfy,← hw] at hyg
  obtain ⟨hxL,hxR⟩ := gap_win hxg
  obtain ⟨hyL,hyR⟩ := gap_win hyg
  rw [← hw,← he] at hn'
  have hs : nw g q.left (shW 0 r.word) q.right r.events = some q.result := by
    rw [shW_zero]
    exact hn'
  obtain ⟨hL,hR⟩ := nw_pin hn hs
  rw [shW_zero] at hL hR
  have left (j : jLE r.events = true) : r.left.hi = q.left.hi := by
    have h := hL j
    simp only [gapB,Item.lo] at h
    omega
  have right (j : jRE r.events = true) : r.right.lo = q.right.lo := by
    have h := hR j
    simp only [gapB,Item.hi] at h
    omega
  obtain ⟨hf,_,_,A,hA,hB⟩ := P22.K.A22.Back.nw_update hn hn'
    (fun j => ⟨left j,hl j⟩) (fun j => ⟨right j,hk j⟩)
  rw [he] at hB
  have ha : addition r = A :=
    List.append_cancel_left (List.append_cancel_right ((att_eq hd hg hx hr).symm.trans hA))
  have hb : addition q = A :=
    List.append_cancel_left (List.append_cancel_right ((att_eq hd hg hy hq).symm.trans hB))
  exact ⟨hf,ha.trans hb.symm⟩


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
