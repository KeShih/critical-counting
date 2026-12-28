import CritFPTAS.CA1V2_P16K3_WallFixed
import CritFPTAS.CA1V2_P16K3_WallDecode
import CritFPTAS.CA1V2_P16K3_WallKept

/-! Decoding a restricted replay from its events, including joins to a wall. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 D4 P3 P7.Shuffle
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux P16 ReplayScale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d g : ℕ}

structure Link (g : ℕ) (b : Block d) (xs : List (Item d)) (s : Step) (r q : Move d) : Prop where
  valid : ∃ ws, SC.Phi.Inv g ws ∧ r ∈ moves g ws
  key : s.origin = r.word.s ∧ D4.events s = r.events.flatMap eventTape
  loc : localMove g xs s = some q
  cor : Corresponds b r q
  cut : ∃ l u, focus xs = some (q.pre,l,r.word,u,q.post) ∧
    face q.left = face l ∧ face q.right = face u

inductive Walk (g : ℕ) (b : Block d) (xs : List (Item d)) :
    List Step → List (List (Ev d)) → List (Item d) → Set (SC.Phi.Rec d) → Prop
  | start : Walk g b xs [] [] xs ∅
  | take {ss es ys K s r q} (h : Walk g b xs ss es ys K) (hm : Link g b ys s r q) :
    Walk g b xs (ss ++ [s]) (es ++ [r.events]) q.work (K ∪ {z | z ∈ addition r})

variable {b b' : Block d} {xs ys xs' ys' : List (Item d)}
  {r q r' q' : Move d} {s s' : Step} {ss ss' : List Step}
  {es es' : List (List (Ev d))} {K K' : Set (SC.Phi.Rec d)}

private theorem same_face {u v : Item d} (h : ∀ y, u = .wd y ↔ v = .wd y) : face u = face v := by
  refine Classical.byContradiction fun hn => hn ?_
  apply Option.ext
  intro y
  rw [face_eq,face_eq]
  exact h y

theorem Link.congr (hd : 2 ≤ d) (hg : 2 ≤ g) (h : Link g b xs s r q)
    (h' : Link g b' xs' s' r' q') (hx : xs.map face = xs'.map face)
    (he : r.events = r'.events) (T : Trace d) :
    s.origin = s'.origin ∧ D4.events s = D4.events s' ∧
    q.work.map face = q'.work.map face ∧ addition r = addition r' ∧ T.move q = T.move q' := by
  obtain ⟨ws,hi,hm⟩ := h.valid
  obtain ⟨ws',hi',hm'⟩ := h'.valid
  obtain ⟨l,u,hf,hl,hu⟩ := h.cut
  obtain ⟨l',u',hf',hl',hu'⟩ := h'.cut
  obtain ⟨hw,hL,hR,hpre,hpost⟩ := focus_faces hf hf' hx
  have hleft := hl.trans (hL.trans hl'.symm)
  have hright := hu.trans (hR.trans hu'.symm)
  have h₁ (hj : jLE r.events = true) : face r.left = face r'.left :=
    (same_face (h.cor.left hj).1).trans <| hleft.trans
      (same_face (h'.cor.left (he ▸ hj)).1).symm
  have h₂ (hj : jRE r.events = true) : face r.right = face r'.right :=
    (same_face (h.cor.right hj).1).trans <| hright.trans
      (same_face (h'.cor.right (he ▸ hj)).1).symm
  obtain ⟨hout,hnew⟩ := decode hd hg hi hi' hm hm' hw he h₁ h₂
  have hr := (same_face h.cor.output).symm.trans (hout.trans (same_face h'.cor.output))
  have hword := h.cor.issuer.trans (hw.trans h'.cor.issuer.symm)
  have hev := h.cor.same.trans (he.trans h'.cor.same.symm)
  refine ⟨by rw [h.key.1,h'.key.1,hw],by rw [h.key.2,h'.key.2,he],?_,hnew,
    trace_move hword hev hleft hright hr T⟩
  unfold Move.work wrap
  rw [hev]
  cases jLE q'.events <;> cases jRE q'.events <;>
    simp [hpre,hpost,hleft,hright,hr]

theorem Walk.tapes (h : Walk g b xs ss es ys K) :
    es.map (fun E => E.flatMap eventTape) = ss.map D4.events ∧
    ∀ E ∈ es, ∃ l u z, E ∈ coreEvs g l u z := by
  induction h with
  | start => exact ⟨rfl,by simp⟩
  | @take ss es ys K s r q h hm ih =>
    refine ⟨by rw [List.map_append,List.map_append,ih.1,List.map_singleton,List.map_singleton,
      hm.key.2],?_⟩
    intro E hE
    rcases List.mem_append.mp hE with he | he
    · exact ih.2 E he
    obtain ⟨ws,_,hr⟩ := hm.valid
    rw [List.mem_singleton.mp he]
    exact ⟨_,_,_,(Coordinates.move_focus (l := ⟨ws,fun _ _ => 0,[]⟩) hr).2.1⟩

theorem Walk.run (h : Walk g b xs ss es ys K) (T : Trace d) (zs : List Step) :
    Trace.run g T xs (ss ++ zs) = Trace.run g (Trace.run g T xs ss) ys zs := by
  induction h generalizing zs with
  | start => exact Classical.byContradiction fun hn => hn rfl
  | @take ss es ys K s r q h hm ih =>
    rw [List.append_assoc,ih,ih [s]]
    simp only [List.singleton_append,Trace.run,hm.loc]

def keys (ss : List Step) := ss.map fun s => (s.origin,D4.events s)

theorem Walk.congr (hd : 2 ≤ d) (hg : 2 ≤ g) (h : Walk g b xs ss es ys K)
    (h' : Walk g b' xs' ss' es' ys' K') (hx : xs.map face = xs'.map face)
    (he : es = es') (T : Trace d) :
    keys ss = keys ss' ∧ ys.map face = ys'.map face ∧ K = K' ∧
      Trace.run g T xs ss = Trace.run g T xs' ss' := by
  induction h generalizing ss' es' ys' K' with
  | start => cases h' with
    | start => exact ⟨rfl,hx,rfl,rfl⟩
    | take => simp at he
  | @take ss es ys K s r q h hm ih =>
    cases h' with
    | start => simp at he
    | @take ss' es' ys' K' s' r' q' h' hm' =>
      have hr := congrArg List.reverse he
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq,
        List.reverse_inj] at hr
      obtain ⟨hk,hy,hK,ht⟩ := ih h' hr.2
      obtain ⟨ho,hv,hf,ha,hmv⟩ := hm.congr hd hg hm' hy hr.1 (Trace.run g T xs' ss')
      refine ⟨?_,hf,by rw [hK,ha],?_⟩
      · unfold keys at hk ⊢
        rw [List.map_append,List.map_append,hk,List.map_singleton,List.map_singleton,ho,hv]
      · rw [h.run,h'.run,ht]
        simp only [Trace.run,hm.loc,hm'.loc,hmv]


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
