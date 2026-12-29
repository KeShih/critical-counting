import CritFPTAS.CA1V2_P16K3_ArrowBlock

/-!
# Receiver addresses in optional blocks

A frame with a D-terminal annotates every row by the same rule for
the row identifier, including stopped rows. Thus a scalar declaration's
carrier and a matrix receiver both have the identifier determined by the
target pivot. The destination contributes no independent address choice.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d}

theorem Context.opt_rid (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    q.2.rid = q.2.wd * (d+5) := by
  obtain ⟨front,hfront,z,hr,y,hy,hs⟩ :=
    split_rows (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1
  rw [hr] at hq
  rcases List.mem_append.mp hq with hq|hq
  · unfold D4.stopMenus at hfront
    obtain ⟨ij,-,hi⟩ := P7.component_mem hfront hq
    obtain ⟨hwd,hn,hpos,-,-,hf⟩ := S3w.stopped_facts hi
    simp [hf.rid,hpos,hwd,S3w.roleField,hn]
  · obtain rfl := List.mem_singleton.mp hq
    obtain ⟨hwd,hn,hpos,-,hf⟩ := S3w.atSlot_facts hy
    simp [hs.rid,hs.wd,hf.rid,hpos,hwd,S3w.roleField,hn]

theorem Context.opt_receiver (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    q.2.rcv = q.1.tgt.map (fun j => j * (d+5)) := by
  obtain ⟨fs,F,hF,q₀,hq₀,ha,hfs,hpart⟩ := hc.frame_of hI hq
  have rid (G : D4.Frame d x.t) (hG : G ∈ fs) (y : D4.Inc d) (hy : y ∈ D4.rows G.recd) :
      y.2.rid = y.2.wd * (d+5) := by
    obtain ⟨J,hJ,-,hsame⟩ := hpart G hG
    obtain ⟨z,hz,hs⟩ := S3w.forall₂_mem_left hsame hy
    rw [← hs.rid,← hs.wd]
    exact hc.opt_rid ho hJ hz
  rcases S3w.arrows_cases ha with ⟨-,y,hy,_,_,_,-,-,-,he⟩ |
      ⟨-,a,D,f,n,-,hD,-,hfind,he⟩ | ⟨-,-,he⟩
  · obtain ⟨G,hG,hyG⟩ := List.mem_flatMap.mp hy
    rw [he]
    exact congrArg some (rid G hG y hyG)
  · obtain ⟨G,hG,hDG⟩ := List.mem_flatMap.mp hD
    obtain ⟨_,hgen⟩ := hfs G hG
    have hg := S3w.frame_gen hgen
    have hdecl := S3w.decl_facts hg hDG
    have hf := S3w.face_of_find hfind
    have hwall : D.wall = false := by
      rw [hdecl.wall,decide_eq_false_iff_not]
      intro hw
      obtain ⟨J,hJ,-,hsame⟩ := hpart G hG
      obtain ⟨z,hz,-⟩ := hc.unique_terminal ho hJ
      obtain ⟨y,hy,hs⟩ := S3w.forall₂_mem hsame hz.1
      exact hz.2 (hs.ch.trans (hg.wallStop hw _ hy))
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (hdecl.isSome hwall f hf)
    obtain ⟨u,hu,hrid,hwd⟩ := hdecl.carrier f hf _ hk
    rw [← S3w.rows_snd hg.len] at hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    rw [he]
    change f.carrier = some (D.owner * (d+5))
    rw [hk,← hrid,rid G hG y hy,hwd,hdecl.owner]
  · obtain ⟨_,hgen⟩ := hfs F hF
    have hf := (S3w.frame_gen hgen).row _ hq₀
    simp [he,hf.rcv,hf.tgt]

theorem Context.address (hc : Context L p x w c) (ho : isOpt L p x c)
    {u v : CanonPart d x.t} (hu : u ∈ records L p c)
    (hp : Parent u v) (hq : Terminal u.core.recd q) :
    let j := if q.1.ch = .fore then none else some (node v).1
    q.1.tgt = j ∧ q.2.rcv = j.map (fun i => i * (d+5)) := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  change Terminal I.recd q at hq
  intro j
  suffices he : q.1.tgt = j from ⟨he,by rw [← he]; exact hc.opt_receiver ho hI hq.1⟩
  rcases hc.classify ho hI hq with ⟨h,-,ht,-⟩ | ⟨J,⟨-,ht,he,hch⟩,-⟩
  · simpa [j,h] using ht
  have h : q.1.ch ≠ .fore := by
    rcases hch with ⟨hm,-⟩|⟨hs|hs,-⟩
    · rw [hm]; decide
    all_goals rw [hs]; decide
  have hm : (node (canonPart L p I)).2 = {J.recd.base.tmark} := he
  rcases hp with ⟨h0,-⟩|⟨h1,-⟩
  · rw [h0] at hm
    exact False.elim (Finset.singleton_ne_empty _ hm.symm)
  · rw [h1,singleton_inj] at hm
    simp [j,h,ht,hm]

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
