import CritFPTAS.CA1V2_P16K3_TimeForm
import CritFPTAS.CA1V2_P16K3_ArrowScalarContact
import CritFPTAS.CA1V2_P16K3_ArrowCopy

/-! The two predecessor fields of a mode are assigned at the receiver.
All other fields depend on the individual record and its label. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K altAgy altAgy.W2
open Arrow ArrowForest P16K2Skeptic.DartCX P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d t m n : ℕ}

def raw (u : CanonPart d t) (l : WireLabel d t) : Mode :=
  ⟨u.core.recd.base.kDeg, u.core.recd.base.lCont, u.core.recd.base.Gst,
   (D4.mainLeg l.2.2.1).length - 1, (D4.testLeg l.2.2.1).length - 1,
   MatJoint.common l.2.2.1, l.2.2.1.ch, l.2.2.1.alt,
   if l.2.2.1.ch = .fore then .static else l.2.2.1.term, .none, .none⟩

def pack (r : Fin (n+1)) (b : Fin (n+1) → Mode) (z : Fin (n+1) → Port)
    (j : Fin (n+1)) : Mode :=
  {b j with
    first := if h : 0 < j.val then z ⟨j.val-1,by omega⟩ else .none
    last := if j = r then z (Fin.last n) else .none }

theorem pack_spec (r : Fin (n+1)) (b : Fin (n+1) → Mode)
    (P : Fin (n+1) → Port → Prop) (hb : ∀ i, (b i).Valid)
    (hz : ∀ i, ∃ z : Port, (z = .none ∨ z.Legal (b (ArrowForest.step r i))) ∧ P i z) :
    ∃ z : Fin (n+1) → Port, (∀ j, (pack r b z j).Valid) ∧
      ∀ i, P i ((pack r b z (ArrowForest.step r i)).incoming i) := by
  have same (r i : Fin (n+1)) (b : Fin (n+1) → Mode) (z : Fin (n+1) → Port) :
      (pack r b z (ArrowForest.step r i)).incoming i = z i := by
    by_cases hi : i = Fin.last n
    · simp [hi,Mode.incoming,pack,ArrowForest.step]
    have hh : i.val < n := (lt_of_le_of_ne (Fin.le_last i) (fun e => hi (Fin.ext e)))
    simp [Mode.incoming,hi,pack,ArrowForest.step,hh]

  have good (r : Fin (n+1)) (b : Fin (n+1) → Mode) (z : Fin (n+1) → Port)
      (hb : ∀ i, (b i).Valid)
      (hz : ∀ i, z i = .none ∨ (z i).Legal (b (ArrowForest.step r i)))
      (j : Fin (n+1)) : (pack r b z j).Valid := by
    have hv (i : Fin (n+1)) (hi : ArrowForest.step r i = j) : (z i).Valid (b j).G (b j).m := by
      have hs := hz i
      rw [hi] at hs
      have hl := (hb j).left
      have hr := (hb j).right
      cases he : z i <;> simp [he,Port.Legal,Port.Valid,Mode.m] at hs ⊢ <;> omega
    refine ⟨(hb j).pos,(hb j).chan,(hb j).left,(hb j).right,(hb j).terms,?_,?_⟩
    · by_cases hp : 0 < j.val
      · simpa only [pack,Mode.m,dif_pos hp] using hv ⟨j.val-1,by omega⟩
          (by unfold ArrowForest.step; rw [dif_pos (by dsimp; omega)]; apply Fin.ext; dsimp; omega)
      · simp [pack,hp,Port.Valid]
    · by_cases he : j = r
      · simpa only [pack,Mode.m,if_pos he] using hv (Fin.last n) (by simp [ArrowForest.step,he])
      · simp [pack,he,Port.Valid]

  choose z hz hp using hz
  exact ⟨z,good r b z hb hz,fun i => by rw [same]; exact hp i⟩

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  {p : Par} {x : Instc d} {w : Word d x.t}
local notation "L₀" => (plan hd Q ε h)

private theorem shape {L : Plan d} {wd j : ℕ} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd j none s)
    (hne : q.1.ch ≠ .stop) (hnf : q.1.ch ≠ .fore) (hz : q.1.term ≠ .z4) :
    q.1.term = .static ∨ q.1.term = .u2lo ∨ ∃ k, q.1.term = .u2hi k := by
  obtain ⟨a,ha,t,ht,rfl⟩ := S1.mem_atSlot hq
  obtain ⟨v,hv,htv⟩ := List.mem_flatMap.mp ht
  have he : v.ch ≠ .stop ∧ v.ch ≠ .fore := by
    rw [← (S1.er_fields (S1.er_of_mem_terms htv)).2.1]
    exact ⟨hne,hnf⟩
  have hs : v.term = .static := by
    obtain ⟨_,rfl,_⟩ := S1.mem_alternatives hv
    exact (S1.label_props ha).1
  change t.term ≠ .z4 at hz
  change t.term = .static ∨ t.term = .u2lo ∨ ∃ k, t.term = .u2hi k
  rcases List.mem_cons.mp htv with rfl|ht
  · exact .inl hs
  rcases List.mem_append.mp ht with ht|ht
  · have hu : v.ch = .phys ∨ v.ch = .aux ∨ v.ch = .mat := by
      cases hc : v.ch <;> simp [hc] at he ⊢
    rcases hu with hu|hu|hu <;> simp only [hu] at ht
    all_goals
      rcases List.mem_cons.mp ht with rfl|ht
      · exact .inr (.inl rfl)
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
      exact .inr (.inr ⟨k,rfl⟩)
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    exact (hz rfl).elim

theorem raw_valid (hr : 1 ≤ p.R) {c : List (Part d x.t)}
    (hc : Arrow.Context L₀ p x w c) (ho : isOpt L₀ p x c)
    (hs : ∀ I ∈ c, EmptySource L₀ p x I)
    {u : CanonPart d x.t} (hu : u ∈ records L₀ p c)
    {l : WireLabel d x.t} (hl : Labels u l) :
    (raw u l).Valid ∧
      ((raw u l).ch = .fore → (raw u l).m = 0 ∧ (raw u l).term = .static) ∧
      ((raw u l).ch ≠ .mat → (raw u l).sendLen = (raw u l).m) := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨B,idx,hi⟩ := hs I hI
  obtain ⟨J,hJ,-,ht,hw,_⟩ := free_copy (hc.decorate (List.ne_nil_of_mem hI)) hI
    (ho _ hI).1 B idx hi
  have hk : 1 ≤ I.recd.base.kDeg := by
    have hpos := (free_has_profile hd Q ε h p x hr hJ).1
    rwa [IRec.kDeg,ht,hw] at hpos
  obtain ⟨q,hq,_⟩ := hc.unique_terminal ho hI
  have hslt := hc.unw_atSlot ho hu hq
  unfold raw
  rw [← hl.2.2 q hq]
  have hz := (ho _ hI).2.2.2 q hq.1
  have hc' : MatJoint.common q.1 ≤ min ((D4.mainLeg q.1).length - 1)
      ((D4.testLeg q.1).length - 1) := Nat.findGreatest_le _
  refine ⟨⟨hk,hq.2,(le_min_iff.mp hc').1,(le_min_iff.mp hc').2,?_,trivial,trivial⟩,?_,?_⟩
  · by_cases hf : q.1.ch = .fore
    · exact .inl (if_pos hf)
    simpa only [if_neg (show (S2w.unw q).1.ch ≠ .fore from hf)] using
      shape hslt hq.2 hf hz
  · intro hf
    change q.1.ch = .fore at hf
    have hl : q.1.legs = [] := by
      rcases (hc.terminal_shape ho hI hq).2.2.2 with ⟨_,he⟩|⟨_,_,⟨h|h,_⟩|⟨h,_⟩⟩
      · exact he
      all_goals simp [hf] at h
    refine ⟨?_,if_pos hf⟩
    change MatJoint.length q.1 = 0
    simp [MatJoint.length,D4.testLeg,D4.mainLeg,hl]
  · intro hm
    change q.1.ch ≠ .mat at hm
    have hl : q.1.legs[1]? = none := by
      rcases (hc.terminal_shape ho hI hq).2.2.2 with ⟨_,he⟩|⟨_,_,⟨_,he⟩|⟨h,_⟩⟩
      · simp [he]
      · simp [he]
      · exact (hm h).elim
    change (if q.1.ch = .mat then (D4.testLeg q.1).length - 1 - 1 else
      (D4.mainLeg q.1).length - 1) = MatJoint.length q.1
    have ht : D4.testLeg q.1 = D4.mainLeg q.1 := by simp [D4.testLeg,hl]
    have hf : (D4.mainLeg q.1).length - 1 ≤ MatJoint.common q.1 := by
      unfold MatJoint.common
      rw [ht,min_self]
      exact Nat.le_findGreatest le_rfl rfl
    rw [if_neg hm,MatJoint.length,ht]
    omega

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end

/-! Choose one true landing for each nonzero parent edge and store it at
the receiving vertex. A nontrivial matrix return uses the complete output arm. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K altAgy altAgy.W2
open Arrow ArrowForest P16K2Skeptic.DartCX P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d t m n : ℕ}

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  {p : Par} {x : Instc d} {w : Word d x.t}
  (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)

private def Landing (x : Instc d) (w : Word d x.t) (D : ℕ) (b a : Mode)
    (l k : WireLabel d x.t) (z : Port) : Prop :=
  (b.ch ≠ .fore → z.Legal a ∧ z.Contact x w D l.1.val (sendArm x l) k) ∧
  (b.ch = .mat → b.m ≤ b.sendLen + b.outLen ∧ a.outLen ≤ z.depth)

private theorem port_exists (hw : (x.P.bareRun w).isSome) {c : List (Part d x.t)}
    (hc : Arrow.Context L₀ p x w c) (ho : isOpt L₀ p x c)
    {u v : CanonPart d x.t} (hu : u ∈ records L₀ p c) (hv : v ∈ records L₀ p c)
    (hp : Parent u v) {l k : WireLabel d x.t} (hl : Labels u l) (hk : Labels v k)
    (hnu : ∀ q, Terminal u.core.recd q → unitFixedRow L₀ p x w hd η (u.core.recd,q) ≠ 0)
    (hnv : ∀ q, Terminal v.core.recd q → unitFixedRow L₀ p x w hd η (v.core.recd,q) ≠ 0) :
    ∃ z : Port, (z = .none ∨ z.Legal (raw v k)) ∧
      Landing x w ((L₀).block.Dc+1) (raw u l) (raw v k) l k z := by
  have hD : 1 ≤ (L₀).block.Dc := Nat.succ_le_succ (Nat.zero_le _)
  have hch {b : RowCh} (hh : channel u b) : l.2.2.1.ch = b := by
    obtain ⟨q,hq,he⟩ := hh
    rw [← hl.2.2 q hq]
    exact he
  rcases hp with ⟨_,_,hf⟩ | hp
  · have hf' : (raw u l).ch = .fore := hch hf
    exact ⟨.none,.inl rfl,fun h => (h hf').elim,fun h => by rw [hf'] at h; contradiction⟩
  have hp' : Parent u v := .inr hp
  rcases hp.2 with ⟨⟨f,hf⟩,_,_⟩|hs
  · have hlm := hch (show channel u .mat from ⟨f,hf⟩)
    obtain ⟨_,e,he,_⟩ := hc.matrix_link ho hu hv hp' hf
    have hkm : k.2.2.1.ch = .mat := by rw [← hk.2.2 e he.1]; exact he.2
    have hM : 1 ≤ (L₀).M := le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd)
    obtain ⟨_,_,_,_,hlen,_,hrel,hsize⟩ := hc.matrix_label_drop hd η hM rfl hD ho hw
      hu hv hp' hf he (hnu _ hf.1) (hnv _ he.1) hl hk
    refine ⟨.main (raw v k).R,.inr le_rfl,fun _ => ⟨le_rfl,?_⟩,fun _ => ⟨?_,?_⟩⟩
    · dsimp only [Port.Contact,Port.arm,Port.depth,sendArm,raw]
      rw [if_pos hlm,if_neg (by rw [hkm]; decide),← hlen,List.take_length]
      exact hrel
    · simp only [Mode.sendLen,Mode.outLen,Mode.m,raw,hlm,if_true]
      exact hsize
    · simp [Mode.outLen,raw,hkm,Port.depth]
  · have hsc : l.2.2.1.ch = .phys ∨ l.2.2.1.ch = .aux := hs.imp hch hch
    have hm : l.2.2.1.ch ≠ .mat := by rcases hsc with h|h <;> rw [h] <;> decide
    have H (z : Port) (hz : z.Legal (raw v k))
        (he : z.Contact x w ((L₀).block.Dc+1) l.1.val (MatJoint.arm x true l.2.2) k) :
        Landing x w ((L₀).block.Dc+1) (raw u l) (raw v k) l k z :=
      ⟨fun _ => ⟨hz,by rw [sendArm,if_neg hm]; exact he⟩,fun hh => (hm hh).elim⟩
    rcases hc.scalar_label_drop hw hD ho hu hv hp' hl hk (decide_eq_true hsc) with
      ⟨a,ha,he⟩|⟨a,hc',ha,he⟩|⟨j,hj,hk',he⟩
    · exact ⟨.main a,.inr ha,H _ ha he⟩
    · refine ⟨.test a,.inr ⟨hc',ha⟩,H _ ⟨hc',ha⟩ ?_⟩
      dsimp only [Port.Contact,Port.arm,Port.depth]
      rw [if_neg (by rw [hc']; decide)]
      exact he
    · exact ⟨.shift j,.inr hj,H _ hj ⟨hk',he⟩⟩

theorem covers_exists (hr : 1 ≤ p.R) (hw : (x.P.bareRun w).isSome)
    {G : Finset (Finset (CanonPart d x.t))}
    (hG : ∀ B ∈ G, ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    {r : Fin (n+1)} {u : Fin (n+1) → CanonPart d x.t} (hu : Spine G n r u)
    (l : Fin (n+1) → WireLabel d x.t) (hl : ∀ i, Labels (u i) (l i))
    (hne : ∀ i q, Terminal (u i).core.recd q →
      unitFixedRow L₀ p x w hd η ((u i).core.recd,q) ≠ 0) :
    ∃ b, Covers x w ((L₀).block.Dc+1) r b u l := by
  obtain ⟨B,hB,hmem⟩ := hu.block
  obtain ⟨c,hc,ho,hcl,_,hs⟩ := hG B hB
  have hm (i : Fin (n+1)) := hcl.1 (hmem i)
  let b := fun i => raw (u i) (l i)
  let f := ArrowForest.step r
  have hv (i : Fin (n+1)) := raw_valid hd Q ε h hr hc ho hs (hm i) (hl i)
  obtain ⟨z,hzb,hz⟩ := pack_spec r b
    (fun i => Landing x w ((L₀).block.Dc+1) (b i) (b (f i)) (l i) (l (f i)))
    (fun i => (hv i).1)
    (fun i => port_exists hd Q ε h η hw hc ho (hm i) (hm (f i))
      (hu.edge i) (hl i) (hl (f i)) (hne i) (hne (f i)))
  have hh (i : Fin (n+1)) {a : RowCh} (hch : channel (u i) a) : (b i).ch = a := by
    obtain ⟨q,hq,he⟩ := hch
    change (l i).2.2.1.ch = a
    rw [← (hl i).2.2 _ hq]
    exact he
  have hscalar (i : Fin (n+1)) (hi : Scalar (u i)) :
      (b i).ch ≠ .fore ∧ (b i).ch ≠ .mat := by
    rcases hi with hi|hi <;> rw [hh i hi] <;> decide
  refine ⟨pack r b z,⟨⟨hzb,fun i => (hv i).2.1,?_,fun i => (hv i).2.2,?_,?_,
    fun i hi => hscalar i (hu.path i hi),?_⟩,?_,?_⟩⟩
  · exact fun i hi => ((hz i).1 hi).1
  · intro i
    by_cases hm : (b i).ch = .mat
    · exact ((hz i).2 hm).1
    exact ((hv i).2.2 hm).symm.le.trans (Nat.le_add_right _ _)
  · exact fun i hi => ((hz i).2 hi).2
  · rcases hu.cycle with ⟨he,hf⟩|hs|⟨he,hs⟩
    · exact .inl ⟨he,hh r hf⟩
    · exact .inr (.inl fun i hi => hscalar i (hs i hi))
    · exact .inr (.inr ⟨he,fun i hi => hh i (hs i hi)⟩)
  · intro i
    exact ⟨hl i,rfl,rfl,rfl,rfl,rfl,fun hn => (if_neg hn).symm,rfl,rfl,rfl⟩
  · exact fun i hi => ((hz i).1 hi).2

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
