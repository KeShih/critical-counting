import CritFPTAS.CA1V2_P16K3_DartRate
import CritFPTAS.CA1V2_P16K3_ReqMatPorts
import CritFPTAS.CA1V2_P16K3_ArrowWire
import CritFPTAS.CA1V2_P16K3_ArrowProjection
import CritFPTAS.CA1V2_P16K3_DartPrefix

/-! Forget matrix receivers before summing over endpoint keys. A projected cycle
still knows the receiver from the position of the next row. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC P7K.S2w MatJoint
open private ReqMatPorts.slot_path ReqMatPorts.path_key from CritFPTAS.CA1V2_P16K3_ReqMatPorts
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m k t : ℕ}

def matCode (u : CanonPart d t) : D4.Inc d :=
  if h : ∃ f, MatrixEnd u f then unw h.choose
  else D4.annotate 0 none (D4.vacant 0 u.core.recd.base.tslot .mat)

def matVector (u : Fin (k+1) → CanonPart d t) := fun i => matCode (u i)

def matRestore (j : ℕ) (y : D4.Inc d) : D4.Inc d :=
  ({y.1 with tgt := some j},{y.2 with out := .mat, rcv := some (j * (d+5))})

theorem matCode_eq {u : CanonPart d t} {f : D4.Inc d} (hu : ∃! e, MatrixEnd u e)
    (hf : MatrixEnd u f) : matCode u = unw f := by
  rw [matCode,dif_pos hu.exists,hu.unique hu.exists.choose_spec hf]

theorem mat_key {x : Instc d} {w : Word d x.t} {r : ℕ} {b : Key x} {z : D8.Dart x}
    (hb : b ∈ inKeys x w r z) : r ∈ range (Fintype.card x.V) ∧ b ∈ keys x w r := by
  obtain ⟨_,_,ht⟩ := mem_biUnion.mp hb
  obtain ⟨hi,hA⟩ := mem_sigma.mp ht
  obtain ⟨ha,hl,_⟩ := (SCGeom.mem_armsTo _).mp hA
  have hmax := List.Nodup.length_le_card ha.2.1
  exact ⟨mem_range.mpr (by omega),mem_sigma.mpr ⟨(mem_filter.mp hi).1,
    mem_filter.mpr ⟨Walks.mem_pfrom.mpr ⟨ha.1,ha.2.1,ha.2.2.1⟩,hl⟩⟩⟩

theorem mat_main {x : Instc d} {b : Key x} {u : CanonPart d x.t}
    (hu : ∃! e, MatrixEnd u e) (hb : outKey x b u) : matWide x true b (matCode u) := by
  obtain ⟨e,he,hj,hm⟩ := hb
  rw [matCode_eq hu he]
  change (e.1.pos = b.1 ∧ b.2 <+: (D4.mainLeg e.1).map (vDec x.P)) ∧
    (D4.mainLeg e.1).length ≤ b.2.length + 1
  rw [hm]
  simp [List.map_map,Function.comp_def,vDec_vEnc,hj]

theorem mat_test {x : Instc d} {b : Key x} {u : CanonPart d x.t}
    (hu : ∃! e, MatrixEnd u e) (hb : inKey x b u) : matPrefix x false b (matCode u) := by
  obtain ⟨e,he,hj,hp,_⟩ := hb
  rw [matCode_eq hu he]
  refine ⟨hj.symm,?_⟩
  change b.2 <+: (D4.testLeg e.1).map (vDec x.P)
  simpa [List.map_map,Function.comp_def,vDec_vEnc] using hp.map (vDec x.P)
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t+1) → ℝ)
    (G : Finset (Finset (CanonPart d x.t))) (q : ℝ)
    (D : Finset (CanonPart d x.t)) (a : CanonPart d x.t → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "V₀" => (dartWeight hd Q ε h p x w η M q a)
local notation "K₀" => (fun u : CanonPart d x.t => matLength (matCode u))
local notation "Live₀" => (activeCycles hd Q ε h p x w η M)
local notation "X₀" => (fun k l => Live₀ (dartCycles hd Q ε h x w G D K₀ k l))

def matMenu :=
  (D.image matCode).filter fun f => f.1.ch = .mat ∧
    ∃ s, f ∈ D4.atSlot L₀ x w f.1.pos f.1.pos none s

local notation "T₀" => (matMenu hd Q ε h x w D)

section Contact
variable (hG : ∀ B ∈ G, ∃ c, Context (plan hd Q ε h) p x w c ∧ isOpt (plan hd Q ε h) p x c ∧
      Cluster.Closed adj (records (plan hd Q ε h) p c) B ∧ Cluster.Linked adj B)
    {l : DartLabel} {u : Fin (k+1) → CanonPart d x.t}
include hG

theorem raw_active (hu : u ∈ X₀ k l) (i : Fin (k+1)) :
    u i ∈ D ∧ matCode (u i) ∈ T₀ ∧ (matCode (u i)).1.pos = (node (u i)).1 ∧
      ∃! e, MatrixEnd (u i) e := by
  obtain ⟨huD,hm⟩ := active_row hd Q ε h p x w η M G D K₀ hG hu i
  obtain ⟨e,he⟩ := hm.exists
  obtain ⟨_,hs,_⟩ := dartCycles_matrix hd Q ε h p x w G D K₀ hG (mem_filter.mp hu).1
  obtain ⟨B,hB,hB'⟩ := hs.block
  obtain ⟨c,hc,ho,hsub,_⟩ := hG B hB
  have hv := hsub.1 (hB' i)
  have hpos : e.1.pos = (node (u i)).1 := by
    obtain ⟨I,hI,hi⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [← hi] at he ⊢
    exact (hc.terminal_shape ho hI he.1).1
  refine ⟨huD,mem_filter.mpr ⟨mem_image_of_mem _ huD,?_⟩,?_,hm⟩
  · rw [matCode_eq hm he]
    refine ⟨he.2,(u i).core.recd.base.tslot,?_⟩
    change unw e ∈ D4.atSlot L₀ x w e.1.pos e.1.pos none _
    rw [hpos]
    exact hc.unw_atSlot ho hv he.1
  · rw [matCode_eq hm he]
    exact hpos

theorem raw_restore (hu : u ∈ X₀ k l) (i : Fin (k+1)) :
    Terminal (u i).core.recd
      (matRestore (matCode (u (step 0 i))).1.pos (matCode (u i))) := by
  obtain ⟨_,hs,_⟩ := dartCycles_matrix hd Q ε h p x w G D K₀ hG (mem_filter.mp hu).1
  obtain ⟨B,hB,hB'⟩ := hs.block
  obtain ⟨c,hc,ho,hsub,_⟩ := hG B hB
  obtain ⟨_,_,_,hi⟩ := raw_active hd Q ε h p x w η M G D hG hu i
  obtain ⟨_,_,hj,hy⟩ := raw_active hd Q ε h p x w η M G D hG hu (step 0 i)
  obtain ⟨e,he⟩ := hi.exists
  obtain ⟨f,hf⟩ := hy.exists
  have hw := hc.wire_menu ho (hsub.1 (hB' i)) (hsub.1 (hB' (step 0 i))) (hs.edge i) he.1 hf.1
  rw [wireMenu,if_pos (show (unw e).1.ch = .mat from he.2),mem_singleton] at hw
  rw [hj,matCode_eq hi he]
  exact (congrArg (Terminal (u i).core.recd) hw).mp he.1

theorem raw_long (hw : x.P.live w) (hu : u ∈ X₀ k l) (i : Fin (k+1)) :
    ∃ r ∈ range (Fintype.card x.V), ∃ b ∈ inKeys x w r (inPort x (matCode (u i))),
      b ∈ keys x w r ∧ matWide x false b (matCode (u i)) := by
  obtain ⟨_,_,_,hm⟩ := raw_active hd Q ε h p x w η M G D hG hu i
  obtain ⟨e,he⟩ := hm.exists
  rw [matCode_eq hm he]
  obtain ⟨_,hs,_⟩ := dartCycles_matrix hd Q ε h p x w G D K₀ hG (mem_filter.mp hu).1
  obtain ⟨B,hB,hB'⟩ := hs.block
  obtain ⟨c,hc,ho,hsub,_⟩ := hG B hB
  have hn := major_active hd Q ε h p x w η M ((mem_filter.mp hu).2 i) he.1.1
  obtain ⟨I,hI,hi⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub.1 (hB' i)))
  rw [← hi] at hn he
  have hcap := hc.leg_cap hd η (le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd))
    ho hI he.1.1 he.2 (D4.testLeg e.1) (Or.inr rfl) hn
  obtain ⟨wd,name,s,e₀,h₀,hsame⟩ := hc.row_shape hI he.1.1 he.1.2
  obtain ⟨r,hr,A,hk,hp⟩ := ReqMatPorts.path_key
    (ReqMatPorts.slot_path hw hcap.1 h₀ hsame he.2 false) hcap.1 hcap.2
  obtain ⟨hr',hk'⟩ := mat_key hk
  refine ⟨r,hr',⟨e.1.pos,A⟩,hk,hk',⟨rfl,hp⟩,?_⟩
  have hl : A.length = r + 1 := (key_spec hk').2.2
  change (D4.testLeg e.1).length ≤ A.length + 1
  simp only [mem_insert,mem_singleton,ReqMatPorts.leg,Bool.false_eq_true,if_false] at hr
  omega

theorem raw_arcs (hw : x.P.live w) (hu : u ∈ X₀ k l) (i : Fin (k+1)) :
    let y := matCode (u i)
    let z := matCode (u (step 0 i))
    inPort x y = outPort x z ∧
    ∃ r ∈ range (Fintype.card x.V), ∃ b ∈ inKeys x w r (inPort x y),
      b ∈ keys x w r ∧ matWide x true b z := by
  obtain ⟨z,r,hr,s,_,a,b,hp⟩ :=
    active_contact hd Q ε h p x w η M G D K₀ hw hG hu i
  have hm (i) := (raw_active hd Q ε h p x w η M G D hG hu i).2.2.2
  have hw' := mat_main (hm _) hp.rows.1
  obtain ⟨ha,_,ha',_,_,f,e,hf,he,_,hz,hz',_⟩ := hp
  dsimp only
  rw [matCode_eq (hm i) hf,matCode_eq (hm _) he]
  rw [matCode_eq (hm _) he] at hw'
  exact ⟨hz.trans hz'.symm,r,hr,a,show a ∈ inKeys x w r (inPort x f) by rw [hz]; exact ha',ha,hw'⟩

theorem raw_after (hw : x.P.live w) (l : DartLabel) (i : Fin (k+1)) (t : D4.Inc d) :
    (∀ y ∈ G6.after ((X₀ k l).image matVector) i (step 0 i) t,
      ∃ r ∈ range (Fintype.card x.V), ∃ b ∈ inKeys x w r (inPort x t),
        b ∈ keys x w r ∧ y ∈ T₀ ∧ matWide x true b y) ∧
    (∀ y ∈ G6.after ((X₀ k l).image matVector) (step 0 i) i t,
      ∃ r ∈ range (Fintype.card x.V), ∃ b ∈ inKeys x w r (outPort x t),
        b ∈ keys x w r ∧ y ∈ T₀ ∧ matWide x false b y) := by
  constructor
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨hz,rfl⟩ := mem_filter.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨r,hr,a,ha,hk,hp⟩ := (raw_arcs hd Q ε h p x w η M G D hG hw hu i).2
    exact ⟨r,hr,a,ha,hk,(raw_active hd Q ε h p x w η M G D hG hu _).2.1,hp⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨hz,rfl⟩ := mem_filter.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨r,hr,a,ha,hk,hp⟩ := raw_long hd Q ε h p x w η M G D hG hw hu i
    rw [(raw_arcs hd Q ε h p x w η M G D hG hw hu i).1] at ha
    exact ⟨r,hr,a,ha,hk,(raw_active hd Q ε h p x w η M G D hG hu i).2.1,hp⟩

theorem raw_project (hm : ∀ i, 0 < M i) (hq : 1 ≤ q) (v : D4.Inc d → ℝ)
    (hv : ∀ e ∈ T₀, ∀ j,
      (∑ u ∈ D.filter (fun u => Terminal u.core.recd (matRestore j e)), V₀ u) ≤ v e)
    {S : Finset (Fin (k+1) → CanonPart d x.t)} (hs : S ⊆ X₀ k l) :
    (∑ u ∈ S, ∏ i, V₀ (u i)) ≤ ∑ y ∈ S.image matVector, ∏ i, v (y i) := by
  have hn := dartWeight_nonneg hd Q ε h p x w η M q a hm hq
  refine (ArrowForest.project_sum S matVector (fun u => ∏ i, V₀ (u i)) (fun _ => 1) (fun _ _ => V₀)
    (fun y i => v (y i)) (fun _ _ => zero_le_one) (fun _ _ _ _ _ => hn _)
    (fun _ _ => by simp) ?_).trans_eq (by simp)
  intro y hy i
  have he : y i ∈ T₀ := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact (raw_active hd Q ε h p x w η M G D hG (hs hu) i).2.1
  refine le_trans ?_ (hv _ he (y (step 0 i)).1.pos)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hn _)
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨hS,rfl⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨(raw_active hd Q ε h p x w η M G D hG (hs hS) i).1,
    raw_restore hd Q ε h p x w η M G D hG (hs hS) i⟩

end Contact
end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
