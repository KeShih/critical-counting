import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Length
import CritFPTAS.SCArmsN_geo_cnt
import CritFPTAS.CA1V2_P16K_P2_cx_Series
import CritFPTAS.CA1V2_P16K_P2_cx_Group
import CritFPTAS.CA1V2_P16K_P2_cx_Visible
import CritFPTAS.CA1V2_P16_alt_agyR2_Demand
import CritFPTAS.CA1V2_P7K_S1_1dG9_Land
import CritFPTAS.CA1V2_P7K_S1_1b_Geo
import CritFPTAS.GeomG2N_col
import CritFPTAS.CA1V2_P7K_S1_1d_Cut
import CritFPTAS.CA1V2_P7K_S1_Bridge
import CritFPTAS.CA1V2_P7_Phases
import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds

/-!
# P16K, piece P2. Localizing a dart to a matrix arm

The fixed sample is retained throughout. A matrix row has a receiver on a
second padded interval. Its output dart is incident to the end of a simple
arm. We use the strong column estimate for these arms with the actual
length of the main leg and the past cap of its issuing position.

The short-horizon theorem is unconditional. For arbitrary horizons the
remaining estimate is `P2cx.Signed`. This sums the coefficients with
the same grades and supports before taking absolute values. The arm
estimate `P2cx.AtRadius` suffices, as does the original coarser K6 bound
via `P2cx.radius_of_byDegree`.

Conversely, `p2_forces_slices` bounds the leading coefficients on all
nonempty footprints together. The obstruction in `not_p2_of_slowLevels`
is conditional on a family of slowly decaying signed coefficients.
The companion `Visible` module gives a weaker sufficient hypothesis for
the original parent theorem.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy.W2 Classical

set_option maxHeartbeats 240000
set_option maxRecDepth 1600

namespace P2cx

variable {d m : ℕ}

/-! ## Matrix rows in optional components -/

section Parts

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)}

lemma row_of_dart {q : D8.Dart x} (hq : q ∈ altAgy.matDarts x c) :
    ∃ i : Fin c.length, ∃ e ∈ D4.rows (D4.placed c i),
      e.1.ch = .mat ∧ D4.undart x (e.1.matIO.getD (0,0)).1 = q := by
  rw [altAgy.matDarts, altAgy.matrixRows_eq_flatMap, List.mem_toFinset] at hq
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hq
  split at he
  · rename_i hch
    obtain ⟨I, hI, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hI
    exact ⟨i, e, he', hch, Option.some.inj he⟩
  · cases he

lemma nonwall {I : Part d x.t} (ho : altAgy.isOpt L p x c) (hi : I ∈ c) :
    I.recd.base.tkind ≠ .wall := by
  rw [(ho I hi).1]
  decide

/-- A matrix row cannot point back into its own part. -/
lemma receiver (hv : D4.valid L x w c) {i : Fin c.length} {e : D4.Inc d}
    (he : e ∈ D4.rows (D4.placed c i)) (hch : e.1.ch = .mat) :
    ∃ j : Fin c.length, i ≠ j ∧ e.1.tgt = some (D4.placed c j).base.tmark := by
  have hwf : WF4 L.block x.t (D4.placed c i) := (hv.1 _ (List.get_mem c i)).1
  have hc := hwf.2.2.2.2.2.2.2.2.1 e he
  have hout := hc.2.1.mpr hch
  have hr := hc.2.2.2.2.2.1 (by rw [hout]; decide) (by rw [hout]; decide)
  obtain ⟨rid, hrid⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨j, -, -, hj⟩ := hv.2.2.2.2.2.2.2.2.2.2.2.1 i (mem_univ _) e he rid hrid
  refine ⟨j, ?_, hj⟩
  rintro rfl
  have hh := (hv.2.1 i (mem_univ _) e he hj).1
  rw [hout] at hh
  cases hh

lemma bounds (hg : 1 ≤ L.block.g) (hv : D4.valid L x w c)
    (ho : altAgy.isOpt L p x c) (i : Fin c.length) :
    L.block.g < (D4.placed c i).base.first ∧
    (D4.placed c i).base.first ≤ (D4.placed c i).base.last ∧
    (D4.placed c i).base.last + L.block.g < x.t := by
  obtain ⟨hwf, hob⟩ := hv.1 _ (List.get_mem c i)
  have hn := nonwall ho (List.get_mem c i)
  have hf : 1 ≤ (D4.placed c i).base.first := hwf.2.1.resolve_right hn
  have hl : (D4.placed c i).base.first ≤ (D4.placed c i).base.last := hwf.2.2.1
  have ht : (D4.placed c i).base.last ≤ x.t := hwf.last_le hg
  have hp := hob.2
  rw [if_neg hn] at hp
  have sep (j : ℕ) (hj : j ∈ permanents x.P w) :=
    gap_of_pad_disjoint (g := L.block.g) (f₁ := j) (l₁ := j) hg le_rfl hl hf
      (Disjoint.mono_left (show padIv L.block.g j j ⊆ obsOf L.block.g (permanents x.P w)
        from subset_biUnion_of_mem (fun j => padIv L.block.g j j) hj) hp.symm)
  have h0 := sep 0 (by simp [permanents, piBare, permBare, PermOf])
  have h1 := sep x.t (by simp [permanents, piBare, permBare, PermOf])
  exact ⟨by omega, hl, by omega⟩

lemma horizon (hg : 1 ≤ L.block.g) (hv : D4.valid L x w c)
    (ho : altAgy.isOpt L p x c) {q : D8.Dart x} (hq : q ∈ altAgy.matDarts x c) :
    3 * (L.block.g + 1) ≤ x.t := by
  obtain ⟨i, e, he, hch, -⟩ := row_of_dart hq
  obtain ⟨j, hij, -⟩ := receiver hv he hch
  obtain ⟨hia, hib, hic⟩ := bounds hg hv ho i
  obtain ⟨hja, hjb, hjc⟩ := bounds hg hv ho j
  have hsep := gap_of_pad_disjoint hg hib hjb (by omega)
    (hv.2.2.1 i (mem_univ _) j (mem_univ _) hij)
  omega

end Parts

section Optional
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)

lemma placed_valid (γ : Γ) :
    γ.1.1.2 ∈ D4.decorate L₀ p x w (γ.1.1.2.map Part.hist) ∧ D4.valid L₀ x w γ.1.1.2 :=
  ((P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2).2.resolve_left γ.2.2.1

lemma horizon_of_dart (γ : Γ) {q : D8.Dart x} (hq : q ∈ optQ hd Q ε h p x w γ) :
    3 * ((L₀).block.g + 1) ≤ x.t :=
  horizon (le_trans (by decide : 1 ≤ 6) (le_max_left _ _))
    (placed_valid hd Q ε h p x w γ).2 γ.2.1 hq

/-- The full envelope for all data with too little space for a matrix arrow. -/
theorem short_horizon (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (ht : x.t < 3 * ((L₀).block.g + 1))
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ)
    (θ : Fin x.t → Fin m) (δ : ℝ) (E : Finset (D8.Dart x)) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
      (optAvoid hd Q ε h p x w η a u z v θ E) δ ≤ 2 ^ E.card := by
  apply cost_optAvoid_le hd Q ε h p x w η a u z v θ hx hw
  intro q
  rw [sum_eq_zero]
  · exact zero_le_one
  · intro γ hγ
    exact (ht.not_ge (horizon_of_dart hd Q ε h p x w γ (mem_filter.mp hγ).2)).elim

end Optional

/-! ## A concrete arm for each output dart -/

open P7K

section Roots

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)}

lemma matrix_label (hc : c ∈ D4.decorate L p x w (c.map Part.hist))
    {I : Part d x.t} (hi : I ∈ c) {e : D4.Inc d} (he : e ∈ D4.rows I.recd)
    (hch : e.1.ch = .mat) :
    ∃ s : Fin d, e.1.slot = some s.val ∧ ∃ A ∈ D4.arms x w e.1.pos s false,
      D4.mainLeg e.1 = A.map ConcreteC.vEnc ∧
      D4.undart x (e.1.matIO.getD (0,0)).1 ∈
        SC.Cover.incTags x.P.GS (A.getLast?.getD x.P.root) := by
  obtain ⟨fs, wired, hf, hw, -, hc'⟩ := S1.mem_decorate.mp hc
  rw [hc'] at hi
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hi
  obtain ⟨F, hF, hg⟩ := S3w.forall₂_mem hw hG
  obtain ⟨_, -, hfr⟩ := S3w.forall₂_mem hf hF
  change e ∈ D4.rows G.recd at he
  obtain ⟨qs, hqs, rfl⟩ := S3w.wire_rows hg
  change e ∈ D4.rows (D4.project F.recd.base qs) at he
  rw [S3w.rows_project] at he
  obtain ⟨e₀, he₀, ha⟩ := S3w.forall₂_mem hqs he
  have hs := S3w.arrows_same ha
  have hm := hs.ch.symm.trans hch
  rcases S1.Geo.frame_row_shape x w hfr he₀ with hstop | ⟨wd, nm, s, hslot, -⟩
  · rw [hm] at hstop
    cases hstop.1
  have hspec := S1.G9.atSlot_spec hslot (by simp [D4.short, hm])
  obtain ⟨a, b, hab, htag, -⟩ := hspec.2.2.2 hm
  rcases (S1.D1.atSlot_legs hslot).2.2.2 with hfore | ⟨A, hA, hlegs⟩
  · rw [hm] at hfore
    cases hfore.1
  have hmain : D4.mainLeg e₀.1 = A.map ConcreteC.vEnc := by
    rcases hlegs with ⟨-, h1⟩ | ⟨-, h1 | ⟨_, -, h1, -⟩⟩ <;> rw [D4.mainLeg, h1] <;> rfl
  rw [hs.pos, hs.matIO, hab]
  refine ⟨s, hs.slot.trans (S1.D1.atSlot_legs hslot).1, A, hA, by rw [D4.mainLeg, hs.legs]; exact hmain, ?_⟩
  obtain ⟨y, rest, -, hEq, -⟩ := S1.C1c.arms_spec x w hA
  have hne : A ≠ [] := by rw [hEq]; simp
  rw [hspec.2.1, hmain, List.getLast?_map, List.getLast?_eq_some_getLast hne,
    Option.map_some, Option.getD_some, ConcreteC.vDec_vEnc] at htag
  rw [List.getLast?_eq_some_getLast hne]
  exact htag

abbrev backbone (x : Instc d) (w : Word d x.t) :=
  GeomG2.N.bbFGeom x.P.GS x.t (D6.vertex x w)

lemma isArm_bare (hw : (x.P.bareRun w).isSome) {i : ℕ} (hi : i ≤ x.t) {s : Fin d} {A : List x.V}
    (hA : A ∈ D4.arms x w i s false) : SC.Hrel.IsArm (backbone x w) i A := by
  obtain ⟨y, rest, hroot, heq, hnd⟩ := S1.C1c.arms_spec x w hA
  refine ⟨by rw [heq]; rfl, hnd, ?_, ?_⟩
  · unfold D4.arms at hA
    rw [hroot] at hA
    have ha := P7.altAgy.slotRoot_adj_bare x w hw hi hroot
    exact S1.G9.routes_chain x false _ [D6.vertex x w i] y (List.isChain_pair.mpr ha) A hA
  · intro hpos
    have hs := S1.Geo.slotRoot_slots x w hroot
    rw [if_neg (by omega : i ≠ 0)] at hs
    have hn := (x.P.slot_adj _ _ _ _ hs).2
    rw [heq]
    intro he
    exact hn he.symm

lemma isArm (hw : x.P.live w) {i : ℕ} (hi : i ≤ x.t) {s : Fin d} {A : List x.V}
    (hA : A ∈ D4.arms x w i s false) : SC.Hrel.IsArm (backbone x w) i A := by
  exact isArm_bare ((SC.KID.bare_path_simple x.P w).1 hw) hi hA

/-- An incidence of a matrix label with the specified output, pivot and main leg.
There is no choice of an ordering on placements or on connected components. -/
def Carries (x : Instc d) (q : D8.Dart x) (i : ℕ) (A : List x.V)
    (c : List (Part d x.t)) : Prop :=
  ∃ I ∈ c, ∃ e ∈ D4.rows I.recd, e.1.ch = .mat ∧
    D4.undart x (e.1.matIO.getD (0,0)).1 = q ∧ e.1.pos = i ∧
    D4.mainLeg e.1 = A.map ConcreteC.vEnc

end Roots


section Cover

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)

/-- The actual output occurrence gives a pivot, a length, a simple arm and
one of the two ends of the dart. This also excludes nonedges. -/
lemma dart_arm (hx : OK (L₀).K ε p x) (hw : x.P.live w) (γ : Γ)
    {q : D8.Dart x} (hq : q ∈ optQ hd Q ε h p x w γ) :
    x.P.GS.Adj q.1 q.2 ∧ ∃ y ∈ ({q.1, q.2} : Finset x.V),
      ∃ r ∈ range (Fintype.card x.V), ∃ i ∈ range (x.t + 1),
        ∃ A ∈ SCGeom.armsTo (backbone x w) i r y, Carries x q i A γ.1.1.2 := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨hc, hv⟩ := placed_valid hd Q ε h p x w γ
  obtain ⟨k, e, he, hch, hout⟩ := row_of_dart hq
  have hk := List.get_mem γ.1.1.2 k
  obtain ⟨s, -, A, hA, hmain, htag⟩ := matrix_label hc hk he hch
  rw [hout] at htag
  obtain ⟨-, hadj, hlast⟩ := mem_filter.mp htag
  have hpad := (inPad_of_placed hx.1 hg (idx := γ.1.1.1) (c := γ.1.1.2)
    (w := w) γ.1.2 hk).pos_sub _ (List.of_mem_zip he).1
  have hi : e.1.pos ∈ range (x.t + 1) :=
    (suppOK4_iff_of_ne_wall (nonwall γ.2.1 hk)).mp (hv.1 _ hk).1.2.2.2.2.2.2.2.1
      (mem_union_left _ (mem_union_left _ hpad))
  have harm := isArm hw (Nat.le_of_lt_succ (mem_range.mp hi)) hA
  have hlen : 1 ≤ A.length := List.length_pos_iff.mpr (by
    intro hnil
    have := harm.1
    rw [hnil] at this
    cases this)
  have hmax := List.Nodup.length_le_card harm.2.1
  refine ⟨hadj, A.getLast?.getD x.P.root, ?_, A.length - 1, mem_range.mpr (by omega),
    e.1.pos, hi, A, (SCGeom.mem_armsTo _).mpr ⟨harm, by omega, ?_⟩,
    _, hk, e, he, hch, hout, rfl, hmain⟩
  · simp only [mem_insert, mem_singleton]
    exact hlast.imp Eq.symm Eq.symm
  · rw [List.getLast?_eq_some_getLast (List.length_pos_iff.mp hlen)]
    rfl

end Cover


/-! ## The column budget

For each length the two classes receive the same total budget. The cap
class can afford exponential growth relative to the arm mass, since (G1)
decays at twice the rate of the geometric series. The complementary class
uses (N6) at zero depth.
-/

open SCGeom
open ConcreteCA1.L (CmT)

def ratio (d : ℕ) : ℝ := Real.exp (-(gammaG1 CmT * Real.log d / 2))

lemma ratio_pos (d : ℕ) : 0 < ratio d := Real.exp_pos _

lemma ratio_lt (hd : 2 ≤ d) : ratio d < 1 := by
  have hg := (gammaG1_pos_le (show 1 ≤ CmT by decide)).1
  have hl : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

def columnMax (d r : ℕ) (capped : Bool) : ℝ :=
  let C := ((d : ℝ) + 1) / d
  if capped then CG1 d 1 C * dneg (Real.log d) (gammaG1 CmT * r) else C

lemma columnMax_pos (hd : 2 ≤ d) (r : ℕ) (b : Bool) : 0 < columnMax d r b := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  cases b <;> simp only [columnMax, CG1, Bool.false_eq_true, ↓reduceIte] <;> positivity

def allowance (d r : ℕ) (b : Bool) : ℝ :=
  ((1 - ratio d) * ratio d ^ r / (4 * columnMax d r b)) * ((d : ℝ)⁻¹) ^ r

section Columns

variable (x : Instc d) (w : Word d x.t)

def pivots (r : ℕ) (b : Bool) : Finset ℕ :=
  let J := Jcap (backbone x w) CmT 1 r
  if b then J else range (x.t + 1) \ J

lemma pivots_union (r : ℕ) :
    pivots x w r true ∪ pivots x w r false = range (x.t + 1) := by
  have hsub : Jcap (backbone x w) CmT 1 r ⊆ range (x.t + 1) := filter_subset _ _
  simp only [pivots, Bool.false_eq_true, ↓reduceIte]
  exact union_sdiff_of_subset hsub

lemma n6_bare (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) :
    LVN6 (backbone x w) d (((d : ℝ) + 1) / d) := by
  have hb := hw
  obtain ⟨hbb, _⟩ := ConcreteD.N.bb_backbone_proof x.P w hb
  have he : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hb
  have hbb' : SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t := by rw [he]; exact hbb
  refine GeomG37.LVN6_of_isBackbone (backbone x w) ?_ hbb' (SCLevels.lv_n6 hd)
  intro u
  refine le_trans (le_of_eq ?_) (x.P.GS_degree_le u)
  exact congrArg (fun ft => @SimpleGraph.degree x.V x.P.GS u ft) (Subsingleton.elim _ _)

lemma n6 (hd : 2 ≤ d) (hw : x.P.live w) :
    LVN6 (backbone x w) d (((d : ℝ) + 1) / d) := by
  exact n6_bare x w hd ((SC.KID.bare_path_simple x.P w).1 hw)

lemma column_bare (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) (r : ℕ) (y : x.V) (b : Bool) :
    ∑ i ∈ pivots x w r b, armT (backbone x w) d i r y ≤ columnMax d r b := by
  have hn := n6_bare x w hd hw
  cases b with
  | true =>
    exact g1_col hd (by decide : 1 ≤ CmT) 1 (by positivity : 0 ≤ ((d:ℝ)+1)/d)
      (backbone x w) hn r y
  | false =>
    have hb (i) (hi : i ∈ pivots x w r false) :
        i ≤ (backbone x w).N ∧ ((2 * 0 + 1 : ℕ) : ℕ∞) ≤
          Geo3.aMinus (backbone x w).G (backbone x w).v i := by
      have hi' : i ∈ range (x.t + 1) := (mem_sdiff.mp hi).1
      refine ⟨Nat.le_of_lt_succ (mem_range.mp hi'), ?_⟩
      have hm : i ∈ Jcap (backbone x w) CmT 0 0 := mem_filter.mpr ⟨hi', by simp⟩
      simpa [hG1] using g1_cap_arith _ (by decide : 1 ≤ CmT) hm
    simpa [columnMax] using hn _ 0 r (Nat.zero_le _) hb y

lemma column (hd : 2 ≤ d) (hw : x.P.live w) (r : ℕ) (y : x.V) (b : Bool) :
    ∑ i ∈ pivots x w r b, armT (backbone x w) d i r y ≤ columnMax d r b := by
  exact column_bare x w hd ((SC.KID.bare_path_simple x.P w).1 hw) r y b

lemma sum_allowance_bare (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) (r : ℕ) (y : x.V) (b : Bool) :
    ∑ i ∈ pivots x w r b, ∑ _A ∈ armsTo (backbone x w) i r y, allowance d r b ≤
      (1 - ratio d) * ratio d ^ r / 4 := by
  let k := (1 - ratio d) * ratio d ^ r / (4 * columnMax d r b)
  have hC := columnMax_pos hd r b
  have hb := ratio_pos d
  have hr := sub_pos.mpr (ratio_lt hd)
  have hk : 0 ≤ k := by unfold k; positivity
  calc
    _ = k * ∑ i ∈ pivots x w r b, armT (backbone x w) d i r y := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const, nsmul_eq_mul]
      unfold k allowance armT
      ring
    _ ≤ k * columnMax d r b := mul_le_mul_of_nonneg_left (column_bare x w hd hw r y b) hk
    _ = _ := by unfold k; field_simp


lemma sum_allowance (hd : 2 ≤ d) (hw : x.P.live w) (r : ℕ) (y : x.V) (b : Bool) :
    ∑ i ∈ pivots x w r b, ∑ _A ∈ armsTo (backbone x w) i r y, allowance d r b ≤
      (1 - ratio d) * ratio d ^ r / 4 := by
  exact sum_allowance_bare x w hd ((SC.KID.bare_path_simple x.P w).1 hw) r y b
end Columns

/-! ## Summing a family of pinned estimates -/

abbrev Pin (x : Instc d) := Σ _y : x.V, Σ _r : ℕ, Σ _b : Bool, Σ _i : ℕ, List x.V

def pins (x : Instc d) (w : Word d x.t) (q : D8.Dart x) : Finset (Pin x) :=
  ({q.1, q.2} : Finset x.V).sigma fun y =>
    (range (Fintype.card x.V)).sigma fun r =>
      (univ : Finset Bool).sigma fun b =>
        (pivots x w r b).sigma fun i => armsTo (backbone x w) i r y

def price (x : Instc d) (t : Pin x) := allowance d t.2.1 t.2.2.1

lemma all_prices_bare (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (q : D8.Dart x) : ∑ t ∈ pins x w q, price x t ≤ 1 := by
  have hside (y : x.V) :
      (∑ r ∈ range (Fintype.card x.V), ∑ b : Bool,
        ∑ i ∈ pivots x w r b, ∑ _A ∈ armsTo (backbone x w) i r y,
          allowance d r b) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ r ∈ range (Fintype.card x.V), (1 - ratio d) * ratio d ^ r / 2 := by
        refine sum_le_sum fun r _ => ?_
        rw [Fintype.sum_bool]
        linarith only [sum_allowance_bare x w hd hw r y true, sum_allowance_bare x w hd hw r y false]
      _ ≤ _ := by
        rw [← sum_div, ← mul_sum, mul_comm, geom_sum_mul_neg]
        linarith only [pow_nonneg (ratio_pos d).le (Fintype.card x.V)]
  simp only [pins, price, sum_sigma]
  refine (sum_le_sum (s := ({q.1, q.2} : Finset x.V)) (fun y _ => hside y)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : ({q.1, q.2} : Finset x.V).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have hc' : ((({q.1, q.2} : Finset x.V).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hc
  linarith

lemma all_prices (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (hw : x.P.live w)
    (q : D8.Dart x) : ∑ t ∈ pins x w q, price x t ≤ 1 := by
  exact all_prices_bare hd x w ((SC.KID.bare_path_simple x.P w).1 hw) q

section Load

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)

def through (q : D8.Dart x) (i : ℕ) (A : List x.V) : Finset Γ :=
  univ.filter fun γ => Carries x q i A γ.1.1.2

/-- The covering argument permits repeated incidences in a component. -/
theorem charge (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (μ : Γ → ℝ) (hμ : ∀ γ, 0 ≤ μ γ) (q : D8.Dart x)
    (H : x.P.GS.Adj q.1 q.2 → ∀ y ∈ ({q.1, q.2} : Finset x.V),
      ∀ r ∈ range (Fintype.card x.V), ∀ b : Bool, ∀ i ∈ pivots x w r b,
        ∀ A ∈ armsTo (backbone x w) i r y,
          ∑ γ ∈ through hd Q ε h p x w q i A, μ γ ≤ allowance d r b) :
    ∑ γ ∈ univ.filter (fun γ => q ∈ optQ hd Q ε h p x w γ), μ γ ≤ 1 := by
  by_cases ha : x.P.GS.Adj q.1 q.2
  · let S : Pin x → Finset Γ := fun t => through hd Q ε h p x w q t.2.2.2.1 t.2.2.2.2
    have hsub : univ.filter (fun γ => q ∈ optQ hd Q ε h p x w γ) ⊆
        (pins x w q).biUnion S := by
      intro γ hγ
      obtain ⟨-, y, hy, r, hr, i, hi, A, hA, hc⟩ :=
        dart_arm hd Q ε h p x w hx hw γ (mem_filter.mp hγ).2
      obtain ⟨b, hb⟩ : ∃ b, i ∈ pivots x w r b := by
        rw [← pivots_union x w r] at hi
        exact (mem_union.mp hi).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
      refine mem_biUnion.mpr ⟨⟨y,r,b,i,A⟩, ?_, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
      exact mem_sigma.mpr ⟨hy, mem_sigma.mpr ⟨hr, mem_sigma.mpr
        ⟨mem_univ _, mem_sigma.mpr ⟨hb, hA⟩⟩⟩⟩
    calc
      _ ≤ ∑ γ ∈ (pins x w q).biUnion S, μ γ :=
        sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ => hμ γ
      _ ≤ ∑ t ∈ pins x w q, ∑ γ ∈ S t, μ γ := SCArms.N.geo_cnt_sum_biUnion_le _ S μ hμ
      _ ≤ ∑ t ∈ pins x w q, price x t := by
        refine sum_le_sum fun t ht => ?_
        rcases t with ⟨y,r,b,i,A⟩
        simp only [pins, mem_sigma] at ht
        exact H ha y ht.1 r ht.2.1 b i ht.2.2.2.1 A ht.2.2.2.2
      _ ≤ _ := all_prices hd x w hw q
  · rw [sum_eq_zero]
    · exact zero_le_one
    · intro γ hγ
      exact (ha (dart_arm hd Q ε h p x w hx hw γ (mem_filter.mp hγ).2).1).elim

end Load


/-! ## The past cap of a nonzero summand

Below the U2 threshold, every surviving probe uses depth at most the
past cap. At or above the threshold the trajectory estimate already
suffices. This argument uses the main leg only and allows a remote test.
-/

open private P25.altAgy.RowsZ4Bounds.legEdges_nodup_of_nodup
  P25.altAgy.RowsZ4Bounds.legEdges_length
  P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount
  from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds

section Cap

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {e : D4.Inc d} {I : Part d x.t}

lemma leg_le_threshold (hM : 1 ≤ L.M) (hv : D4.valid L x w c)
    (hi : I ∈ c) (he : e ∈ D4.rows I.recd)
    {A : List x.V} (hA : A.Nodup) (hmain : D4.mainLeg e.1 = A.map ConcreteC.vEnc) :
    (D4.mainLeg e.1).length - 2 ≤ D4.lowRange L e.1 := by
  have ht := (hv.1 I hi).1.2.2.2.1 e.1 (List.of_mem_zip he).1
  have htraj : (D4.mainLeg e.1).length - 2 ≤ e.1.traj := by
    rw [ht]
    by_cases hem : D4.mainLeg e.1 = []
    · simp [hem]
    have hmem : D4.mainLeg e.1 ∈ e.1.legs := by
      unfold D4.mainLeg at hem ⊢
      cases hs : e.1.legs with
      | nil => simp [hs] at hem
      | cons => simp
    have hnd : (D4.mainLeg e.1).Nodup := by
      rw [hmain]
      exact hA.map (fun _ _ h => S1.Geo.vEnc_inj x h)
    have hle := P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount hmem
    rw [List.toFinset_card_of_nodup
      (P25.altAgy.RowsZ4Bounds.legEdges_nodup_of_nodup hnd),
      P25.altAgy.RowsZ4Bounds.legEdges_length] at hle
    omega
  unfold D4.lowRange SCStops.Ng
  let N := 1 + SCStops.gOf 3 (e.1.traj + (e.1.alt.map Prod.fst).getD 0)
  have hn : e.1.traj ≤ N := by unfold N SCStops.gOf; omega
  exact htraj.trans (hn.trans ((Nat.le_mul_of_pos_left N hM).trans (Nat.le_add_right _ _)))

/-- A zero-depth test at a given tree height, before the U2 split. -/
lemma depth_zero (η : D6.Sample L p x) (J : IRec2 d) (r : RowD) (hch : r.ch = .mat) (eAux : RowX d)
    (idx : D6.Index d x.t) (n : ℕ) (hn : n < (D4.mainLeg r).length - 2) :
    altAgy.unitAtDepth L p x w η J r idx n none = 0 := by
  have ht : (D8.T0D (D8.slot x w idx n)).mx ≤ 1 + n :=
    P7.tree_height x ⟨w, J, ({r with rho := n}, eAux), idx⟩
  simp only [altAgy.unitAtDepth, hch]
  refine sum_eq_zero fun z hz => if_neg ?_
  intro ha
  have hl := altAgyR2.arm_length_eq x (D8.slot x w idx n) ha
  have hm : z.length < (D8.T0D (D8.slot x w idx n)).mx := S1.D1.length_lt_mx hz
  omega

lemma u2_zero (A : ℕ → ℂ) (ρ S ℓ N R : ℕ) (hρ : ρ < N) (hS : S < N)
    (ha : A ρ = 0) (hb : A S = 0) (c : CTerm) :
    let k := SC.KID.RowSplitKind.u2 A ρ S ℓ N R
    (match c with
     | .u2hi j => if N ≤ j ∧ j < R then k.termVal 0 c else 0
     | _ => k.termVal 0 c) = 0 := by
  cases c <;> simp [SC.KID.RowSplitKind.termVal, hρ, hS, ha, hb, not_le.mpr hρ]

lemma before_cap (η : D6.Sample L p x) (J : IRec2 d) (r : RowD) (hch : r.ch = .mat) (eAux : RowX d)
    (idx : D6.Index d x.t) (hp : (D6.actual x w L (D6.observed x L p η).status).F.pos idx = r.pos)
    (ht : (D4.mainLeg r).length - 2 ≤ D4.lowRange L r)
    (hne : altAgy.unitBefore L p x w η J r idx ≠ 0) :
    (((D4.mainLeg r).length - 2 : ℕ) : ℕ∞) ≤
      Geo3.capHi x.P.GS (D6.vertex x w) L.Cm r.pos := by
  by_contra! hlt
  let rp := D6.actual x w L (D6.observed x L p η).status
  let H := Geo3.capHi x.P.GS (D6.vertex x w) L.Cm r.pos
  let S := (min (rp.F.R idx : ℕ∞) H).toNat
  let ρ := D6.cap x w L rp idx
  have hρ : (ρ : ℕ∞) ≤ H := by
    unfold ρ D6.cap Geo3.rhoN4 Probe3LEVELS.rhoCap
    change rp.F.pos idx = r.pos at hp
    rw [hp]
    exact (ENat.natCast_toNat_le_self _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hS : (S : ℕ∞) ≤ H :=
    (ENat.natCast_toNat_le_self _).trans (min_le_right _ _)
  have h₁ : ρ < (D4.mainLeg r).length - 2 := by exact_mod_cast hρ.trans_lt hlt
  have h₂ : S < (D4.mainLeg r).length - 2 := by exact_mod_cast hS.trans_lt hlt
  have hz := depth_zero (w := w) η J r hch eAux idx ρ h₁
  have hs := depth_zero (w := w) η J r hch eAux idx S h₂
  apply hne
  simp only [altAgy.unitBefore, hch]
  split
  · split
    · exact hz
    · rfl
  · let g := SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)
    let y := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
    let ℓ := D8.first L p x w y idx g (rp.F.R idx) (g + L.block.Dc)
    exact u2_zero (fun n => altAgy.unitAtDepth L p x w η J r idx n none)
      ρ S ℓ (D4.lowRange L r) (rp.F.R idx) (h₁.trans_le ht) (h₂.trans_le ht) hz hs r.term


lemma unnamed (ho : altAgy.isOpt L p x c) (hi : I ∈ c) (he : e ∈ D4.rows I.recd) :
    e.2.nm = none := by
  have hem := List.isEmpty_iff.mp (ho I hi).2.1
  cases hn : e.2.nm with
  | none => rfl
  | some nm =>
    have hmem : (e.1.pos, [if nm.role = .oB then 1 else 0]) ∈ emissions x I :=
      List.mem_filterMap.mpr ⟨e, he, by simp [D5.emission, hn]⟩
    rw [hem] at hmem
    cases hmem

lemma fixed_cap (hd : 2 ≤ d) (η : D6.Sample L p x)
    (hM : 1 ≤ L.M) (hv : D4.valid L x w c) (ho : altAgy.isOpt L p x c)
    (hi : I ∈ c) (he : e ∈ D4.rows I.recd) (hch : e.1.ch = .mat)
    {s : Fin d} (hslot : e.1.slot = some s.val)
    {A : List x.V} (hA : A.Nodup) (hmain : D4.mainLeg e.1 = A.map ConcreteC.vEnc)
    (hne : altAgy.unitFixedRow L p x w hd η (I.recd, e) ≠ 0) :
    (((D4.mainLeg e.1).length - 2 : ℕ) : ℕ∞) ≤
      Geo3.capHi x.P.GS (D6.vertex x w) L.Cm e.1.pos := by
  have hz := (ho I hi).2.2.2 e he
  cases hi' : D6.index x I.recd e with
  | none => simp [altAgy.unitFixedRow, hi'] at hne
  | some idx =>
    have hf := (S1.physical_index (x := x) (w := w) (unnamed ho hi he) hslot hi').1
    have hp : (D6.actual x w L (D6.observed x L p η).status).F.pos idx = e.1.pos := by
      change ((D6.physical x w idx).map Prod.fst).getD idx.st = _
      rw [hf]
      rfl
    apply before_cap η I.recd e.1 hch e.2 idx hp (leg_le_threshold hM hv hi he hA hmain)
    intro hz'
    exact hne (by simp [altAgy.unitFixedRow, hi', hz, hz'])

lemma fixed_nonzero (hd : 2 ≤ d) (η : D6.Sample L p x)
    (hi : I ∈ c) (he : e ∈ D4.rows I.recd)
    (hprod : altAgy.unitFixedProduct L p x w c hd η ≠ 0) :
    altAgy.unitFixedRow L p x w hd η (I.recd, e) ≠ 0 := by
  have hm : (I.recd, e) ∈ P7.ordered x c :=
    List.mem_flatMap.mpr ⟨I, hi, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
  intro hz
  apply hprod
  unfold altAgy.unitFixedProduct
  exact prod_eq_zero (mem_univ j) (by rw [hj]; exact hz)

end Cap

section Supported
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)

lemma cap_of_nonzero (γ : Γ) {q : D8.Dart x} {i r : ℕ} {y : x.V} {A : List x.V}
    (hi : i ∈ range (x.t+1)) (ha : A ∈ armsTo (backbone x w) i r y)
    (hc : Carries x q i A γ.1.1.2) (hn : optW hd Q ε h p x w η a u z v θ γ ≠ 0) :
    i ∈ Jcap (backbone x w) CmT 1 r := by
  obtain ⟨I, hI, e, he, hch, -, rfl, hmain⟩ := hc
  obtain ⟨hdec, hv⟩ := placed_valid hd Q ε h p x w γ
  obtain ⟨s, hslot, -⟩ := matrix_label hdec hI he hch
  have hprod : altAgy.unitFixedProduct L₀ p x w γ.1.1.2 hd η ≠ 0 := by
    intro heq
    exact hn (by simp only [optW, altAgy.rawExact, altAgy.unitStoppedRows, heq, zero_mul, mul_zero])
  have hrow := fixed_nonzero hd η hI he hprod
  obtain ⟨harm, hlen, -⟩ := (mem_armsTo _).mp ha
  have hM : 1 ≤ (L₀).M := le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd)
  have hcap := fixed_cap hd η hM hv γ.2.1 hI he hch hslot harm.2.1 hmain hrow
  rw [hmain, List.length_map, hlen, show r + 1 - 2 = r - 1 by omega] at hcap
  exact mem_filter.mpr ⟨hi, hcap⟩

def activity (γ : Γ) : ℝ :=
  ‖optW hd Q ε h p x w η a u z v θ γ‖ *
    Real.exp (δK hd ε h * ((optF hd Q ε h p x w γ).card : ℝ)) *
      2 ^ (optQ hd Q ε h p x w γ).card

theorem outside_zero {q : D8.Dart x} {r i : ℕ} {y : x.V} {A : List x.V}
    (hi : i ∈ pivots x w r false) (ha : A ∈ armsTo (backbone x w) i r y) :
    ∑ γ ∈ through hd Q ε h p x w q i A, activity hd Q ε h p x w η a u z v θ γ = 0 := by
  refine sum_eq_zero fun γ hγ => ?_
  have hw : optW hd Q ε h p x w η a u z v θ γ = 0 := by
    by_contra hne
    exact (mem_sdiff.mp hi).2 (cap_of_nonzero hd Q ε h p x w η a u z v θ γ
      (mem_sdiff.mp hi).1 ha (mem_filter.mp hγ).2 hne)
  simp only [activity, hw, norm_zero, zero_mul]

end Supported


/-- The remaining rooted estimate uses a specified arm with a surviving
past cap. There is no sum over its end vertex, length, or issuing pivot. -/
def Pinned : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → 3 * ((plan hd Q ε h).block.g + 1) ≤ x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
    (q : D8.Dart x), x.P.GS.Adj q.1 q.2 → ∀ y ∈ ({q.1, q.2} : Finset x.V),
    ∀ r ∈ range (Fintype.card x.V), ∀ i ∈ pivots x w r true,
    ∀ A ∈ armsTo (backbone x w) i r y,
      ∑ γ ∈ through hd Q ε h p x w q i A, activity hd Q ε h p x w η a u z v θ γ ≤
        allowance d r true

lemma allowance_nonneg (hd : 2 ≤ d) (r : ℕ) (b : Bool) : 0 ≤ allowance d r b := by
  have h := sub_nonneg.mpr (ratio_lt hd).le
  have ht := ratio_pos d
  have hc := columnMax_pos hd r b
  unfold allowance
  positivity

end P2cx

open SCGeom
open ConcreteCA1.L (CmT)

theorem p2_of_pinned_cx (h_pin : P2cx.Pinned) : P2 := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ E
  by_cases hhor : 3 * ((plan hd Q ε h).block.g + 1) ≤ x.t
  · refine cost_optAvoid_le hd Q ε h p x w η a u z v θ hx hw (δ := δK hd ε h) ?_ E
    intro q
    have hμ (γ : OptComp hd Q ε h p x w) :
        0 ≤ P2cx.activity hd Q ε h p x w η a u z v θ γ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (pow_nonneg (by norm_num) _)
    refine P2cx.charge hd Q ε h p x w hx hw (P2cx.activity hd Q ε h p x w η a u z v θ) hμ q ?_
    intro ha y hy r hr b i hi A hA
    cases b with
    | true =>
      exact h_pin hd Q ε h p x hx hhor hn u hu hu' z hz hz' v hv w hw hm η hη a θ
        q ha y hy r hr i hi A hA
    | false =>
      exact (P2cx.outside_zero hd Q ε h p x w η a u z v θ (q := q) hi hA).trans_le
        (P2cx.allowance_nonneg hd r false)
  · exact P2cx.short_horizon hd Q ε h p x w hx hw (lt_of_not_ge hhor) η a u z v θ (δK hd ε h) E

namespace P2cx

variable {d m : ℕ}

/-! ## An absolute price for the distinguished occurrence

One quarter of the column exponent is kept for the cost of the other
labels on the component. Another quarter suffices for the K6 loss.
-/

def slack (d : ℕ) := Real.exp (-(gammaG1 CmT * Real.log d / 4))

def basePrice (d : ℕ) : ℝ :=
  (1 - ratio d) / (4 * CG1 d 1 (((d : ℝ) + 1) / d))

lemma basePrice_pos (hd : 2 ≤ d) : 0 < basePrice d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht := sub_pos.mpr (ratio_lt hd)
  unfold basePrice CG1
  positivity

lemma allowance_eq (hd : 2 ≤ d) (r : ℕ) :
    allowance d r true = basePrice d * ((d : ℝ)⁻¹ / ratio d) ^ r := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcol : dneg (Real.log d) (gammaG1 CmT * r) = ratio d ^ r * ratio d ^ r := by
    unfold ratio
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    unfold dneg
    congr 1
    ring
  have hr := ratio_pos d
  have hc : 0 < CG1 d 1 (((d : ℝ) + 1) / d) := by unfold CG1; positivity
  simp only [allowance, basePrice, columnMax, ↓reduceIte, hcol, div_pow]
  field_simp

section Rate

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

include h in
lemma small_log : D0.small hd ε ≤ gammaG1 CmT * Real.log d := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hs : (4 : ℝ) ≤ D0.stopSlope hd := by exact_mod_cast D0.stopSlope_ge hd
  refine (D0.small_le_early hd h).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
  rw [gammaG1, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_left hl.le (by unfold CmT; positivity) ?_
  unfold CmT
  push_cast
  linarith

def legPrice (r : ℕ) :=
  SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * ((r - 1 : ℕ) : ℝ))

include h in
lemma legPrice_le (r : ℕ) :
    legPrice hd ε r ≤ d * (((d : ℝ)⁻¹ / ratio d) * slack d) ^ r := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have he : (d : ℝ)⁻¹ / ratio d * slack d =
      Real.exp (-Real.log d + gammaG1 CmT * Real.log d / 4) := by
    rw [show (d : ℝ)⁻¹ = Real.exp (-Real.log d) by rw [Real.exp_neg, Real.exp_log hd']]
    unfold ratio slack
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  have ha : Real.log d * ConcreteCA1.L.alphaK5T d (D0.small hd ε) =
      Real.log d - D0.small hd ε / 4 := by
    unfold ConcreteCA1.L.alphaK5T
    field_simp
  have hshift : ((r : ℝ) - ((r - 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show r ≤ 1 + (r - 1) by omega)
  have hsub : ((r - 1 : ℕ) : ℝ) ≤ r := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hloss := mul_le_mul_of_nonneg_right (small_log hd ε h) (Nat.cast_nonneg (α := ℝ) r)
  have hstep := mul_le_mul_of_nonneg_left hshift hl.le
  have hcost := mul_le_mul_of_nonneg_left hsub (D0.small_pos hd h).le
  rw [he, ← Real.exp_nat_mul, legPrice, SC.Proj.dpow, Nat.sub_add_cancel (by omega : 1 ≤ d),
    Real.rpow_def_of_pos hd', mul_neg, ← mul_assoc, ha]
  conv_rhs => lhs; rw [← Real.exp_log hd']
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hloss, hstep, hcost]

def rootPrice : ℝ :=
  4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h * d

lemma rootPrice_nonneg : 0 ≤ rootPrice hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : 0 ≤ (d : ℝ) - 1 := by linarith
  have ho := altAgy.outputConst_nonneg d
  have hr := D0.reserve_pos hd h
  unfold rootPrice
  positivity

end Rate


section Marked
attribute [local irreducible] D0.tube D0.variation
set_option maxHeartbeats 600000

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)

lemma marked_row (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (e : P7.Entry d)
    (hch : e.2.1.ch = .mat) (hz : e.2.1.term ≠ .z4)
    {r : ℕ} (hlen : (D4.mainLeg e.2.1).length = r + 1) :
    ‖altAgy.unitFixedRow L₀ p x w hd η e‖ ≤
      rootPrice hd ε h * (((d : ℝ)⁻¹ / ratio d) * slack d) ^ r := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : 0 ≤ (d : ℝ) - 1 := by linarith
  have ho := altAgy.outputConst_nonneg d
  have hr := D0.reserve_pos hd h
  have hp := rootPrice_nonneg hd ε h
  have hsl : 0 < slack d := Real.exp_pos _
  have ht' := ratio_pos d
  cases hi : D6.index x e.1 e.2 with
  | none =>
    simp only [altAgy.unitFixedRow, hi, norm_zero]
    positivity
  | some i =>
    let M := 2 * altAgy.outputConst d * D0.reserve hd ε h * legPrice hd ε r
    have hleg : 0 ≤ legPrice hd ε r := SC.Proj.dpow_nonneg _ _
    have hM : 0 ≤ M := by unfold M; positivity
    have hc : e.2.1.ch = .phys ∨ e.2.1.ch = .aux ∨ e.2.1.ch = .mat := Or.inr (Or.inr hch)
    have hA (n : ℕ) : ‖altAgy.unitAtDepth L₀ p x w η e.1 e.2.1 i n none‖ ≤ M := by
      have hh := altAgyR2.unitAtDepth_short_nonz4_le_k6_uncond hd Q ε h p x ht w
        ((SC.KID.bare_path_simple x.P w).1 hw) η hη e.1 e.2.1 hc i n
      rw [hlen, show r + 1 - 2 = r - 1 by omega] at hh
      exact hh
    have hfix := altAgy.unitFixedRow_short_norm_le hd Q ε h p x w η e hc hz hi hM hA
    have hs : (if e.2.1.term = .static then (1 : ℝ) else 2) ≤ 2 := by split <;> norm_num
    refine hfix.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hM) hsub).trans ?_)
    unfold M rootPrice
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (legPrice_le hd ε h r) (by positivity)) (by norm_num)) hsub) ?_
    exact le_of_eq (by ring)

lemma opt_product (γ : Γ) (v : ℂ) :
    altAgy.unitStoppedRows L₀ p x w γ.1.1.2 hd η v =
      altAgy.unitFixedProduct L₀ p x w γ.1.1.2 hd η := by
  have he : P7.activeReaders L₀ p x w γ.1.1.2 hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj => ?_
    have hz := (mem_filter.mp hj).2.2.1
    have hmem := List.get_mem (P7.ordered x γ.1.1.2) j
    obtain ⟨I, hI, hmem'⟩ := List.mem_flatMap.mp hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem'
    rw [← heq] at hz
    exact (γ.2.1 I hI).2.2.2 e he hz
  rw [altAgy.unitStoppedRows, he, prod_empty, mul_one]

/-- Product with one specified matrix row removed, summed over the rows
that carry this particular output and this particular main leg. -/
def otherRows (q : D8.Dart x) (i : ℕ) (A : List x.V) (c : List (Part d x.t)) : ℝ :=
  ∑ j ∈ (univ : Finset (P7.Occ x c)).filter (fun j =>
    let e := ((P7.ordered x c).get j).2.1
    e.ch = .mat ∧ D4.undart x (e.matIO.getD (0,0)).1 = q ∧ e.pos = i ∧
      D4.mainLeg e = A.map ConcreteC.vEnc),
    ∏ k ∈ univ.erase j, ‖altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get k)‖

lemma otherRows_nonneg (q : D8.Dart x) (i : ℕ) (A : List x.V) (c : List (Part d x.t)) :
    0 ≤ otherRows hd Q ε h p x w η q i A c :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => norm_nonneg _

lemma extract_row (ht : 1 ≤ x.t) (hw : x.P.live w) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (v : ℂ) (γ : Γ) {q : D8.Dart x} {r i : ℕ} {A : List x.V}
    (hlen : A.length = r + 1) (hc : Carries x q i A γ.1.1.2) :
    ‖altAgy.unitStoppedRows L₀ p x w γ.1.1.2 hd η v‖ ≤
      (rootPrice hd ε h * (((d : ℝ)⁻¹ / ratio d) * slack d) ^ r) *
      otherRows hd Q ε h p x w η q i A γ.1.1.2 := by
  obtain ⟨I, hI, e, he, hch, hout, hpos, hmain⟩ := hc
  have hm : (I.recd, e) ∈ P7.ordered x γ.1.1.2 :=
    List.mem_flatMap.mpr ⟨I, hI, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
  have hrow := marked_row hd Q ε h p x w η ht hw hη (I.recd,e) hch
    ((γ.2.1 I hI).2.2.2 e he) (r := r) (by change (D4.mainLeg e.1).length = _; rw [hmain, List.length_map, hlen])
  rw [opt_product hd Q ε h p x w η γ, altAgy.unitFixedProduct, norm_prod,
    ← mul_prod_erase _ _ (mem_univ j), hj]
  refine mul_le_mul hrow ?_ (prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hrow)
  unfold otherRows
  refine single_le_sum (f := fun l => ∏ k ∈ univ.erase l,
    ‖altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x γ.1.1.2).get k)‖)
    (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _) (mem_filter.mpr ⟨mem_univ j, ?_⟩)
  rw [hj]
  exact ⟨hch, hout, hpos, hmain⟩


lemma mon_le (u : U3) (hu : ∀ j, ‖u j‖ ≤ D0.tube hd ε h) (k : A3) :
    ‖mon k u‖ ≤ D0.tube hd ε h ^ altAgy.degTotal k := by
  have hp := D0.tube_pos hd ε h
  unfold mon altAgy.degTotal
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu 0) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hu 1) _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) (hu 2) _) (by positivity) (by positivity)

variable (a : D7.Cover (plan hd Q ε h) p x)

/-- The residual sum has real, nonnegative summands. All dependence
on the four interpolation variables and on the order draw is gone.
The closing arm costs only a fixed constant, with a length discount. -/
def residual (q : D8.Dart x) (r i : ℕ) (A : List x.V) (γ : Γ) : ℝ :=
  let c := γ.1.1.2
  let τ := D0.tube hd ε h
  τ ^ altAgy.degTotal (D8.uGrade c) * Real.exp τ ^ D8.zGrade c *
    (‖Readers.outer L₀ p x w c η a‖ *
      (rootPrice hd ε h * slack d ^ r * otherRows hd Q ε h p x w η q i A c)) *
    Real.exp (δK hd ε h * ((optF hd Q ε h p x w γ).card : ℝ)) *
      2 ^ (optQ hd Q ε h p x w γ).card

lemma residual_nonneg (q : D8.Dart x) (r i : ℕ) (A : List x.V) (γ : Γ) :
    0 ≤ residual hd Q ε h p x w η a q r i A γ := by
  have ht := D0.tube_pos hd ε h
  have hr := rootPrice_nonneg hd ε h
  have hs : 0 < slack d := Real.exp_pos _
  have ho := otherRows_nonneg hd Q ε h p x w η q i A γ.1.1.2
  unfold residual
  dsimp only
  positivity

lemma activity_le (ht : 1 ≤ x.t) (hw : x.P.live w) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) (γ : Γ) {q : D8.Dart x} {r i : ℕ} {A : List x.V}
    (hlen : A.length = r + 1) (hc : Carries x q i A γ.1.1.2) :
    activity hd Q ε h p x w η a u z v θ γ ≤
      residual hd Q ε h p x w η a q r i A γ * ((d : ℝ)⁻¹ / ratio d) ^ r := by
  let c := γ.1.1.2
  let τ := D0.tube hd ε h
  have htau : 0 < τ := D0.tube_pos hd ε h
  have hu' := mon_le hd ε h u hu (D8.uGrade c)
  have hz' : ‖z ^ D8.zGrade c‖ ≤ Real.exp τ ^ D8.zGrade c := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hpre := mul_le_mul hu' hz' (norm_nonneg _) (pow_nonneg htau.le _)
  have hrows := extract_row hd Q ε h p x w η ht hw hη v γ hlen hc
  have hind : ‖(if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then
      (1 : ℂ) else 0)‖ ≤ 1 := by split <;> simp
  have hrows' := (mul_le_of_le_one_left
    (norm_nonneg (altAgy.unitStoppedRows L₀ p x w c hd η v)) hind).trans hrows
  have hmid := mul_le_mul_of_nonneg_left hrows' (norm_nonneg (Readers.outer L₀ p x w c η a))
  have hscale := Copies.scalar_bound Q L₀ p x.P w hd θ c
  have hone := mul_le_mul hpre hmid (by positivity) (by have := D0.tube_pos hd ε h; positivity)
  have hraw : ‖optW hd Q ε h p x w η a u z v θ γ‖ ≤
      τ ^ altAgy.degTotal (D8.uGrade c) * Real.exp τ ^ D8.zGrade c *
        (‖Readers.outer L₀ p x w c η a‖ *
          (rootPrice hd ε h * (((d : ℝ)⁻¹ / ratio d) * slack d) ^ r *
            otherRows hd Q ε h p x w η q i A c)) := by
    unfold optW altAgy.rawExact
    simp only [norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hscale).trans hone
  unfold activity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hraw (Real.exp_pos _).le) (by positivity)).trans_eq ?_
  unfold residual
  dsimp only [τ, c]
  rw [mul_pow]
  ring

end Marked

/-- Remaining combinatorial sum for one marked occurrence. The bound is
constant across the full range of admissible arm lengths. -/
def Rooted : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → 3 * ((plan hd Q ε h).block.g + 1) ≤ x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x)
    (q : D8.Dart x), x.P.GS.Adj q.1 q.2 → ∀ y ∈ ({q.1, q.2} : Finset x.V),
    ∀ r ∈ range (Fintype.card x.V), ∀ i ∈ pivots x w r true,
    ∀ A ∈ armsTo (backbone x w) i r y,
      ∑ γ ∈ through hd Q ε h p x w q i A, residual hd Q ε h p x w η a q r i A γ ≤
        basePrice d

theorem pinned_of_rooted (H : Rooted) : Pinned := by
  intro d m hd Q ε h p x hx ht hn u _ hu z _ hz v _ w hw hm η hη a θ q ha y hy r hr i hi A hA
  have hp := ratio_pos d
  have hlen := ((mem_armsTo _).mp hA).2.1
  have htime : 1 ≤ x.t := (show 1 ≤ 3 * ((plan hd Q ε h).block.g + 1) from
    Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.succ_pos _))).trans ht
  rw [allowance_eq hd]
  have hx' := H hd Q ε h p x hx ht hn w hw hm η hη a q ha y hy r hr i hi A hA
  have hpow : 0 ≤ ((d : ℝ)⁻¹ / ratio d) ^ r := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx' hpow)
  rw [sum_mul]
  exact sum_le_sum fun γ hγ => activity_le hd Q ε h p x w η a htime hw hη u hu z hz v θ γ
    hlen (mem_filter.mp hγ).2

end P2cx

theorem p2_of_rooted_cx (h_rooted : P2cx.Rooted) : P2 :=
  p2_of_pinned_cx (P2cx.pinned_of_rooted h_rooted)

namespace P2cx


/-! ## Summation by positive intrinsic degree -/

variable {d m : ℕ}

lemma length_le_grade {t : ℕ} (c : List (Part d t))
    (h : ∀ I ∈ c, 1 ≤ altAgy.degTotal I.intrinsic) :
    c.length ≤ altAgy.degTotal (D8.uGrade c) := by
  induction c with
  | nil => simp [altAgy.degTotal, D8.uGrade]
  | cons I c ih =>
    have hI := h I List.mem_cons_self
    have hc := ih fun J hJ => h J (List.mem_cons_of_mem _ hJ)
    simp [altAgy.degTotal, D8.uGrade] at hI hc ⊢
    omega

section Degree
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)

/-- Each part of an optional component has a free terminal, so its original
degree pays for at least one part. -/
theorem parts_le_degree (hx : OK (L₀).K ε p x) (hw : x.P.live w) (γ : Γ) :
    γ.1.1.2.length ≤ altAgy.degTotal (D8.uGrade γ.1.1.2) := by
  have hc : γ.1.1.2 ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map.mpr ⟨_, γ.1.2, rfl⟩
  apply length_le_grade
  intro I hi
  have hn := nonwall γ.2.1 hi
  have hprov := P21.placement_provenance hd Q ε h p x hx hw hc hi hn
  have hk := (SC.Phi.length_name _ (P6.grid hd Q ε h p x).2.1.1 _ hprov hn).1
  obtain ⟨_, _, _, _, he, _⟩ := hprov
  have heq : I.intrinsic = I.recd.base.udeg := by
    obtain ⟨_, _, _, _, _, hec⟩ :=
      P7K.S1.mem_decorate.mp (placed_valid hd Q ε h p x w γ).1
    rw [hec] at hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    rfl
  rw [heq, altAgy.degTotal, he]
  exact hk

lemma positive_degree (hx : OK (L₀).K ε p x) (hw : x.P.live w) (γ : Γ) :
    0 < altAgy.degTotal (D8.uGrade γ.1.1.2) :=
  lt_of_lt_of_le (List.length_pos_iff.mpr γ.2.2.1) (parts_le_degree hd Q ε h p x w hx hw γ)

/-- There are two distinct parts even if the marked row is the only
incidence through the given dart. -/
theorem degree_of_dart (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (γ : Γ) {q : D8.Dart x} (hq : q ∈ optQ hd Q ε h p x w γ) :
    2 ≤ altAgy.degTotal (D8.uGrade γ.1.1.2) := by
  obtain ⟨i, e, he, hch, -⟩ := row_of_dart hq
  obtain ⟨j, hij, -⟩ := receiver (placed_valid hd Q ε h p x w γ).2 he hch
  refine le_trans ?_ (parts_le_degree hd Q ε h p x w hx hw γ)
  by_contra! hsmall
  apply hij
  exact Fin.ext (by omega)

theorem degree_through (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {q : D8.Dart x} {i : ℕ} {A : List x.V} {γ : Γ}
    (hγ : γ ∈ through hd Q ε h p x w q i A) :
    2 ≤ altAgy.degTotal (D8.uGrade γ.1.1.2) := by
  obtain ⟨I, hi, e, he, hch, hq, -⟩ := (mem_filter.mp hγ).2
  apply degree_of_dart hd Q ε h p x w hx hw γ (q := q)
  rw [optQ, altAgy.matDarts, altAgy.matrixRows_eq_flatMap, List.mem_toFinset]
  exact List.mem_filterMap.mpr ⟨e.1, List.mem_flatMap.mpr
    ⟨I, hi, List.mem_map.mpr ⟨e, he, rfl⟩⟩, by simp [hch, hq]⟩

end Degree

lemma sum_degree {ι : Type*} (s : Finset ι) (k : ι → ℕ) (f : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hpos : ∀ i ∈ s, 0 < k i)
    (h : ∀ n : ℕ, 0 < n → ∑ i ∈ s.filter (fun i => k i = n), f i ≤ C * (1/2 : ℝ) ^ n) :
    ∑ i ∈ s, f i ≤ C := by
  let N := s.sup k
  have hm : ∀ i ∈ s, k i - 1 ∈ range N := by
    intro i hi
    have hle : k i ≤ N := le_sup (f := k) hi
    have := hpos i hi
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (g := fun i => k i - 1) hm]
  calc
    _ ≤ ∑ n ∈ range N, C * ((1/2 : ℝ) ^ n * (1 - 1/2)) := by
      refine sum_le_sum fun n _ => ?_
      have he : s.filter (fun i => k i - 1 = n) = s.filter (fun i => k i = n + 1) := by
        ext i
        simp only [mem_filter]
        exact and_congr_right fun hi => by have := hpos i hi; omega
      rw [he, show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← pow_succ]
      exact h _ (by omega)
    _ ≤ C := by
      rw [← mul_sum, ← sum_mul, geom_sum_mul_neg]
      exact mul_le_of_le_one_right hC (sub_le_self _ (by positivity))

/-- The estimates for the remaining labels at a *fixed* positive degree.
An arm is held fixed and the selected occurrence is omitted from the product. -/
def ByDegree : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → 3 * ((plan hd Q ε h).block.g + 1) ≤ x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x)
    (q : D8.Dart x), x.P.GS.Adj q.1 q.2 → ∀ y ∈ ({q.1, q.2} : Finset x.V),
    ∀ r ∈ range (Fintype.card x.V), ∀ i ∈ pivots x w r true,
    ∀ A ∈ armsTo (backbone x w) i r y, ∀ n : ℕ, 0 < n →
      ∑ γ ∈ (through hd Q ε h p x w q i A).filter
          (fun γ => altAgy.degTotal (D8.uGrade γ.1.1.2) = n),
        residual hd Q ε h p x w η a q r i A γ ≤ basePrice d * (1/2 : ℝ) ^ n

theorem rooted_of_byDegree (H : ByDegree) : Rooted := by
  intro d m hd Q ε h p x hx ht hn w hw hm η hη a q ha y hy r hr i hi A hA
  have hdg := H hd Q ε h p x hx ht hn w hw hm η hη a q ha y hy r hr i hi A hA
  refine sum_degree (ι := OptComp hd Q ε h p x w) (through hd Q ε h p x w q i A)
    (fun γ : OptComp hd Q ε h p x w => altAgy.degTotal (D8.uGrade γ.1.1.2))
    (residual hd Q ε h p x w η a q r i A) (C := basePrice d)
    (basePrice_pos hd).le ?_ hdg
  intro γ _
  exact positive_degree hd Q ε h p x w hx hw γ


/-! ## Exact weights at the positive radii -/

section Radius
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "τ" => (D0.tube hd ε h)

/-- Keep the full marked row, including its window, remote leg, level,
and any zeros in the original matrix test. -/
def radiusMass (γ : Γ) : ℝ :=
  activity hd Q ε h p x w η a (fun _ => (τ : ℂ)) (Real.exp τ : ℂ) 0 θ γ

lemma optW_scale (γ : Γ) (u : U3) (z v : ℂ) :
    optW hd Q ε h p x w η a u z v θ γ =
      (optW hd Q ε h p x w η a 1 1 0 θ γ * z ^ D8.zGrade γ.1.1.2) *
        mon (D8.uGrade γ.1.1.2) u := by
  unfold optW altAgy.rawExact
  rw [opt_product hd Q ε h p x w η γ v, opt_product hd Q ε h p x w η γ 0]
  simp only [mon, Pi.one_apply, one_pow, one_mul]
  ring

lemma activity_le_radius (γ : Γ) (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ) :
    activity hd Q ε h p x w η a u z v θ γ ≤ radiusMass hd Q ε h p x w η a θ γ := by
  have he (k : A3) : ‖mon k (fun _ => (τ : ℂ))‖ = τ ^ altAgy.degTotal k := by
    rw [mon, altAgy.degTotal, pow_add, pow_add, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (D0.tube_pos hd ε h).le]
  unfold radiusMass activity
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [optW_scale hd Q ε h p x w η a θ γ u z v,
    optW_scale hd Q ε h p x w η a θ γ (fun _ => (τ : ℂ)) (Real.exp τ : ℂ) 0]
  simp only [norm_mul, norm_pow, he, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (norm_nonneg _)) (mon_le hd ε h u hu _) (norm_nonneg _) (by positivity)

end Radius

/-- A sufficient fixed-degree estimate at one positive radius. No row
has been dropped, and the budget begins at degree two. -/
def AtRadius : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → 3 * ((plan hd Q ε h).block.g + 1) ≤ x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
    (q : D8.Dart x), x.P.GS.Adj q.1 q.2 → ∀ y ∈ ({q.1, q.2} : Finset x.V),
    ∀ r ∈ range (Fintype.card x.V), ∀ i ∈ pivots x w r true,
    ∀ A ∈ armsTo (backbone x w) i r y, ∀ n : ℕ, 2 ≤ n →
      ∑ γ ∈ (through hd Q ε h p x w q i A).filter
          (fun γ => altAgy.degTotal (D8.uGrade γ.1.1.2) = n),
        radiusMass hd Q ε h p x w η a θ γ ≤ allowance d r true * (1/2 : ℝ) ^ (n - 1)

theorem pinned_of_radius (H : AtRadius) : Pinned := by
  intro d m hd Q ε h p x hx ht hn u _ hu z _ hz v _ w hw hm η hη a θ q ha y hy r hr i hi A hA
  have hdeg := H hd Q ε h p x hx ht hn w hw hm η hη a θ q ha y hy r hr i hi A hA
  let S := through hd Q ε h p x w q i A
  let k (γ : OptComp hd Q ε h p x w) := altAgy.degTotal (D8.uGrade γ.1.1.2)
  have hk (γ) (hγ : γ ∈ S) : 2 ≤ k γ := degree_through hd Q ε h p x w hx hw hγ
  have hi' (γ) (_ : γ ∈ S) := activity_le_radius hd Q ε h p x w η a θ γ u hu z hz v
  refine (sum_le_sum hi').trans (sum_degree S (fun γ => k γ - 1)
    (radiusMass hd Q ε h p x w η a θ) (allowance_nonneg hd r true) ?_ ?_)
  · exact fun γ hγ => Nat.sub_pos_of_lt (hk γ hγ)
  · intro n hn'
    have he : S.filter (fun γ => k γ - 1 = n) = S.filter (fun γ => k γ = n + 1) := by
      ext γ
      simp only [mem_filter]
      exact and_congr_right fun hγ => by have := hk γ hγ; omega
    rw [he]
    exact hdeg (n + 1) (by omega)

/-- The coarse K6 estimate from the original reduction still suffices. -/
theorem radius_of_byDegree (H : ByDegree) : AtRadius := by
  intro d m hd Q ε h p x hx ht hn w hw hm η hη a θ q ha y hy r hr i hi A hA n h2
  have hlen := ((mem_armsTo _).mp hA).2.1
  have ht' : 1 ≤ x.t := (show 1 ≤ 3 * ((plan hd Q ε h).block.g + 1) from
    Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.succ_pos _))).trans ht
  have hτ := (D0.tube_pos hd ε h).le
  have hu : ∀ j : Fin 3, ‖(fun _ : Fin 3 => (D0.tube hd ε h : ℂ)) j‖ ≤
      (plan hd Q ε h).K.ρu := by
    intro j
    rw [Complex.norm_real, Real.norm_of_nonneg hτ]
    exact le_rfl
  have hz : ‖(Real.exp (D0.tube hd ε h) : ℂ)‖ ≤ Real.exp (plan hd Q ε h).K.ν := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_rfl
  have hprice := H hd Q ε h p x hx ht hn w hw hm η hη a q ha y hy r hr i hi A hA n (by omega)
  have hp := ratio_pos d
  have hpow : 0 ≤ ((d : ℝ)⁻¹ / ratio d) ^ r := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (Nat.sub_le n 1))
    (allowance_nonneg hd r true))
  rw [allowance_eq hd, mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hprice hpow)
  rw [sum_mul]
  exact sum_le_sum fun γ hγ => activity_le hd Q ε h p x w η a ht' hw hη _ hu _ hz 0 θ γ
    hlen (mem_filter.mp (mem_filter.mp hγ).1).2



/-! ## A necessary bound without an assumption on the remainder -/

attribute [local irreducible] D0.tube D0.variation
set_option maxHeartbeats 600000

section Forced
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "τ" => (D0.tube hd ε h)

/-- Joint coefficient at total degree k and cost j. The sample, cover and
order are fixed. Optional components are independent of v. -/
def slice (B : Finset (D8.Dart x)) (T : Finset (Fin (x.t + 1))) (k j : ℕ) : ℂ :=
  Series.atom univ (optF hd Q ε h p x w) (optQ hd Q ε h p x w)
    (fun γ => altAgy.degTotal (D8.uGrade γ.1.1.2))
    (fun γ => if D8.zGrade γ.1.1.2 = j then optW hd Q ε h p x w η a 1 1 0 θ γ else 0)
    B T k

/-- Uniform pointwise exponential decay required by the frozen statement.
The budget is shared by all supports. The degree cutoff excludes products
of two or more marked components, including those on proper sub-supports. -/
theorem p2_forces_slices (h2 : P2)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (B : Finset (D8.Dart x)) {k : ℕ} (hk : k < 4) (j : ℕ) :
    ∑ T ∈ (univ : Finset (Finset (Fin (x.t + 1)))).erase ∅,
      ‖slice hd Q ε h p x w η a θ B T k j‖ * Real.exp (δK hd ε h * T.card) ≤
      (2 ^ B.card - 1) / τ ^ k / (Real.exp τ) ^ j := by
  let n (γ : Γ) := altAgy.degTotal (D8.uGrade γ.1.1.2)
  let r (γ : Γ) := D8.zGrade γ.1.1.2
  let b := optW hd Q ε h p x w η a 1 1 0 θ
  have hτ := D0.tube_pos hd ε h
  refine Series.slice_bound univ (optF hd Q ε h p x w) (optQ hd Q ε h p x w)
    n b B (δK hd ε h) k r (Real.exp_pos _) ?_ j
  intro z hz
  let G (s : ℂ) := optGas hd Q ε h p x w η a (fun _ => s) z 1 θ
  have hwG (s : ℂ) (γ : Γ) : (G s).w γ = b γ * z ^ r γ * s ^ n γ := by
    change optW hd Q ε h p x w η a (fun _ => s) z 1 θ γ = _
    rw [optW_scale hd Q ε h p x w η a θ γ (fun _ => s) z 1]
    simp only [mon, n, altAgy.degTotal, pow_add, b, r]
  refine Series.atom_bound univ (optF hd Q ε h p x w) (optQ hd Q ε h p x w) n
    (fun γ => b γ * z ^ r γ) G (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hwG 2 ?_ B (δK hd ε h) hτ (fun s =>
      optGas_Zavoid_empty hd Q ε h p x w η a (fun _ => s) z 1 θ B) ?_ hk
  · intro γ _ hne
    obtain ⟨q, hq⟩ := hne
    exact degree_of_dart hd Q ε h p x w hx hw γ hq
  · intro s hs
    have hu : (fun _ : Fin 3 => s) ≠ (0 : U3) := by
      intro he
      have he' : s = 0 := congrFun he 0
      exact (norm_pos_iff.mp (show 0 < ‖s‖ by rw [hs]; exact hτ)) he'
    have hzne := norm_pos_iff.mp (show 0 < ‖z‖ by rw [hz]; exact Real.exp_pos _)
    have hc := h2 hd Q ε h p x hx ht hn _ hu (fun _ => hs.le) z hzne hz.le
      1 (one_mem_tube hτ.le) w hw hm η hη a θ B
    have heq : optAvoid hd Q ε h p x w η a (fun _ => s) z 1 θ B = (G s).Zavoid B :=
      funext (optAvoid_eq_Zavoid hd Q ε h p x w η a (fun _ => s) z 1 θ hx hw B)
    rw [optional_eq_Z hd Q ε h p x w η a (fun _ => s) z 1 θ hx hw, heq] at hc
    exact hc

theorem single_slice_le (h2 : P2)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (q : D8.Dart x) {T : Finset (Fin (x.t + 1))} (hT : T ≠ ∅)
    {k : ℕ} (hk : k < 4) (j : ℕ) :
    ‖slice hd Q ε h p x w η a θ {q} T k j‖ ≤ 1 / τ ^ k / (Real.exp τ) ^ j := by
  have hs := p2_forces_slices hd Q ε h p x w η a θ h2 hx ht hn hw hm hη {q} hk j
  rw [card_singleton, pow_one, show (2:ℝ) - 1 = 1 by norm_num] at hs
  have hmem : T ∈ (univ : Finset (Finset (Fin (x.t + 1)))).erase ∅ :=
    mem_erase.mpr ⟨hT, mem_univ _⟩
  refine le_trans ?_ ((single_le_sum (f := fun S =>
    ‖slice hd Q ε h p x w η a θ {q} S k j‖ * Real.exp (δK hd ε h * S.card))
    (fun _ _ => mul_nonneg (norm_nonneg _)
    (Real.exp_pos _).le) hmem).trans hs)
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
    (mul_nonneg (δK_pos hd ε h).le (Nat.cast_nonneg _)))

end Forced

/-- A family of non-cancelling, slowly decaying level coefficients suffices
to refute P2. The graph, horizon, sample and order may depend on the level. -/
def SlowLevels {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (k : ℕ) (b : ℝ) : Prop :=
  ∀ N : ℕ, ∃ (j : ℕ) (_ : N ≤ j) (m : ℕ) (Q : Quadrature d m) (p : Par) (x : Instc d)
      (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
      (θ : Fin x.t → Fin m) (q : D8.Dart x) (T : Finset (Fin (x.t + 1))),
    OK (plan hd Q ε h).K ε p x ∧ (plan hd Q ε h).block.g < x.t ∧ x.t < x.P.S.card ∧
    x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧ η.1 ∈ indepSets x.P.G x.P.S ∧ T ≠ ∅ ∧
    1 / b ^ j ≤ ‖slice hd Q ε h p x w η a θ {q} T k j‖

theorem not_p2_of_slowLevels {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
    {k : ℕ} (hk : k < 4) {b : ℝ} (hb : 0 < b) (hb' : b < Real.exp (D0.tube hd ε h))
    (H : SlowLevels hd ε h k b) : ¬ P2 := by
  intro h2
  have hgt := (one_lt_div hb).mpr hb'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / D0.tube hd ε h ^ k) hgt
  obtain ⟨j, hj, m, Q, p, x, w, η, a, θ, q, T, hx, ht, hn, hw, hm, hη, hT, hs⟩ := H N
  have hle := hs.trans (single_slice_le hd Q ε h p x w η a θ h2 hx ht hn hw hm hη q hT hk j)
  have hlt := hN.trans_le (pow_le_pow_right₀ hgt.le hj)
  rw [div_pow] at hlt
  apply hlt.not_ge
  rw [← one_div_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mp hle


/-- In particular, a sequence of coefficients with a fixed inverse-power
lower bound on arbitrarily high levels is enough. -/
theorem not_p2_of_polynomial {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
    {k : ℕ} (hk : k < 4) (l : ℕ) (c : ℝ) (hc : 0 < c)
    (H : ∀ N : ℕ, ∃ (j : ℕ) (_ : N ≤ j) (m : ℕ) (Q : Quadrature d m) (p : Par) (x : Instc d)
      (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
      (θ : Fin x.t → Fin m) (q : D8.Dart x) (T : Finset (Fin (x.t + 1))),
    OK (plan hd Q ε h).K ε p x ∧ (plan hd Q ε h).block.g < x.t ∧ x.t < x.P.S.card ∧
    x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧ η.1 ∈ indepSets x.P.G x.P.S ∧ T ≠ ∅ ∧
    c ≤ (j : ℝ) ^ l * ‖slice hd Q ε h p x w η a θ {q} T k j‖) : ¬ P2 := by
  let τ := D0.tube hd ε h
  let b := Real.exp (τ / 2)
  have hτ : 0 < τ := D0.tube_pos hd ε h
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (half_pos hτ)
  have hb' : b < Real.exp τ := Real.exp_lt_exp.mpr (half_lt_self hτ)
  refine not_p2_of_slowLevels hd ε h hk (zero_lt_one.trans hb) hb' ?_
  have he := tendsto_pow_const_div_const_pow_of_one_lt l hb
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (he.eventually (eventually_lt_nhds hc))
  intro N
  obtain ⟨j, hj, m, Q, p, x, w, η, a, θ, q, T, hx, ht, hn, hw, hm, hη, hT, hs⟩ :=
    H (max M N)
  refine ⟨j, (le_max_right ..).trans hj, m, Q, p, x, w, η, a, θ, q, T, hx, ht, hn, hw, hm,
    hη, hT, ?_⟩
  by_contra! hn'
  have hlt := mul_le_mul_of_nonneg_left hn'.le (pow_nonneg (Nat.cast_nonneg (α := ℝ) j) l)
  rw [← mul_div_assoc, mul_one] at hlt
  exact (hM j ((le_max_left ..).trans hj)).not_ge (hs.trans hlt)


/-! ## A sufficient test allowing cancellations between identical monomials -/

def factor (τ : ℝ) (k : A3 × ℕ) : ℝ :=
  Real.exp τ ^ k.2 * τ ^ altAgy.degTotal k.1

/-- Signed, one real inequality per dart. The index used for summation
keeps only the footprint, dart set and the four exponents. -/
def Signed : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → 3 * ((plan hd Q ε h).block.g + 1) ≤ x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m) (q : D8.Dart x),
    Group.price univ (optF hd Q ε h p x w) (optQ hd Q ε h p x w)
      (fun γ => (D8.uGrade γ.1.1.2, D8.zGrade γ.1.1.2))
      (optW hd Q ε h p x w η a 1 1 0 θ) (factor (D0.tube hd ε h)) (δK hd ε h) q ≤ 1

theorem signed_of_radius (H : AtRadius) : Signed := by
  intro d m hd Q ε h p x hx ht hn w hw hm η hη a θ q
  let τ := D0.tube hd ε h
  let u : U3 := fun _ => τ
  let z : ℂ := Real.exp τ
  have hτ : 0 < τ := D0.tube_pos hd ε h
  have hu : ∀ j, ‖u j‖ = τ := fun j => by
    change ‖(τ : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hune : u ≠ 0 := fun he => hτ.ne (by simpa [he] using hu 0)
  have hz : ‖z‖ = Real.exp τ := by
    unfold z
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hzne : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact Real.exp_pos _)
  have hf : ∀ k, 0 ≤ factor τ k := by
    intro k
    unfold factor
    positivity
  have hmon (k : A3) : ‖mon k u‖ = τ ^ altAgy.degTotal k := by
    simp only [mon, altAgy.degTotal, norm_mul, norm_pow, hu, pow_add]
  refine (Group.price_le _ _ _ _ _ _ hf _ _).trans ?_
  have hμ (γ : OptComp hd Q ε h p x w) : 0 ≤ activity hd Q ε h p x w η a u z 1 θ γ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (pow_nonneg (by norm_num) _)
  refine le_trans ?_ (charge hd Q ε h p x w hx hw _ hμ q ?_)
  · refine le_of_eq (sum_congr rfl fun γ _ => ?_)
    rw [activity, optW_scale hd Q ε h p x w η a θ γ u z 1]
    simp only [norm_mul, norm_pow, hz, hmon, factor, mul_assoc]
  · intro ha y hy r hr b i hi A hA
    cases b with
    | true =>
      exact pinned_of_radius H hd Q ε h p x hx ht hn u hune (fun j => (hu j).le)
        z hzne hz.le 1 (one_mem_tube hτ.le) w hw hm η hη a θ q ha y hy r hr i hi A hA
    | false =>
      exact (outside_zero hd Q ε h p x w η a u z 1 θ (q := q) hi hA).trans_le
        (allowance_nonneg hd r false)

theorem p2_of_signed (H : Signed) : P2 := by
  intro d m hd Q ε h p x hx ht hn u _ hu z _ hz v _ w hw hm η hη a θ B
  by_cases hhor : 3 * ((plan hd Q ε h).block.g + 1) ≤ x.t
  · let G := optGas hd Q ε h p x w η a u z v θ
    have heq : optAvoid hd Q ε h p x w η a u z v θ B = G.Zavoid B :=
      funext (optAvoid_eq_Zavoid hd Q ε h p x w η a u z v θ hx hw B)
    rw [optional_eq_Z hd Q ε h p x w η a u z v θ hx hw, heq]
    let c (k : A3 × ℕ) := z ^ k.2 * mon k.1 u
    have hc : ∀ j, ‖c j‖ ≤ factor (D0.tube hd ε h) j := by
      intro j
      rw [show c j = z ^ j.2 * mon j.1 u from rfl, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (mon_le hd ε h u hu _)
        (norm_nonneg _) (by positivity)
    refine Group.cost_le G (fun γ => (D8.uGrade γ.1.1.2, D8.zGrade γ.1.1.2))
      (optW hd Q ε h p x w η a 1 1 0 θ) c _ hc ?_ _
      (H hd Q ε h p x hx hhor hn w hw hm η hη a θ) B
    intro γ
    exact (optW_scale hd Q ε h p x w η a θ γ u z v).trans (mul_assoc _ _ _)
  · exact short_horizon hd Q ε h p x w hx hw (lt_of_not_ge hhor) η a u z v θ (δK hd ε h) B

end P2cx

theorem p2_of_byDegree_cx (h_degree : P2cx.ByDegree) : P2 :=
  p2_of_rooted_cx (P2cx.rooted_of_byDegree h_degree)

theorem p2_of_radius_cx (h_radius : P2cx.AtRadius) : P2 :=
  p2_of_pinned_cx (P2cx.pinned_of_radius h_radius)

/-- Assemble the frozen envelope from the signed estimate. -/
theorem p2_proof_cx (h_signed : P2cx.Signed) : P2 :=
  P2cx.p2_of_signed h_signed

end CritFPTAS.CA1V2J.P16.P16K
