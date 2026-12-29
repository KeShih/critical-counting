import CritFPTAS.CA1V2_P7_alt_agy_R_K10_Cycles
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Options

/-! Wiring of a tuple and its unique cycle permutation. Source projection.md:134–169, adapted from CA1V2_P7_alt_agy_R_K10_Layout.lean:840–875. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


variable {d : ℕ} (x : Instc d)
open P7.R.altAgy (cyclesOK_of_perm cycleSign_prod_eq_perm_sign perm_of_cyclesOK)
/-- Matrix-incidence set of choice `c`. -/
def Jc {w : Word d x.t} {r : Replay d x.t} {js : List (Option ℕ)}
    (c : Choice x w r js) : Finset (Inc r) :=
  univ.filter fun k => isMatRow (rowAt x w c k) = true

open Classical in
/-- Wired row at incidence `k` under choice `c` and permutation `π` on `Jc c`. -/
def wireAt {w : Word d x.t} {r : Replay d x.t} {js : List (Option ℕ)}
    (c : Choice x w r js) (π : Equiv.Perm (Jc x c)) (k : Inc r) : D4.Inc d :=
  if hk : k ∈ Jc x c then
    let k' := (π ⟨k, hk⟩).1
    S6.MP.wire (some (wdOf x r k')) .mat (some (ridOf x r k')) (rowAt x w c k)
  else rowAt x w c k

/-- Admissibility predicate for `(c, π)` relative to grouping `bs`. -/
def GoodCh {w : Word d x.t} {r : Replay d x.t} {js : List (Option ℕ)}
    (bs : List (D4.Block d)) (c : Choice x w r js) (π : Equiv.Perm (Jc x c)) : Prop :=
  Adm (fun k => (optList x w r js k).length)
    (fun k o => isMatRow ((optList x w r js k).get o))
    (fun k o => outRow x ((optList x w r js k).get o))
    (fun k o => inRow x ((optList x w r js k).get o)) (Jc x c) π c ∧
  (roleOK x w bs c ∧ pairOKc x w c) ∧
  ∀ k (hk : k ∈ Jc x c), ¬ sameWd x r k (π ⟨k, hk⟩).1

variable {w : Word d x.t} {r : Replay d x.t} {js : List (Option ℕ)}
    {bs : List (D4.Block d)} (c : Choice x w r js) (π : Equiv.Perm (Jc x c))

theorem row_mem (k : Inc r) : rowAt x w c k ∈ optList x w r js k := List.get_mem _ _

theorem mat_iff (k : Inc r) : k ∈ Jc x c ↔ (rowAt x w c k).1.ch = .mat := by
  simp [Jc,isMatRow]

theorem wire_raw (k : Inc r) : MP.uw (wireAt x c π k) = rowAt x w c k := by
  obtain ⟨_,_,h1,h2,h3,_⟩ := opt_props x w k (row_mem x c k)
  unfold wireAt
  split <;> exact MP.uw_of_unw ⟨h1,h2,h3⟩

theorem recv (a : Jc x c) :
    (wireAt x c π a.1).2.rcv = some (ridOf x r (π a).1) := by
  rw [wireAt, dif_pos a.2]; rfl

theorem recover (hi : Function.Injective (ridOf x r))
    (a b : Σ c : Choice x w r js, Equiv.Perm (Jc x c))
    (he : wireAt x a.1 a.2 = wireAt x b.1 b.2) : a = b := by
  rcases a with ⟨c,π⟩
  rcases b with ⟨c',π'⟩
  have hc : c = c' := by
    funext k
    apply (List.Nodup.get_inj_iff (optList_nodup x w (js := js) k)).mp
    change rowAt x w c k = rowAt x w c' k
    rw [← wire_raw x c π, ← wire_raw x c' π']
    exact congrArg MP.uw (congrFun he k)
  subst c'
  have hp : π = π' := by
    ext a : 1
    apply Subtype.ext
    apply hi
    apply Option.some.inj
    rw [← recv x c π, ← recv x c π']
    exact congrArg (fun z : D4.Inc d => z.2.rcv) (congrFun he a.val)
  rw [hp]

variable {ks : List (Inc r)} (hall : ∀ k, k ∈ ks)

def Arrows (ks : List (Inc r)) (q : Inc r → D4.Inc d) :=
  ∀ k, q k ∈ arrowsPre (ks.map (rowAt x w c)) (rowAt x w c k)

include hall in
theorem good_arrows (h : GoodCh x bs c π) : Arrows x c ks (wireAt x c π) := by
  intro k
  unfold arrowsPre wireAt
  by_cases hk : k ∈ Jc x c
  · rw [if_pos ((mat_iff x c k).mp hk),dif_pos hk,List.mem_filterMap]
    let j := (π ⟨k,hk⟩).1
    have hj : j ∈ Jc x c := (π ⟨k,hk⟩).2
    have hk₁ := opt_props x w k (row_mem x c k)
    have hj₁ := opt_props x w j (row_mem x c j)
    obtain ⟨a,e,_,hio,_,hin⟩ := hk₁.2.2.2.2.2 ((mat_iff x c _).mp hk)
    obtain ⟨a',e',_,hio',hout,_⟩ := hj₁.2.2.2.2.2 ((mat_iff x c _).mp hj)
    refine ⟨rowAt x w c j,List.mem_map_of_mem (hall j), S1.matchInput_some.mpr
      ⟨_,_,_,_,hio,hio',?_,?_,?_⟩⟩
    · rw [hk₁.2.1,hj₁.2.1]
      exact fun he => h.2.2 k hk ⟨fun he' => adm_no_fixed x w h.1 ⟨k,hk⟩
        (Subtype.ext he'.symm),he⟩
    · rw [← hin, ← hout]; exact congrArg D4.dart (h.1.2.2 k hk)
    · simp only [hj₁.1,hj₁.2.1]; rfl
  · rw [if_neg (mt (mat_iff x c k).mpr hk),dif_neg hk]; exact List.mem_singleton_self _

theorem wire_ch (k : Inc r) : (wireAt x c π k).1.ch = (rowAt x w c k).1.ch := by
  unfold wireAt; split <;> rfl

theorem match_receiver (hi : Function.Injective (ridOf x r))
    {q : Inc r → D4.Inc d} (ha : Arrows x c ks q)
    (hr : ∀ a : Jc x c, (q a.val).2.rcv = some (ridOf x r (π a).val))
    (k : Inc r) (hk : k ∈ Jc x c) :
    q k = wireAt x c π k ∧
    inRow x (rowAt x w c k) = outRow x (rowAt x w c (π ⟨k,hk⟩).val) ∧
    ¬ sameWd x r k (π ⟨k,hk⟩).val := by
  have hk' := ha k
  rw [arrowsPre, if_pos ((mat_iff x c _).mp hk)] at hk'
  obtain ⟨z,hz,hm⟩ := List.mem_filterMap.mp hk'
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨a,e,a',e',hio,hio',hne,rfl,he⟩ := S1.matchInput_some.mp hm
  have hp := opt_props x w j (row_mem x c j)
  have hrc : (q k).2.rcv = some (ridOf x r (π ⟨k,hk⟩).val) := hr ⟨k,hk⟩
  have hj : j = (π ⟨k,hk⟩).val := by
    apply hi
    rw [← hp.1]
    rw [he] at hrc
    exact Option.some.inj hrc
  rw [wireAt, dif_pos hk]
  dsimp only
  rw [← hj]
  refine ⟨?_, ?_, ?_⟩
  · rw [he, ← hp.2.1, ← hp.1]; rfl
  · simp [inRow,outRow,hio,hio']
  · rw [(opt_props x w k (row_mem x c k)).2.1,hp.2.1] at hne
    exact fun h => hne h.2

def matKs (ks : List (Inc r)) := ks.filter fun k => isMatRow (rowAt x w c k)

theorem matrix_eq {W : List (D4.Frame d x.t)} {q : Inc r → D4.Inc d}
    (hrs : MP.rsOf W = ks.map q) (ha : Arrows x c ks q) :
    D4.matrix W = (matKs x c ks).map q := by
  change (MP.rsOf W).filter _ = _
  rw [hrs, List.filter_map]
  apply congrArg (List.map q)
  apply List.filter_congr
  intro k _
  obtain ⟨i,o,j,hj⟩ := MP.arrowsPre_wire (ha k)
  simp [isMatRow,hj,MP.wire, Function.comp_def]
  cases (rowAt x w c k).1.ch <;> rfl

variable (L : Plan d) (p : Par)

theorem darts_eq {W : List (D4.Frame d x.t)} {q : Inc r → D4.Inc d}
    (hrs : MP.rsOf W = ks.map q) (ha : Arrows x c ks q) :
    P7.Matrix.darts x (P7.matrixRows x (MP.place L x w W)) =
      (matKs x c ks).map (fun k => outRow x (rowAt x w c k)) := by
  have hm : P7.matrixRows x (MP.place L x w W) = (MP.rsOf W).map Prod.fst := by
    rw [MP.matrixRows_eq, MP.place, List.flatMap_map, MP.rsOf, List.map_flatMap]
    rfl
  rw [hm, hrs, P7.Matrix.darts, List.map_map,List.filterMap_map]
  have he : (fun k => if (q k).1.ch = .mat then some (outRow x (q k)) else none) =
      (fun k => if (rowAt x w c k).1.ch = .mat then some (outRow x (rowAt x w c k)) else none) := by
    funext k
    obtain ⟨i,o,j,hj⟩ := MP.arrowsPre_wire (ha k)
    rw [hj]; rfl
  exact (congrArg (fun f => ks.filterMap f) he).trans (MP.filterMap_ite ks _ _)

variable (hnd : ks.Nodup) (hi : Function.Injective (ridOf x r))

include hall hnd in
theorem matrix_data {W : List (D4.Frame d x.t)} {q : Inc r → D4.Inc d}
    (hrs : MP.rsOf W = ks.map q) (ha : Arrows x c ks q) :
    (D4.matrix W).length = Fintype.card (Jc x c) ∧
    (∀ a : Jc x c, q a.1 ∈ D4.matrix W) ∧
    (∀ z ∈ D4.matrix W, ∃ a : Jc x c, q a.1 = z) ∧
    (∀ a : Jc x c, (q a.1).2.rid = ridOf x r a.1) ∧
    (∀ a : Jc x c, (q a.1).1.ch = .mat) ∧
    ((P7.Matrix.darts x (P7.matrixRows x (MP.place L x w W))).Nodup ↔
      ∀ i ∈ Jc x c, ∀ j ∈ Jc x c, outRow x (rowAt x w c i) = outRow x (rowAt x w c j) → i = j) := by
  have hk (k : Inc r) : k ∈ matKs x c ks ↔ k ∈ Jc x c := by simp [matKs, Jc, hall k]
  have hmk : (matKs x c ks).Nodup := hnd.filter _
  rw [darts_eq x c L hrs ha, matrix_eq x c hrs ha]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [List.length_map, ← List.toFinset_card_of_nodup hmk, Fintype.card_coe]
    congr 1; ext k; simp [hk]
  · exact fun a => List.mem_map_of_mem ((hk _).mpr a.2)
  · intro z hz
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hz
    exact ⟨⟨k,(hk _).mp hk'⟩,rfl⟩
  · intro a
    obtain ⟨i,o,j,hj⟩ := MP.arrowsPre_wire (ha a.1)
    rw [hj]; exact (opt_props x w a.1 (row_mem x c a.1)).1
  · intro a
    obtain ⟨i,o,j,hj⟩ := MP.arrowsPre_wire (ha a.1)
    rw [hj]; exact (mat_iff x c a.1).mp a.2
  · rw [List.nodup_map_iff_inj_on hmk]
    simp only [hk]


include hall hnd hi in
theorem from_wire {W : List (D4.Frame d x.t)} {q : Inc r → D4.Inc d}
    (hrs : MP.rsOf W = ks.map q) (ha : Arrows x c ks q)
    (hcy : D4.cyclesOK (D4.matrix W))
    (hdart : (P7.Matrix.darts x (P7.matrixRows x (MP.place L x w W))).Nodup)
    (hroles : roleOK x w bs c ∧ pairOKc x w c) :
    ∃ π : Equiv.Perm (Jc x c), GoodCh x bs c π ∧ q = wireAt x c π := by
  obtain ⟨hl,hm,hs,hr,_,hd⟩ := matrix_data x c hall L hnd hrs ha
  have hid : Function.Injective (fun a : Jc x c => ridOf x r a.val) :=
    fun _ _ h => Subtype.ext (hi h)
  obtain ⟨π,⟨_,hπ⟩,_⟩ := perm_of_cyclesOK hcy hl hid hm hs hr
  have hp := match_receiver x c π hi ha hπ
  refine ⟨π, ⟨⟨fun k => by rw [Jc,Finset.mem_filter]; exact and_iff_right (mem_univ _), hd.mp hdart, fun k hk => (hp k hk).2.1⟩,
    hroles, fun k hk => (hp k hk).2.2⟩, ?_⟩
  funext k
  by_cases h : k ∈ Jc x c
  · exact (hp k h).1
  · have hq := ha k
    rw [arrowsPre, if_neg (mt (mat_iff x c k).mpr h), List.mem_singleton] at hq
    rw [wireAt,dif_neg h]; exact hq

include hall hnd hi in
theorem to_wire {W : List (D4.Frame d x.t)}
    (hrs : MP.rsOf W = ks.map (wireAt x c π))
    (hsgn : ∀ F ∈ W, F.recd.base.sgn = F.hist.src.sign)
    (h : GoodCh x bs c π) :
    D4.cyclesOK (D4.matrix W) ∧
    (P7.Matrix.darts x (P7.matrixRows x (MP.place L x w W))).Nodup ∧
    ((MP.place L x w W).map (P7.cycleSign x)).prod *
        P7.Matrix.factor L p x (P7.matrixRows x (MP.place L x w W)) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * ((2 : ℂ) ^ (Jc x c).card)⁻¹ := by
  have ha := good_arrows x c π hall h
  obtain ⟨hl,hm,hs,hr,hmat,hd⟩ := matrix_data x c hall L hnd hrs ha
  have hid : Function.Injective (fun a : Jc x c => ridOf x r a.val) :=
    fun _ _ he => Subtype.ext (hi he)
  have hn : ((D4.matrix W).map fun z => z.2.rid).Nodup := by
    rw [matrix_eq x c hrs ha,List.map_map]
    have he : (fun z : D4.Inc d => z.2.rid) ∘ wireAt x c π = ridOf x r := by
      funext k
      obtain ⟨i,o,j,hj⟩ := MP.arrowsPre_wire (ha k)
      rw [Function.comp_apply,hj]; exact (opt_props x w k (row_mem x c k)).1
    rw [he]; exact (hnd.filter _).map hi
  have hfix := adm_no_fixed x w h.1
  have hrc := recv x c π
  have ho : Function.Injective (fun a : Jc x c => (wireAt x c π a.1).1.matIO.map Prod.fst) := by
    intro a b he
    apply Subtype.ext
    apply h.1.2.1 _ a.2 _ b.2
    have haux (k : Inc r) :
        (wireAt x c π k).1.matIO.map Prod.fst = (rowAt x w c k).1.matIO.map Prod.fst := by
      unfold wireAt; split <;> rfl
    change (wireAt x c π a.1).1.matIO.map Prod.fst =
      (wireAt x c π b.1).1.matIO.map Prod.fst at he
    rw [haux,haux] at he
    change outRow x (rowAt x w c a.1) = outRow x (rowAt x w c b.1)
    unfold outRow
    cases ha' : (rowAt x w c a.1).1.matIO <;> cases hb' : (rowAt x w c b.1).1.matIO <;>
      simp [ha',hb'] at he ⊢
    rw [he]
  have hnd' := hd.mpr h.1.2.1
  refine ⟨cyclesOK_of_perm hn hl hid hm hs hr hfix hrc ho,hnd',?_⟩
  have hsign := cycleSign_prod_eq_perm_sign (t := x.t) L x w W hsgn hn hl hid hm hs hr hmat hfix hrc
  rw [P7.Matrix.factor_eq,if_pos hnd',darts_eq x c L hrs ha,List.length_map]
  rw [matrix_eq x c hrs ha,List.length_map,Fintype.card_coe] at hl
  rw [hl,one_div]
  exact congrArg (· * _) hsign

end CritFPTAS.CA1V2J.P7K.S6.G.CX
