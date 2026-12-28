import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Emit
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Blocks

/-! Construction, injectivity, surjectivity and contribution of each tuple. Source projection.md:134–169. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open AH.N.RD8S (slotL)

set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


variable {d : ℕ} (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
local notation "s₀" => (P7.slot0 hd)

def RowProduct (w : Word d x.t) (r : Replay d x.t) (js : List (Option ℕ))
    (bs : List (D4.Block d)) : Prop :=
      ∀ (f a : Rows d) (c : Choice x w r js), (∀ k, f (tag r k) = rowAt x w c k) →
        (∀ b ∈ bs, valid x w r f b) → linked bs f a →
        MP.GenL p x w (bs.map (D4.restrictTo L.block.g p.R r)) (batch hd L.block.g p r bs f a) →
        ∀ (σ : Finset x.V) (u φ : D8.Dart x → ℝ),
        let e := MP.place L x w (batch hd L.block.g p r bs f a)
        (∏ j : P7.Occ x e, rowAvg L p x w σ u φ e ((P7.ordered x e).get j)) =
          ∏ k : Inc r, optVal L p x w s₀ σ r u φ k (rowAt x w c k)

def buildWL {w : Word d x.t} {r : Replay d x.t} {js : List (Option ℕ)}
    (bs : List (D4.Block d)) (c : Choice x w r js) (π : Equiv.Perm (Jc x c)) :=
  batch hd L.block.g p r bs (asRows hd (rowAt x w c)) (asRows hd (wireAt x c π))

section Build
variable {w : Word d x.t} {r : Replay d x.t} {js : List (Option ℕ)}
  {bs : List (D4.Block d)}

theorem flatten_eq {g t : ℕ} {r : Replay d t} (H : Layout g r bs) {ks : List (Inc r)}
    (he : ks.map (tag r) = bs.flatMap tags) (a : Inc r → D4.Inc d) :
    (bs.flatMap tags).map (asRows hd a) = ks.map a := by
  rw [← he,List.map_map]
  exact List.map_congr_left (fun k _ => H.eval hd a k)

theorem build_inj (H : Layout L.block.g r bs) (hi : Function.Injective (ridOf x r))
    (a b : Σ c : Choice x w r js, Equiv.Perm (Jc x c))
    (he : buildWL hd L p x bs a.1 a.2 = buildWL hd L p x bs b.1 b.2) : a = b := by
  obtain ⟨ks,_,hall,hks⟩ := H.order
  have hrow := congrArg MP.rsOf he
  simp only [buildWL,rows_batch,flatten_eq hd H hks] at hrow
  refine recover x hi a b ?_
  exact funext fun k => List.map_inj_left.mp hrow k (hall k)

theorem build_surj (H : Layout L.block.g r bs) (hi : Function.Injective (ridOf x r))
    (hgen : ∀ {W}, W ∈ MP.SWL L p x w (bs.map (D4.restrictTo L.block.g p.R r)) ↔
      MP.GenL p x w (bs.map (D4.restrictTo L.block.g p.R r)) W)
    {W : List (D4.Frame d x.t)}
    (hm : W ∈ MP.SWL L p x w (bs.map (D4.restrictTo L.block.g p.R r)))
    (hs : slotsOf x (MP.place L x w W) = js)
    (hdart : (P7.Matrix.darts x (P7.matrixRows x (MP.place L x w W))).Nodup) :
    ∃ (c : Choice x w r js) (π : Equiv.Perm (Jc x c)), GoodCh x bs c π ∧
      W = buildWL hd L p x bs c π := by
  obtain ⟨ks,hnd,hall,hks⟩ := H.order
  obtain ⟨f,a,hv,ha,rfl,hcy⟩ := gen_out hd p x w H
    (hgen.mp hm)
  rw [slots_eq hd L p x w H hv ha] at hs
  obtain ⟨c,he,hroles⟩ := get_choice x w H hv hs
  have heq : (bs.flatMap tags).map f = ks.map (rowAt x w c) := by
    rw [← hks,List.map_map]; exact List.map_congr_left fun k _ => (he k).symm
  have hor : Arrows x c ks (a ∘ tag r) := by
    intro k
    rw [← heq,he]; exact ha _ (H.mem_iff.mpr ⟨k,rfl⟩)
  have hrs : MP.rsOf (batch hd L.block.g p r bs f a) = ks.map (a ∘ tag r) := by
    rw [rows_batch,← hks,List.map_map]
  obtain ⟨π,hgood,hπ⟩ := from_wire x c hall L hnd hi hrs hor hcy hdart hroles
  refine ⟨c,π,hgood,?_⟩
  unfold buildWL
  refine batch_congr hd p x ?_ ?_
  · intro z hz
    obtain ⟨k,rfl⟩ := H.mem_iff.mp hz
    exact (he k).symm.trans (H.eval hd (rowAt x w c) k).symm
  · intro z hz
    obtain ⟨k,rfl⟩ := H.mem_iff.mp hz
    exact (congrFun hπ k).trans (H.eval hd (wireAt x c π) k).symm

theorem build_props (H : Layout L.block.g r bs) (hi : Function.Injective (ridOf x r))
    (hgen : ∀ {W}, W ∈ MP.SWL L p x w (bs.map (D4.restrictTo L.block.g p.R r)) ↔
      MP.GenL p x w (bs.map (D4.restrictTo L.block.g p.R r)) W)
    (hp : RowProduct hd L p x w r js bs)
    (hjs : js ∈ P7.images x w r.src (words r.work))
    (σ : Finset x.V) (u φ : D8.Dart x → ℝ)
    (c : Choice x w r js) (π : Equiv.Perm (Jc x c)) (hc : GoodCh x bs c π) :
    let W := buildWL hd L p x bs c π
    let e := MP.place L x w W
    W ∈ MP.SWL L p x w (bs.map (D4.restrictTo L.block.g p.R r)) ∧
    slotsOf x e = js ∧ (P7.Matrix.darts x (P7.matrixRows x e)).Nodup ∧
    (e.map (P7.cycleSign x)).prod * P7.Matrix.factor L p x (P7.matrixRows x e) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * ((2 : ℂ) ^ (Jc x c).card)⁻¹ ∧
    (∏ j : P7.Occ x e, rowAvg L p x w σ u φ e ((P7.ordered x e).get j)) =
      ∏ k : Inc r, optVal L p x w s₀ σ r u φ k (rowAt x w c k) := by
  obtain ⟨ks,hnd,hall,hks⟩ := H.order
  let f := asRows hd (rowAt x w c)
  let a := asRows hd (wireAt x c π)
  let W := batch hd L.block.g p r bs f a
  have hsgn : ∀ F ∈ W, F.recd.base.sgn = F.hist.src.sign := by
    intro F hF
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hF
    rfl
  have hrs : MP.rsOf W = ks.map (wireAt x c π) :=
    (rows_batch hd L.block.g p r bs f a).trans (flatten_eq hd H hks _)
  obtain ⟨hcy,hdart,he⟩ := to_wire x c π hall L p hnd hi hrs hsgn hc
  have ha : linked bs f a := by
    intro z hz
    obtain ⟨k,rfl⟩ := H.mem_iff.mp hz
    unfold f a
    rw [flatten_eq hd H hks,H.eval hd (wireAt x c π),H.eval hd (rowAt x w c)]
    exact good_arrows x c π hall hc k
  have hf : ∀ k, f (tag r k) = rowAt x w c k := H.eval hd (rowAt x w c)
  obtain ⟨hv,hs⟩ := of_choice x w H c hc.2.1.1 hc.2.1.2 hjs hf
  have hm := gen_in hd p x w H hv ha hcy
  dsimp only [buildWL]
  exact ⟨hgen.mpr hm,
    (slots_eq hd L p x w H hv ha).trans hs,hdart,he,
    hp f a c hf hv ha hm σ u φ⟩

end Build

end CritFPTAS.CA1V2J.P7K.S6.G.CX
