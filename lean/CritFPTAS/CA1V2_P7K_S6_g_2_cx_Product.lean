import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7K_S6_g_I
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Rows
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Val

/-! Product of the pointwise row valuations. Source projection.md:134–169, placement.md:59. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (P7.slot0 hd)

namespace CX

theorem product_eq :
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ js : List (Option ℕ), ∀ bs ∈ D4.group (L₀).block.g r r.work [],
      ∀ (f a : Rows d) (c : Choice x w r js), (∀ k, f (tag r k) = rowAt x w c k) →
        (∀ b ∈ bs, valid x w r f b) → linked bs f a →
        MP.GenL p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)) (batch hd (L₀).block.g p r bs f a) →
        ∀ (σ : Finset x.V) (u φ : D8.Dart x → ℝ),
        let e := MP.place L₀ x w (batch hd (L₀).block.g p r bs f a)
        (∏ j : P7.Occ x e, rowAvg L₀ p x w σ u φ e ((P7.ordered x e).get j)) =
          ∏ k : Inc r, optVal L₀ p x w s₀ σ r u φ k (rowAt x w c k) := by
  intro hx w hw r hr js bs hbs f a c hf hv ha hm σ u φ
  classical
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have H := layout_of hd hx.1 hg hr hbs
  let W := batch hd (L₀).block.g p r bs f a
  let e := MP.place L₀ x w W
  let P (b) := D4.emit L₀ x w (D4.matrix W) (frame hd (L₀).block.g p r f a b)
  let v (k) := optVal L₀ p x w s₀ σ r u φ k (rowAt x w c k)
  let V := Function.extend (tag r) v (fun _ => (0 : ℂ))
  have he : e ∈ preL L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)) :=
    (MP.mem_preL L₀ p x w).mpr ⟨⟨W,hm,rfl⟩,obsRest_of_genL hd Q ε h p x w hx hr hbs hm⟩
  have hdel : P7.deliveries x w e = D0 x w r := deliveries hd L₀ p x w H hv ha
  have hrows (b) : D4.rows (P b).recd = (tags b).map a := rows_frame hd (L₀).block.g p r f a b
  have hmap : e = bs.map P := by
    unfold e MP.place W batch
    rw [List.map_map]; rfl
  have happ (b) (hb : b ∈ bs) (z) (hz : z ∈ tags b) :
      rowAvg L₀ p x w σ u φ e ((P b).recd, a z) = V z := by
    have hz' : z ∈ bs.flatMap tags := List.mem_flatMap.mpr ⟨b,hb,hz⟩
    obtain ⟨k,rfl⟩ := H.mem_iff.mp hz'
    have ho : ((P b).recd, a (tag r k)) ∈ P7.ordered x e := by
      refine List.mem_flatMap.mpr ⟨P b,by rw [hmap]; exact List.mem_map_of_mem hb,
        List.mem_map.mpr ⟨_,?_,rfl⟩⟩
      rw [hrows]; exact List.mem_map_of_mem hz
    obtain ⟨i,_,_,hi,_,_,hrec,_⟩ :=
      P7.R.altAgy.preL_row_geom hd Q ε h p x hx hw hr hbs he ho
    change D6.index x (P b).recd (a (tag r k)) = some i at hi
    change recombinable x w i (a (tag r k)) at hrec
    obtain ⟨t,o,j,heq⟩ := MP.arrowsPre_wire (ha _ hz')
    obtain ⟨ht,hem,hstop,hgap⟩ := read_eq hd Q ε h p x w hx hr hbs hv ha hm hb hz
    have hV : V (tag r k) = v k := H.inj.extend_apply v (fun _ => (0 : ℂ)) k
    rw [heq] at hi hrec
    rw [hV,heq]
    unfold v
    rw [← hf]
    unfold rowAvg optVal
    apply congrArg (SCCube.statusAvg _)
    funext pm
    exact val_eq L₀ p x w (etaOf L₀ p x σ pm u φ) (f (tag r k)) t o j i (D0 x w r)
      e (gapOf x r k) hdel ht hem hstop hgap hi hrec
  change (∏ j : P7.Occ x e, rowAvg L₀ p x w σ u φ e ((P7.ordered x e).get j)) = ∏ k, v k
  rw [MP.prod_occ]
  calc
    _ = ((bs.flatMap tags).map V).prod := by
      rw [List.flatMap_def,List.map_flatten,List.prod_flatten,List.map_map,List.map_map]
      conv_lhs => arg 1; arg 2; rw [hmap]
      rw [List.map_map]
      refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
      simp only [Function.comp_apply,hrows,List.map_map]
      exact congrArg List.prod (List.map_congr_left fun z hz => happ b hb z hz)
    _ = ∏ k, v k := by
      obtain ⟨ks,hnd,hall,hks⟩ := H.order
      have heq : V ∘ tag r = v := funext fun k => H.inj.extend_apply v (fun _ => (0 : ℂ)) k
      have hu : ks.toFinset = univ := by ext k; simp [hall k]
      rw [← hks,List.map_map,heq,← List.prod_toFinset v hnd,hu]

end CX

end CritFPTAS.CA1V2J.P7K.S6.G
