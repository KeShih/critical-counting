import CritFPTAS.CA1V2_P16K3_ReqLayout
import CritFPTAS.CA1V2_P16K3_ReqStopFibre

/-! Extract the ReqLayout.active stop product from the actual ordered row product.
The remaining rows include every deformation and every terminal row. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx D2 D3 D4 P7K.S1
open ReqLayout (front links links_length listEntries entry code)
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 4096

variable {d m t : ℕ}
def selected (e : P7.Entry d) : Bool :=
  decide (e.2.1.ch = .stop) && ReqLayout.live e

section Placement
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hist : List (Replay d x.t)}

private theorem wire_parts {ds : List (Declaration x.V)} {rs f b ys : List (Inc d)}
    (hf : ∀ q ∈ f, q.1.ch = .stop)
    (hy : ys ∈ product ((f ++ b).map (arrows x w ds rs))) :
    ∃ zs, ys = f ++ zs ∧ zs ∈ product (b.map (arrows x w ds rs)) := by
  induction f generalizing ys with
  | nil =>
    rw [List.nil_append] at hy
    exact ⟨ys,rfl,hy⟩
  | cons q f ih =>
    have he : arrows x w ds rs q = [q] := by simp [arrows,hf _ List.mem_cons_self,demand]
    rw [List.cons_append,List.map_cons,he,product,List.flatMap_singleton] at hy
    obtain ⟨ys0,hy0,rfl⟩ := List.mem_map.mp hy
    obtain ⟨zs,rfl,hz⟩ := ih (fun y h => hf y (List.mem_cons_of_mem _ h)) hy0
    exact ⟨zs,rfl,hz⟩

private theorem select_front (I : IRec2 d) (f b : List (Inc d))
    (hf : ∀ q ∈ f, q.1.ch = .stop) (hb : ∀ q ∈ b, q.1.ch ≠ .stop) :
    (((f ++ b).map (I,·)).filter selected) = ((f.map (I,·)).filter ReqLayout.live) := by
  have hy : (b.map (I,·)).filter selected = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    simp [selected,hb q hq]
  rw [List.map_append, List.filter_append, hy, List.append_nil]
  refine List.filter_congr fun e he => ?_
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  simp [selected,hf q hq]

theorem selected_part (hc : c ∈ decorate L p x w hist) {I : Part d x.t} (hI : I ∈ c) :
    ((D4.rows I.recd).map (I.recd,·)).filter selected =
      ((front I).map (I.recd,·)).filter ReqLayout.live := by
  obtain ⟨fs,ws,hf,hw,_,rfl⟩ := mem_decorate.mp hc
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hW⟩ := P7K.S3w.forall₂_mem hw hW
  obtain ⟨r,_,hF⟩ := P7K.S3w.forall₂_mem hf hF
  obtain ⟨s,_,fr,hfr,b,hb,rfl⟩ := mem_frames.mp hF
  obtain ⟨qs,hq,rfl⟩ := mem_wire.mp hW
  dsimp only at hq
  rw [rows_project] at hq
  obtain ⟨zs,rfl,hz⟩ := wire_parts (stop_of_front hfr) hq
  have hback : ∀ q ∈ zs, q.1.ch ≠ .stop := by
    intro q hq
    obtain ⟨o,ho,har⟩ := P7.component_mem hz hq
    exact fun he => P7K.S4c.back_not_stop hb ho ((P7K.S3w.arrows_same har).ch.symm.trans he)
  have hf' : List.Forall₂ (fun ij q => q ∈ stopped L x w ij) (links r) fr :=
    List.forall₂_map_left_iff.mp (mem_product.mp hfr)
  have hlen : (stretch r).length = fr.length := (links_length r).symm.trans hf'.length_eq
  let J := D4.project (skeleton p.R r s) (fr ++ zs)
  have hr : D4.rows J = fr ++ zs := rows_project (skeleton p.R r s) _
  have hall (I : IRec2 d) : ((D4.rows J).map (I,·)).filter selected =
      (((D4.rows J).take (stretch r).length).map (I,·)).filter ReqLayout.live := by
    rw [hr,hlen,List.take_left]
    exact select_front _ fr zs (stop_of_front hfr) hback
  exact hall _

theorem selected_ordered (hc : c ∈ decorate L p x w hist) :
    (P7.ordered x c).filter selected = ReqLayout.active c := by
  suffices ∀ l : List (Part d x.t), l ⊆ c → (P7.ordered x l).filter selected = ReqLayout.active l
    from this c (List.Subset.refl _)
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons I l ih =>
    intro hl
    specialize ih (fun J hJ => hl (List.mem_cons_of_mem _ hJ))
    unfold P7.ordered ReqLayout.active ReqLayout.listEntries at ih ⊢
    rw [List.flatMap_cons,List.filter_append,List.flatMap_cons,List.filter_append,ih,
      selected_part hc (hl List.mem_cons_self)]

end Placement

private theorem chosen_prod (l : List (P7.Entry d)) (f : P7.Entry d → ℝ) :
    (∏ i : Fin l.length, if selected (l.get i) then f (l.get i) else 1) =
      ((l.filter selected).map f).prod := by
  let F := fun e : P7.Entry d => if selected e then f e else 1
  have h (r : List (P7.Entry d)) : (r.map F).prod = ((r.filter selected).map f).prod := by
    induction r with
    | nil => simp
    | cons e es ih =>
      cases hs : selected e <;> simp only [F,hs,List.map_cons,List.prod_cons,
        List.filter_cons,Bool.false_eq_true,if_true,if_false,one_mul] at ih ⊢ <;> rw [ih]
  rw [← h l, ← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
  rfl

theorem product_split {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hist : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w hist) (f : P7.Entry d → ℝ) (v : P7.Occ x c → ℝ)
    (hv : ∀ o : P7.Occ x c, selected ((P7.ordered x c).get o) →
      v o = f ((P7.ordered x c).get o)) :
    (∏ o, v o) = ((ReqLayout.active c).map f).prod *
      ∏ o : P7.Occ x c, if selected ((P7.ordered x c).get o) then 1 else v o := by
  rw [← selected_ordered hc, ← chosen_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases he : selected ((P7.ordered x c).get i)
  · rw [if_pos he, if_pos he, mul_one, hv i he]
  · rw [if_neg he, if_neg he, one_mul]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "G₀" => (Comp hd Q ε h p x w)
local notation "W₀" => (raised hd Q ε h p x w η H)

def activeProduct (c : List (Part d x.t)) : ℝ := ((ReqLayout.active c).map W₀).prod

theorem activeProduct_nn (c : List (Part d x.t)) : 0 ≤ activeProduct hd Q ε h p x w η H c := by
  unfold activeProduct
  rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
  exact prod_nonneg fun _ _ => raised_nn ..

def totalGap (l : List (Part d t)) := ∑ i : Fin (ReqLayout.active l).length,
  (ReqLayout.query ((ReqLayout.active l).get i)).2

variable (hx : OK (plan hd Q ε h).K ε p x) (α : ℝ)
local notation "β₀" => (ReqLayout.branch hd Q ε h p x w hx)
local notation "c₀" => (fun γ : G₀ => List.get C₀ (Subtype.val γ))
local notation "H₀" => (charge hd Q ε h p x w η α)
local notation "B₀" => (activeProduct hd Q ε h p x w η H₀)
local notation "M₀" => (mark hd Q ε h p x w η α)
local notation "θ₀" => (Stop.price hd ε)
local notation "T₀" => (tag hd Q ε h p x w η H₀)
local notation "u₀" => (menuRate hd ε h α)

private theorem active_general {X : Type} (f : X → List (Part d x.t)) (R : X → X → Prop)
    (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (s : Finset X) (ref : X)
    (hfix : ∀ γ ∈ s, R γ ref) (href : R ref ref)
    (hcode : Set.InjOn (fun γ => code (f ref) (f γ)) (s : Set X))
    (hdec : ∀ y, f y ∈ decorate L₀ p x w ((f y).map Part.hist))
    (hsort : ∀ y, ∀ I ∈ f y, ReqLayout.sorted x I.hist)
    (hQ : ∀ {y z}, R y z → (ReqLayout.active (f y)).map ReqLayout.query =
        (ReqLayout.active (f z)).map ReqLayout.query)
    {A : ℝ} (hA : 0 < A)
    (ha : 1 ≤ A ∨ ((∀ e ∈ ReqLayout.active (f ref), M₀ (issuer x e) ≤ A) ∧
      ∀ γ ∈ s, ∃ i, code (f ref) (f γ) i ≠ CTerm.static)) :
    (∑ γ ∈ s, B₀ (f γ)) ≤
      A * (u₀ ^ (ReqLayout.active (f ref)).length * θ₀ ^ totalGap (f ref)) := by
  have hlen {y z} (he : R y z) : (ReqLayout.active (f y)).length = (ReqLayout.active (f z)).length := by
    simpa only [List.length_map] using congrArg List.length (hQ he)
  have hdata := ReqLayout.menu_general hd Q ε h p x w f R hdec hsort hQ ref
  choose j g S hspec using hdata
  let N := Fin (ReqLayout.active (f ref)).length
  let code' := fun γ : X => code (f ref) (f γ)
  let J := fun (γ : X) (i : N) => (entry (f ref) (f γ) i).1
  have he (i : N) : (entry (f ref) (f ref) i).2.1.pos = (j i).val := by
    rw [((hspec i).2.2 ref href).1]
    rfl
  have hq (i : N) : ReqLayout.query (entry (f ref) (f ref) i) =
      ReqLayout.query ((ReqLayout.active (f ref)).get i) :=
    ReqLayout.entry_query _ _ rfl i
  have hg (i : N) : g i = (ReqLayout.query ((ReqLayout.active (f ref)).get i)).2 := by
    rw [← hq i, ReqLayout.query]
    dsimp only
    rw [he]
    exact ((hspec i).2.2 ref href).2.1.symm

  have hmark : 1 ≤ A ∨ ((∀ i, M₀ (j i).castSucc ≤ A) ∧ ∀ γ ∈ s, ∃ i, code' γ i ≠ .static) := by
    refine ha.imp_right fun ⟨hm,hb⟩ => ⟨fun i => ?_,hb⟩
    have hp : ((ReqLayout.active (f ref)).get i).2.1.pos = (j i).val :=
      (congrArg Prod.fst (hq i)).symm.trans (he i)
    rw [← issuer_eq x (e := (ReqLayout.active (f ref)).get i) hp]
    exact hm _ (List.get_mem _ _)
  have hsum := fibre hd Q ε h p x w η α hα hw hs s code' J j g S
    hcode
    (fun γ hγ i => ((hspec i).2.2 γ (hfix γ hγ)).2.2)
    (fun γ hγ i => ((hspec i).2.2 γ (hfix γ hγ)).2.1)
    (fun i => ⟨(hspec i).1,(hspec i).2.1⟩) hA hmark
  refine le_trans (le_of_eq ?_) (hsum.trans_eq ?_)
  · refine sum_congr rfl fun γ hγ => ?_
    rw [activeProduct, ← ReqLayout.entries_eq (f ref) (f γ)
      (hlen (hfix γ hγ)), List.map_ofFn, Fin.prod_ofFn]
    refine prod_congr rfl fun i _ => ?_
    let e := entry (f ref) (f γ) i
    have hi := (hspec i).2.2 γ (hfix γ hγ)
    have hentry : e = (J γ i, LinkForm.stopRow x w (j i) (code' γ i)) :=
      Prod.ext rfl hi.1
    have hmem : code' γ i ∈ menu (g i) (S i) := hi.2.2
    exact (congrArg (raised hd Q ε h p x w η H₀) hentry).trans
      (raised_tag hd Q ε h p x w η H₀ (J γ i) (j i) hmem)
  · rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
    rw [show (∑ i, g i) = totalGap (f ref) from sum_congr rfl (fun i _ => hg i)]

/-- Sum over any set of genuine required components with fixed histories,
terminal choices and deformation positions. -/
theorem branch_active (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (s : Finset G₀) (ref : G₀)
    (hfix : ∀ γ ∈ s, β₀ γ = β₀ ref) {A : ℝ} (hA : 0 < A)
    (ha : 1 ≤ A ∨ ((∀ e ∈ ReqLayout.active (c₀ ref), M₀ (issuer x e) ≤ A) ∧
      ∀ γ ∈ s, ∃ i, code (c₀ ref) (c₀ γ) i ≠ CTerm.static)) :
    (∑ γ ∈ s, B₀ (c₀ γ)) ≤
      A * (u₀ ^ (ReqLayout.active (c₀ ref)).length * θ₀ ^ totalGap (c₀ ref)) := by
  exact active_general hd Q ε h p x w η α c₀ (fun y z => β₀ y = β₀ z) hα hw hs s ref
    hfix rfl (ReqLayout.code_injective hd Q ε h p x w hx s ref hfix)
    (ReqLayout.decorated hd Q ε h p x w hx) (ReqLayout.arranged hd Q ε h p x w hx)
    (fun {y z} he => ReqLayout.same_queries hd Q ε h p x w hx (γ := y) (β := z) he) hA ha

end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
end
