import CritFPTAS.CA1V2_P7_alt_kimi_Fibres
import CritFPTAS.CA1V2_P16K3_LinkCode
import CritFPTAS.CA1V2_P7K_S4_c_StopRow
import CritFPTAS.CA1V2_P16K3_WallBegin
import CritFPTAS.CA1V2_P7K_S3w_Struct
import CritFPTAS.CA1V2_P7K_S4_b_Walls

/-! Counting D3 layouts before choosing the D4 menus. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLayout
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D2 D3 D4 P3 P3.Cut P21.Path P21.Slice Spread
open private P21.Path.moved from CritFPTAS.CA1V2_P21_Path
open private altAgy.W2.defaultRho' from CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m t g : ℕ}

theorem group_length (a : Replay d t) (xs : List (Item d)) (ws : List (WWord d)) :
    (group g a xs ws).length ≤ 2 ^ (words xs).length := by
  induction xs generalizing ws with
  | nil =>
    simp only [group]
    split <;> simp [words]
  | cons x xs ih =>
    cases x with
    | ob lo hi att =>
      simpa [group, words] using ih []
    | wd u =>
      rw [group]
      split
      · exact Nat.zero_le _
      simp only [words, List.filterMap_cons, List.length_cons, pow_succ, Nat.mul_two] at ih ⊢
      split
      · rw [List.length_append, List.length_map]
        exact Nat.add_le_add (ih []) (ih _)
      · rw [List.length_map]
        exact (ih []).trans (Nat.le_add_right _ _)

theorem words_le_pot (xs : List (Item d)) : (words xs).length ≤ pot xs := by
  induction xs with
  | nil => simp [words, pot]
  | cons x xs ih =>
    cases x <;> simp [words, pot, Item.free, Item.unf] at ih ⊢ <;> omega

theorem route_pot {xs ys : List (Item d)} {q : List (P21.Path.Choice d)}
    (h : Route g xs q ys) : pot ys ≤ pot xs := by
  induction h with
  | nil => exact le_rfl
  | cons hm _ ih => exact ih.trans (P21.Path.moved (branch_mem hm)).2.le

def slotsUsed (a : Replay d t) : ℕ := (stretch a).length + (terminal a).free

theorem block_slots (R : ℕ) (a : Replay d t) (bs : List (Block d)) :
    ((bs.map (restrictTo g R a)).map slotsUsed).sum = (words (bs.flatMap Block.work)).length := by
  have he (b : Block d) : slotsUsed (restrictTo g R a b) = (words b.work).length := by
    rw [slotsUsed,P7K.S3w.restrict_stretch,P7K.S3w.restrict_terminal]
    cases hb : b.terminal <;>
      simp [Block.work, hb, Item.free, words,List.filterMap_append,List.filterMap_map]
  have hw (xs ys : List (Item d)) : words (xs ++ ys) = words xs ++ words ys :=
    List.filterMap_append
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons,List.map_cons,List.sum_cons,he,ih,List.flatMap_cons,hw,
      List.length_append]

theorem time_eq (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ) (i : P21.Path.Index d x.t) :
    WallRun.time (replayAt L p x P i) = duration i.2 := by
  unfold WallRun.time replayAt
  rw [perform_steps,show (start L p x P i.1.src).steps = [] from rfl,List.nil_append,
    List.map_map,duration]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp_def,WallRun.hours,Move.record,List.map_map]
  rfl

theorem step_sum {bs : List (Block d)} (hs : (bs.map Block.span).Pairwise
    (fun u z => u.2 + g < z.1)) (e : Step) :
    (bs.map (fun b => if inside b.span e.origin then WallRun.hours e else 0)).sum =
      if ∃ b ∈ bs, inside b.span e.origin = true then WallRun.hours e else 0 := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    simp only [List.map_cons,List.sum_cons,ih ht,List.mem_cons,or_and_right,
      exists_or,exists_eq_left]
    by_cases h : inside b.span e.origin = true
    · have hn : ¬ ∃ b' ∈ bs, inside b'.span e.origin = true := by
        rintro ⟨b',hb',he⟩
        have hlt := hh _ (List.mem_map_of_mem hb')
        simp only [inside,decide_eq_true_eq] at h he
        omega
      simp [h,hn]
    · simp [h]

theorem time_sum (R : ℕ) (a : Replay d t) {bs : List (Block d)}
    (hs : (bs.map Block.span).Pairwise (fun u z => u.2 + g < z.1))
    (hc : ∀ e ∈ a.steps, ∃ b ∈ bs, inside b.span e.origin = true) :
    ((bs.map (restrictTo g R a)).map WallRun.time).sum = WallRun.time a := by
  let cost (ss : List Step) (b : Block d) :=
    ((ss.filter fun e => inside b.span e.origin).map WallRun.hours).sum
  suffices ∀ ss : List Step, (∀ e ∈ ss, ∃ b ∈ bs, inside b.span e.origin = true) →
      (bs.map (cost ss)).sum = (ss.map WallRun.hours).sum by
    rw [List.map_map]
    exact this a.steps hc
  intro ss
  induction ss with
  | nil => simp [cost]
  | cons e ss ih =>
    intro hh
    rw [List.map_cons,List.sum_cons, ← ih (fun z hz => hh z (List.mem_cons_of_mem _ hz))]
    have he := step_sum hs e
    rw [if_pos (hh _ List.mem_cons_self)] at he
    rw [← he]
    clear hs hc he hh ih
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      simp only [cost,List.filter_cons]
      split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega

section Components
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permanents x.P w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "E₀" => (P1.ePl hd Q ε h p x w hx)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)

abbrev Shape (d t : ℕ) := P21.Path.Index d t × List (Replay d t)
def layout (γ : Ω₀) : Shape d x.t := ((E₀ γ.1).1.1, ((C₀).get γ.1).map Part.hist)
local notation "Λ₀" => (layout hd Q ε h p x w hx)

theorem source_grade (hw : x.P.live w) (γ : Ω₀) :
    n₀ γ = altCodex2.degree p.R (Λ₀ γ).1.1.src := by
  obtain ⟨ht,hb⟩ := Unmarked.tag_spec hd Q ε h p x w hx γ
  have ha := (P7.placement_grade p x hd Q ε h hx w hw (P21.Slice.final_mem ht) hb).1
  rw [P21.Slice.source_eq] at ha
  exact congrArg altAgy.degTotal ha

theorem replay_bound (hw : x.P.live w) (γ : Ω₀) :
    let a := replayAt L₀ p x P₀ (Λ₀ γ).1
    (words a.work).length ≤ 2 * n₀ γ := by
  obtain ⟨ht,_⟩ := Unmarked.tag_spec hd Q ε h p x w hx γ
  obtain ⟨hsrc,ys,hr,_⟩ := (mem_indices L₀ p x P₀).mp ht
  have hh : (replayAt L₀ p x P₀ (Λ₀ γ).1).work = ys :=
    hr.work (a := start L₀ p x P₀ (Λ₀ γ).1.1.src) P₀
  dsimp only
  rw [hh]
  exact (words_le_pot _).trans ((route_pot hr).trans
    (start_bound p x w hx.1 (P1.g_two hd Q ε h) hsrc.mem
      (source_grade hd Q ε h p x w hx hw γ).ge).2.1)

theorem accounting (hw : x.P.live w) (γ : Ω₀) :
    ((Λ₀ γ).2.map slotsUsed).sum ≤ 2 * n₀ γ ∧
      ((Λ₀ γ).2.map WallRun.time).sum = duration (Λ₀ γ).1.2 ∧
      ∀ r ∈ (Λ₀ γ).2, ∀ lo hi att, terminal r = .ob lo hi att →
        hi + 1 - lo ≤ allowance (L₀).block.g (n₀ γ) + duration (Λ₀ γ).1.2 + 1 := by
  let i := (Λ₀ γ).1
  let a := replayAt L₀ p x P₀ i
  obtain ⟨ht,hc⟩ := Unmarked.tag_spec hd Q ε h p x w hx γ
  obtain ⟨bs,hbs,he⟩ := P21.Occurrence.layout_of_split (perm_bound x w) ht (List.mem_filter.mp hc).1
  have hhist : (Λ₀ γ).2 = bs.map (restrictTo (L₀).block.g p.R a) := he
  rw [hhist]
  have ha : a ∈ finals L₀ p x P₀ := P21.Slice.final_mem ht
  have ha' : a ∈ P3.layer L₀ p x w (rounds L₀ p x P₀) := ha
  have hg := P1.g_two hd Q ε h
  obtain ⟨l,hl,_⟩ := P3.layer_replay Q L₀ p x w (altAgy.W2.defaultRho' Q x) (rounds L₀ p x P₀) ha
  have A := P7.Shuffle.allocate hd hx.1 hg Q (altAgy.W2.defaultRho' Q x) ha hl hbs
  refine ⟨?_,?_,?_⟩
  · rw [block_slots,A.free,A.full]
    exact replay_bound hd Q ε h p x w hx hw γ
  · refine (time_sum _ _ A.sorted ?_).trans (time_eq L₀ p x P₀ i)
    have hcov := A.covers_work hd hx.1 hg ha hbs
    obtain ⟨hsrc,ys,hr,_⟩ := (mem_indices L₀ p x P₀).mp ht
    have h₀ : start L₀ p x P₀ i.1.src ∈ P3.layer L₀ p x w 0 :=
      List.mem_map.mpr ⟨_, hsrc.mem,rfl⟩
    have hreach := altAgy.W2.route_steps_covered hd hx.1 hg h₀ hr hcov
    intro e he
    change e ∈ (perform (L₀).block.g P₀ (start L₀ p x P₀ i.1.src) i.2).steps at he
    rw [perform_steps,show (start L₀ p x P₀ i.1.src).steps = [] from rfl,List.nil_append] at he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    exact hreach u hu
  · intro r hr lo hi att hterm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    rw [P7K.S3w.restrict_terminal] at hterm
    obtain ⟨l',r',att',stop,_,hz,_⟩ := P7K.S4.wall_terminal _ _ _ hbs b hb lo hi att hterm
    have hh : hi + 1 - lo ≤ allowance (L₀).block.g (altCodex2.degree p.R a.src) +
        WallRun.time a + 1 := wall_width hd p x L₀ w hx.1 hg ha' hz
    unfold a at hh
    rw [P21.Slice.source_eq,time_eq] at hh
    rw [source_grade hd Q ε h p x w hx hw]
    exact hh


theorem card_bound {α β : Type} [DecidableEq β] (A : Finset α) (f : α → β) {B C : ℝ}
    (hB : ((A.image f).card : ℝ) ≤ B) (hC : 0 ≤ C)
    (hf : ∀ y ∈ A.image f, ((A.filter (fun x => f x = y)).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ B * C := by
  rw [show (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) by simp, ← sum_fiberwise_of_maps_to
    (g := f) (t := A.image f) (fun x hx => mem_image_of_mem f hx)]
  refine le_trans (sum_le_sum (f := fun y => ∑ _ ∈ A.filter (fun x => f x = y), (1:ℝ))
    (g := fun _ => C) fun y hy => ?_) ?_
  · simpa using hf y hy
  · simpa using mul_le_mul_of_nonneg_right hB hC

def pathBound (d g k T : ℕ) (q : ℝ) :=
  routeCap d q ^ (2*k) * q⁻¹ ^ allowance g k * (q⁻¹ ^ 2)^T

theorem pathBound_nn (d g k T : ℕ) {q : ℝ} (hq : 0 < q) :
    0 ≤ pathBound d g k T q := by
  have hcap : 0 ≤ routeCap d q := zero_le_one.trans (le_max_left _ _)
  unfold pathBound
  positivity

theorem count (hw : x.P.live w) {q δ : ℝ} (hq : 0 < q) (hh : q < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (V : Finset ℕ) (k T : ℕ) (s : Finset Ω₀)
    (hs : ∀ γ ∈ s, n₀ γ ≤ k ∧ duration (Λ₀ γ).1.2 ≤ T ∧
      D2.support p.R (Λ₀ γ).1.1.src ⊆ V) :
    ((s.image Λ₀).card : ℝ) ≤
      (2 * (sourceRate d / δ)^(2*k) * (1+δ)^V.card) *
        pathBound d (L₀).block.g k T q * (2:ℝ)^(2*k) := by
  let A := (s.image Λ₀).image Prod.fst
  let src (i : P21.Path.Index d x.t) := i.1.src
  have hspec : ∀ i ∈ A, i ∈ indices L₀ p x P₀ ∧
      altCodex2.degree p.R (src i) ≤ k ∧ duration i.2 ≤ T ∧ D2.support p.R (src i) ⊆ V := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨hk,ht,hv⟩ := hs γ hγ
    rw [source_grade hd Q ε h p x w hx hw γ] at hk
    exact ⟨(Unmarked.tag_spec hd Q ε h p x w hx γ).1,hk,ht,hv⟩
  refine card_bound _ Prod.fst ?_ (by positivity) ?_
  · refine card_bound A src (source_sparse hx.1 hδ hδ' (k := k) V ?_)
      (pathBound_nn d (L₀).block.g k T hq) ?_
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hm,hk,_,hv⟩ := hspec i hi
      exact ⟨((mem_indices L₀ p x P₀).mp hm).1.mem,hk,hv⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hm,hk,_⟩ := hspec i hi
      let B := A.filter (fun j => src j = src i)
      have hinj : Set.InjOn Prod.snd (B : Set (P21.Path.Index d x.t)) := by
        intro j hj l hl he
        exact Prod.ext (altAgy.W2.recipe_src_injective
          ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)) he
      change (B.card : ℝ) ≤ _
      rw [← card_image_of_injOn hinj]
      apply bounded_initial p x w hd hx.1 (P1.g_two hd Q ε h) hq hh
        ((mem_indices L₀ p x P₀).mp hm).1.mem hk (rounds L₀ p x P₀) T
      intro path hpath
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hpath
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      obtain ⟨hmj,_,ht,_⟩ := hspec j hj
      have heq : j.1 = i.1 := altAgy.W2.recipe_src_injective hij
      refine ⟨?_,ht⟩
      rw [← heq]
      obtain ⟨r,hr,hj'⟩ := List.mem_flatMap.mp hmj
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj'
      exact hq
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    let i := (Λ₀ γ).1
    let a := replayAt L₀ p x P₀ i
    let f (bs : List (Block d)) := (i,bs.map (restrictTo (L₀).block.g p.R a))
    have hsub : (s.image Λ₀).filter (fun z => z.1 = i) ⊆
        ((group (L₀).block.g a a.work []).map f).toFinset := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨β,_,rfl⟩ := mem_image.mp hz
      obtain ⟨ht,hc⟩ := Unmarked.tag_spec hd Q ε h p x w hx β
      obtain ⟨bs,hbs,hb⟩ := P21.Occurrence.layout_of_split (perm_bound x w) ht
        (List.mem_filter.mp hc).1
      have hr : replayAt L₀ p x P₀ (E₀ β.1).1.1 = a := congrArg (replayAt L₀ p x P₀) he
      rw [hr] at hbs hb
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨bs,hbs,Prod.ext he.symm (Eq.symm hb)⟩)
    have hn : (words a.work).length ≤ 2 * k :=
      (replay_bound hd Q ε h p x w hx hw γ).trans (Nat.mul_le_mul_left _ (hs γ hγ).1)
    have hcard := (card_le_card hsub).trans (List.toFinset_card_le _)
    rw [List.length_map] at hcard
    exact_mod_cast hcard.trans ((group_length a _ _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn))

end Components

end CritFPTAS.CA1V2J.P16.P16K3.ReqLayout
end

/-! The D4 choices at the stop positions. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLayout
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D2 D3 D4 P3 P3.Cut P21.Path P21.Slice Spread P7K.S1
open AH.N.RD8S (slotL)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d m t : ℕ}

def pivots (r : Replay d t) : List ℕ := (stretch r).map fun u => u.st.cdPiv.getD 0
def links (r : Replay d t) := (pivots r).zip ((pivots r).tail ++ [D4.mark (terminal r)])
def front (I : Part d t) := (D4.rows I.recd).take (stretch I.hist).length
def back (I : Part d t) := (D4.rows I.recd).drop (stretch I.hist).length
def tailCode (I : Part d t) := (I.recd.base.tslot,back I)
def samples (c : List (Part d t)) := c.flatMap front
def mRows (c : List (Part d t)) :=
  (c.flatMap fun I => D4.rows I.recd).filter fun q => q.1.ch == .mat

theorem links_length (r : Replay d t) : (links r).length = (stretch r).length := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  simp only [links,List.length_zip,List.length_append,List.length_tail,List.length_singleton,
    pivots,List.length_map]
  omega

section Decoration
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {h : List (Replay d x.t)}

theorem stick {ds : List (Declaration x.V)} {rs f b ys : List (Inc d)}
    (hf : ∀ q ∈ f, q.1.ch = .stop)
    (hy : ys ∈ product ((f ++ b).map (arrows x w ds rs))) :
    ∃ zs, ys = f ++ zs ∧ zs.length = b.length := by
  induction f generalizing ys with
  | nil =>
    rw [List.nil_append] at hy
    exact ⟨ys,rfl,(mem_product.mp hy).length_eq.symm.trans (List.length_map ..)⟩
  | cons q f ih =>
    have he : arrows x w ds rs q = [q] := by simp [arrows,hf _ List.mem_cons_self,demand]
    rw [List.cons_append,List.map_cons,he,product,List.flatMap_singleton] at hy
    obtain ⟨ys0,hy0,rfl⟩ := List.mem_map.mp hy
    obtain ⟨zs,rfl,hz⟩ := ih (fun y h => hf y (List.mem_cons_of_mem _ h)) hy0
    exact ⟨zs,rfl,hz⟩

def proto (p : Par) (I : Part d t) : Frame d t :=
  ⟨I.hist, D4.project (skeleton p.R I.hist I.recd.base.tslot) (D4.rows I.recd)⟩

theorem terminal_length {s : Fin d} {r : Replay d x.t} {b : List (Inc d)}
    (hb : b ∈ terminalRows L x w r s) : b.length ≤ 2 * (terminal r).free := by
  unfold terminalRows at hb
  cases ht : terminal r with
  | ob => rw [ht] at hb; rw [List.mem_singleton.mp hb]; exact Nat.zero_le _
  | wd u =>
    rw [ht] at hb
    dsimp only at hb
    cases hs' : u.st <;> rw [hs'] at hb <;> dsimp only at hb <;> try contradiction
    all_goals first
      | obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb; simp [Item.free]
      | obtain ⟨q,_,hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp hb
        split at hy
        · cases hy; simp [Item.free]
        · contradiction

theorem front_spec (hc : c ∈ decorate L p x w h) {I : Part d x.t} (hI : I ∈ c) :
    List.Forall₂ (fun ij q => q ∈ stopped L x w ij) (links I.hist) (front I) ∧
      I.recd.base.strPiv = pivots I.hist ∧ I.recd.base.tmark = D4.mark (terminal I.hist) ∧
      I = emit L x w (mRows c) (proto p I) ∧ I.recd.base.tslot ∈ D4.slots I.hist ∧
      (back I).length ≤ 2 * (terminal I.hist).free := by
  obtain ⟨fs,ws,hf,hw,_,rfl⟩ := mem_decorate.mp hc
  have he : mRows (ws.map (emit L x w (matrix ws))) = matrix ws := by
    rw [mRows,List.flatMap_map]
    rfl
  rw [he]
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hW⟩ := P7K.S3w.forall₂_mem hw hW
  obtain ⟨r,_,hF⟩ := P7K.S3w.forall₂_mem hf hF
  obtain ⟨s,hs,fr,hfr,b,hb,rfl⟩ := mem_frames.mp hF
  obtain ⟨qs,hq,rfl⟩ := mem_wire.mp hW
  dsimp only at hq
  rw [rows_project] at hq
  obtain ⟨zs,rfl,hz⟩ := stick (stop_of_front hfr) hq
  have hf' : List.Forall₂ (fun ij q => q ∈ stopped L x w ij) (links r) fr :=
    List.forall₂_map_left_iff.mp (mem_product.mp hfr)
  have hlen : (stretch r).length = fr.length := (links_length r).symm.trans hf'.length_eq
  let J := D4.project (skeleton p.R r s) (fr ++ zs)
  have hr : D4.rows J = fr ++ zs := rows_project _ _
  refine ⟨?_,rfl,rfl,?_,hs,?_⟩
  · change List.Forall₂ _ (links r) ((D4.rows J).take (stretch r).length)
    rw [hr,hlen,List.take_left]
    exact hf'
  · change emit L x w (matrix ws) ⟨r,J⟩ = emit L x w (matrix ws)
      ⟨r,D4.project (skeleton p.R r s) (D4.rows J)⟩
    rw [hr]
  · change ((D4.rows J).drop (stretch r).length).length ≤ _
    rw [hr,hlen,List.drop_left,hz]
    exact terminal_length hb

theorem restore {c c' : List (Part d x.t)} {h h' : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w h) (hc' : c' ∈ decorate L p x w h')
    (ha : c.map (proto p) = c'.map (proto p)) : c = c' := by
  have mat (l : List (Part d x.t)) : mRows l = matrix (l.map (proto p)) := by
    unfold mRows matrix
    rw [List.flatMap_map]
    have hh : (fun I : Part d x.t => D4.rows ((proto p I).recd)) = fun I => D4.rows I.recd :=
      funext fun I => rows_project _ _
    simp only [hh]
  have hm : mRows c = mRows c' := by rw [mat,mat,ha]
  have hb {l : List (Part d x.t)} {r : List (Replay d x.t)} (hl : l ∈ decorate L p x w r) :
      l = (l.map (proto p)).map (emit L x w (mRows l)) := by
    rw [List.map_map]
    exact (List.map_id l).symm.trans
      (List.map_congr_left fun I hI => (front_spec hl hI).2.2.2.1)
  exact (hb hc).trans (by rw [ha,hm]; exact (hb hc').symm)

theorem samples_recover {c c' : List (Part d x.t)}
    (h1 : ∀ I ∈ c, (front I).length = (stretch I.hist).length)
    (h2 : ∀ I ∈ c', (front I).length = (stretch I.hist).length)
    (hh : c.map Part.hist = c'.map Part.hist) (ht : c.map tailCode = c'.map tailCode)
    (hf : samples c = samples c') (p : Par) :
    c.map (proto p) = c'.map (proto p) := by
  induction c generalizing c' with
  | nil => cases c' <;> simp_all
  | cons I c ih =>
    cases c' with
    | nil => contradiction
    | cons J c' =>
      obtain ⟨he,hh⟩ := List.cons.inj hh
      obtain ⟨hs,ht⟩ := List.cons.inj ht
      have hl : (front I).length = (front J).length := by
        rw [h1 I List.mem_cons_self, h2 J List.mem_cons_self,he]
      change front I ++ samples c = front J ++ samples c' at hf
      have hz := congrArg (List.take (front I).length) hf
      rw [List.take_left,hl,List.take_left] at hz
      rw [hz] at hf
      have hrows : D4.rows I.recd = D4.rows J.recd := by
        have hq (Y : Part d x.t) : D4.rows Y.recd = front Y ++ back Y :=
          (List.take_append_drop ..).symm
        rw [hq I,hq J,hz,show back I = back J from (Prod.mk.inj hs).2]
      have hp : proto p I = proto p J := by
        rw [proto,proto,hrows,he,show I.recd.base.tslot = J.recd.base.tslot from (Prod.mk.inj hs).1]
      rw [List.map_cons,List.map_cons,hp]
      exact congrArg _ (ih (fun y h => h1 y (List.mem_cons_of_mem _ h))
        (fun y h => h2 y (List.mem_cons_of_mem _ h)) hh ht (List.append_cancel_left hf))

theorem z4unique {ij : D4.Span} {q q' : Inc d} (hq : q ∈ stopped L x w ij)
    (hq' : q' ∈ stopped L x w ij) (h : q.1.term = .z4) (h' : q'.1.term = .z4) : q = q' := by
  unfold stopped at hq hq'
  dsimp only at hq hq'
  split at hq
  · rename_i hi
    rw [dif_pos hi] at hq'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq'
    simp only [terms, vacant, List.mem_cons,List.mem_append,List.mem_map,
      List.not_mem_nil,or_false,if_true] at hr hs
    change r.term = .z4 at h
    change s.term = .z4 at h'
    rcases hr with rfl | ⟨k,_,rfl⟩ | ⟨k,rfl,rfl⟩ <;> try contradiction
    rcases hs with rfl | ⟨l,_,rfl⟩ | ⟨l,rfl,rfl⟩ <;> try contradiction
    rfl
  · contradiction

theorem stopped_injective {ij : D4.Span} {q q' : Inc d} (hq : q ∈ stopped L x w ij)
    (hq' : q' ∈ stopped L x w ij) (h : q.1.term = q'.1.term) : q = q' := by
  by_cases h' : q'.1.term = .z4
  · exact z4unique hq hq' (h.trans h') h'
  obtain ⟨hi,he,_⟩ := LinkForm.stop_of_mem hq (h ▸ h')
  obtain ⟨hi',he',_⟩ := LinkForm.stop_of_mem hq' h'
  exact he.trans ((congrArg (LinkForm.stopRow x w ⟨ij.1,hi⟩) h).trans he'.symm)

theorem all_stops (hc : c ∈ decorate L p x w h) :
    List.Forall₂ (fun ij q => q ∈ stopped L x w ij) ((c.map Part.hist).flatMap links)
      (samples c) := by
  suffices ∀ l : List (Part d x.t), l ⊆ c →
      List.Forall₂ (fun ij q => q ∈ stopped L x w ij) ((l.map Part.hist).flatMap links)
        (samples l) from this c (List.Subset.refl _)
  intro l
  induction l with
  | nil => exact fun _ => .nil
  | cons I l ih =>
    intro hl
    exact List.rel_append (front_spec hc (hl List.mem_cons_self)).1
      (ih (fun J hJ => hl (List.mem_cons_of_mem _ hJ)))

theorem same_tags {xs : List D4.Span} {f f' : List (Inc d)}
    (hf : List.Forall₂ (fun ij q => q ∈ stopped L x w ij) xs f)
    (hf' : List.Forall₂ (fun ij q => q ∈ stopped L x w ij) xs f')
    (he : f.map (fun q => q.1.term) = f'.map (fun q => q.1.term)) : f = f' := by
  induction hf generalizing f' with
  | nil => cases hf'; rfl
  | cons hq hf ih =>
    cases hf' with
    | cons hq' ht =>
      obtain ⟨hh,he⟩ := List.cons.inj he
      exact congrArg₂ List.cons (stopped_injective hq hq' hh) (ih ht he)

theorem recover {c' : List (Part d x.t)} {h' : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w h) (hc' : c' ∈ decorate L p x w h')
    (hh : c.map Part.hist = c'.map Part.hist) (ht : c.map tailCode = c'.map tailCode)
    (he : (samples c).map (fun q => q.1.term) = (samples c').map (fun q => q.1.term)) :
    c = c' := by
  have hf := all_stops hc
  rw [hh] at hf
  refine restore hc hc' (samples_recover ?_ ?_ hh ht (same_tags hf (all_stops hc') he) p)
  · exact fun I hI => (front_spec hc hI).1.length_eq.symm.trans (links_length _)
  · exact fun I hI => (front_spec hc' hI).1.length_eq.symm.trans (links_length _)

/-! The geometric part of P7K.S3w.residual_blocks uses only membership in finals. -/
open private P4.grouped_slices P4.accounts P4.Slices.sep P4.Slices.ord P4.Slices.parent
  P4.Slices.free P4.grouped_gaps P4.piece_gap P4.piece_bounds from CritFPTAS.CA1V2_P4

theorem final_blocks (hd : 2 ≤ d) {L : Plan d} {p : Par} {x : Instc d} (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) {w : Word d x.t} {r : Replay d x.t} (hfin : r ∈ finals L p x (permanents x.P w))
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work []) :
    (∀ b ∈ bs, P7K.S3w.BlockOK L.block.g x.t b) ∧
      (bs.map D4.Block.span).Pairwise (fun a b => a.2 + L.block.g < b.1) := by
  classical
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hfin
  have hv := (P3.layer_valid p x L w hr hg hfin).1
  have hp := P3.separated hv.gap hv.lohi
  have hbound : ∀ y ∈ r.work, y.hi ≤ x.t := by
    obtain ⟨z, hz, _, he⟩ := (P3.Barrier.layer_protected p x L w hr hg hfin).last
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hz
    have hzo := hv.lohi z (by rw [hl]; simp)
    intro y hy
    have hp' := hp
    rw [hl] at hy hp'
    rcases List.mem_append.mp hy with hy | hy
    · have := (List.pairwise_append.mp hp').2.2 y hy z List.mem_cons_self
      omega
    · rw [List.mem_singleton.mp hy, he]
  have hterm : ∀ u, Item.wd u ∈ r.work → u.e + L.block.g < x.t := by
    intro u hu
    obtain ⟨a, b, att, hl⟩ := hv.last
    obtain ⟨l, hl'⟩ := List.getLast?_eq_some_iff.mp hl
    have h2 := hbound (.ob a b att) (by rw [hl']; simp)
    have h3 := hv.lohi (.ob a b att) (by rw [hl']; simp)
    have hp' := hp
    rw [hl'] at hu hp'
    rcases List.mem_append.mp hu with hu | hu
    · have h1 := (List.pairwise_append.mp hp').2.2 _ hu _ (List.mem_singleton_self _)
      simp only [Item.hi, Item.lo] at h1 h2 h3
      omega
    · simp at hu
  obtain ⟨hs, hcl⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hv hbound
    (P4.accounts hd p x L w hr hg hfin) (ws := []) (xs := r.work) (by simp) (by simp) hp hbs
  have hsep := P4.Slices.sep hs
  refine ⟨fun b hb => ?_, P4.grouped_gaps hsep⟩
  have hwork : ∀ y ∈ b.work, y ∈ bs.flatMap D4.Block.work :=
    fun y hy => List.mem_flatMap.mpr ⟨b, hb, hy⟩
  refine ⟨(hcl b hb).1, P4.piece_gap hsep hb, fun y hy => P4.Slices.ord hs y (hwork y hy), ?_, ?_, ?_⟩
  · intro v hv'
    have h := P4.Slices.free hs v (hwork _ hv')
    simp only [List.map_nil, List.nil_append] at h
    exact hv.pos v (mem_words h)
  · intro y hy
    obtain ⟨z, hz, _, hz2⟩ := P4.Slices.parent hs y (hwork y hy)
    simp only [List.map_nil, List.nil_append] at hz
    exact hz2.trans (hbound z hz)
  · intro v hv'
    have hm : Item.wd v ∈ b.work := by
      rw [D4.Block.work, ← hv']
      simp
    have h := P4.Slices.free hs v (hwork _ hm)
    simp only [List.map_nil, List.nil_append] at h
    exact hterm v h

def sorted (x : Instc d) (r : Replay d x.t) : Prop :=
  (pivots r).Pairwise (· < ·) ∧ (∀ i ∈ pivots r, i < D4.mark (terminal r)) ∧
    D4.mark (terminal r) ≤ x.t

def listEntries (l : List (Part d t)) : List (IRec2 d × Inc d) :=
  l.flatMap (fun I => (front I).map (I.recd,·))
def query (e : IRec2 d × Inc d) := (e.2.1.pos,D5.stopGap e.1.base e.2.1.pos)
def live (e : IRec2 d × Inc d) : Bool := decide (e.2.1.term ≠ .z4)
def active (l : List (Part d t)) := (listEntries l).filter live
def mask (l : List (Part d t)) := (listEntries l).map live
def label (e : IRec2 d × Inc d) := e.2.1.term

def entry (ref l : List (Part d t)) (i : Fin (active ref).length) :=
  ((active l)[i.val]?).getD ((active ref).get i)
def code (ref l : List (Part d t)) (i : Fin (active ref).length) := label (entry ref l i)

theorem links_gap {I : Part d x.t} (hc : c ∈ decorate L p x w h) (hi : I ∈ c)
    (hs : sorted x I.hist) {z : D4.Span} (hz : z ∈ links I.hist) :
    D5.stopGap I.recd.base z.1 = z.2 - z.1 ∧ z.1 < z.2 ∧ z.2 ≤ x.t := by
  obtain ⟨_,hp,ht,_⟩ := front_spec hc hi
  have hk := P7K.S4c.links_props hs.1 hs.2.1 z hz
  refine ⟨P7K.S4c.stopGap_link ?_ ?_,hk.2.1,hk.2.2.trans hs.2.2⟩
  · rw [hp]; exact hs.1
  · rw [hp,ht]; exact hz

theorem query_eq (hc : c ∈ decorate L p x w h) (hs : ∀ I ∈ c, sorted x I.hist) :
    (listEntries c).map query =
      ((c.map Part.hist).flatMap links).map (fun z => (z.1,z.2-z.1)) := by
  simp only [listEntries,List.map_flatMap,List.flatMap_map,Function.comp_def,List.map_map]
  apply List.flatMap_congr
  intro I hI
  have hf := (front_spec hc hI).1
  have hm : ∀ z ∈ links I.hist, D5.stopGap I.recd.base z.1 = z.2 - z.1 :=
    fun z hz => (links_gap hc hI (hs I hI) hz).1
  generalize links I.hist = l at hf hm ⊢
  generalize front I = f at hf ⊢
  induction hf with
  | nil => rfl
  | cons hq hf ih =>
    obtain ⟨_,he,_⟩ := P7K.S4c.stopped_data L x w hq
    simp only [List.map_cons,query,he,hm _ List.mem_cons_self,List.cons.injEq,true_and]
    exact ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))

theorem labels_eq (l : List (Part d t)) :
    (listEntries l).map label = (samples l).map (fun q => q.1.term) := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  simp only [listEntries,samples,List.map_flatMap,List.map_map,Function.comp_def,label]

theorem mask_queries {a b : List (IRec2 d × Inc d)}
    (hh : a.map query = b.map query) (he : a.map live = b.map live) :
    (a.filter live).map query = (b.filter live).map query := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons e l ih =>
    cases b with
    | nil => contradiction
    | cons f r =>
      obtain ⟨heq,hh⟩ := List.cons.inj hh
      obtain ⟨hev,he⟩ := List.cons.inj he
      rw [List.filter_cons,List.filter_cons,hev]
      split
      · rw [List.map_cons,List.map_cons,heq,ih hh he]
      · exact ih hh he

theorem mask_tags {a b : List (IRec2 d × Inc d)}
    (hh : (a.filter live).map label = (b.filter live).map label) (he : a.map live = b.map live) :
    a.map label = b.map label := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons e l ih =>
    cases b with
    | nil => contradiction
    | cons f r =>
      obtain ⟨hev,he⟩ := List.cons.inj he
      rw [List.filter_cons,List.filter_cons,hev] at hh
      split at hh
      · obtain ⟨heq,hh⟩ := List.cons.inj hh
        rw [List.map_cons,List.map_cons,heq,ih hh he]
      · rename_i hf
        have he' : live e ≠ true := hev ▸ hf
        simp only [live,decide_eq_true_eq,ne_eq,not_not] at hf he'
        rw [List.map_cons,List.map_cons,show label e = label f from he'.trans hf.symm,ih hh he]

theorem entry_eq (ref l : List (Part d t)) (hl : (active l).length = (active ref).length)
    (i : Fin (active ref).length) :
    entry ref l i = (active l)[i.val]'(hl.symm ▸ i.isLt) := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  unfold entry
  rw [List.getElem?_eq_getElem (by rw [hl]; exact i.isLt)]
  rfl

theorem entries_eq (ref l : List (Part d t)) (hl : (active l).length = (active ref).length) :
    List.ofFn (entry ref l) = active l := by
  apply List.ext_getElem
  · rw [List.length_ofFn,hl]
  · intro j hj hj'
    rw [List.getElem_ofFn]
    exact entry_eq ref l hl _

theorem entry_query (ref l : List (Part d t))
    (hq : (active l).map query = (active ref).map query)
    (i : Fin (active ref).length) :
    query (entry ref l i) = query ((active ref).get i) := by
  have hl : (active l).length = (active ref).length := by
    simpa only [List.length_map] using congrArg List.length hq
  have hh := congrArg (fun ys => ys[i.val]?) hq
  rw [entry_eq ref l hl]
  simp only [List.getElem?_map,List.getElem?_eq_getElem (show i.val < (active l).length from
    hl.symm ▸ i.isLt),List.getElem?_eq_getElem i.isLt,Option.map_some,Option.some.injEq] at hh
  exact hh

theorem active_tags (ref l : List (Part d t)) (hl : (active l).length = (active ref).length) :
    List.ofFn (code ref l) = (active l).map label := by
  rw [← entries_eq ref l hl,List.map_ofFn]
  rfl

theorem entry_data (hc : c ∈ decorate L p x w h) (hs : ∀ I ∈ c, sorted x I.hist)
    {e : IRec2 d × Inc d} (he : e ∈ active c) :
    ∃ j : Fin x.t, e.2.1.pos = j.val ∧
      1 ≤ (query e).2 ∧ (query e).2 ≤ x.t+1 ∧
      e.2 = LinkForm.stopRow x w j (label e) ∧
      label e ∈ insert CTerm.static
        ((range (D4.depth x w j.val (slotL (letterAt w j)))).image (CTerm.u4E (query e).2)) := by
  obtain ⟨he,hu⟩ := List.mem_filter.mp he
  obtain ⟨I,hI,he⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  obtain ⟨z,hz,hq'⟩ := P7K.S3w.forall₂_mem (front_spec hc hI).1 hq
  obtain ⟨hg,hl,hr⟩ := links_gap hc hI (hs I hI) hz
  obtain ⟨hi,hpos,_⟩ := P7K.S4c.stopped_data L x w hq'
  have hnu : q.1.term ≠ .z4 := of_decide_eq_true hu
  obtain ⟨_,he,hc'⟩ := LinkForm.stop_of_mem hq' hnu
  have heq : (query (I.recd,q)).2 = z.2-z.1 := by
    change D5.stopGap I.recd.base q.1.pos = _
    rw [hpos,hg]
  rw [heq]
  refine ⟨⟨z.1,hi⟩,hpos,by omega,by omega,he,?_⟩
  rcases hc' with h' | ⟨r,hr',h'⟩
  · exact mem_insert.mpr (Or.inl h')
  · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨r,mem_range.mpr hr',h'.symm⟩))

end Decoration

section Family

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permanents x.P w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "E₀" => (P1.ePl hd Q ε h p x w hx)
local notation "Λ₀" => (layout hd Q ε h p x w hx)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))

def branch (γ : Ω₀) := (Λ₀ γ,(c₀ γ).map tailCode,mask (c₀ γ))
local notation "β₀" => (ReqLayout.branch hd Q ε h p x w hx)

include hx in
theorem decorated (γ : Ω₀) : c₀ γ ∈ decorate L₀ p x w ((c₀ γ).map Part.hist) := by
  have hc := (P21.Occurrence.placed_mem L₀ p x w).mp (E₀ γ.1).2
  rw [P1.ePl_spec] at hc
  exact (hc.2.resolve_left γ.2.1).1

include hx in
theorem arranged (γ : Ω₀) : ∀ I ∈ c₀ γ, sorted x I.hist := by
  obtain ⟨ht,hc⟩ := Unmarked.tag_spec hd Q ε h p x w hx γ
  obtain ⟨bs,hbs,he⟩ := P21.Occurrence.layout_of_split (perm_bound x w) ht (List.mem_filter.mp hc).1
  have hOK := (final_blocks hd hx.1 (P1.g_two hd Q ε h) (w := w)
    (P21.Slice.final_mem ht) hbs).1
  intro I hI
  have hm : I.hist ∈ (c₀ γ).map Part.hist := List.mem_map_of_mem hI
  have hb : (c₀ γ).map Part.hist = bs.map (restrictTo (L₀).block.g p.R (replayAt L₀ p x P₀ (E₀ γ.1).1.1)) := he
  rw [hb] at hm
  obtain ⟨b,hb,hist⟩ := List.mem_map.mp hm
  rw [← hist,sorted,pivots,P7K.S3w.restrict_stretch,P7K.S3w.restrict_terminal]
  exact P7K.S4c.strPiv_sorted (hOK b hb)

theorem same_queries {γ β : Ω₀} (he : β₀ γ = β₀ β) :
    (active (c₀ γ)).map query = (active (c₀ β)).map query := by
  obtain ⟨hh,hb⟩ := Prod.mk.inj he
  refine mask_queries ?_ (Prod.mk.inj hb).2
  have hc (y : Ω₀) := query_eq (decorated hd Q ε h p x w hx y)
    (arranged hd Q ε h p x w hx y)
  rw [hc,hc,show (c₀ γ).map Part.hist = (c₀ β).map Part.hist from (Prod.mk.inj hh).2]

theorem active_length {γ β : Ω₀} (he : β₀ γ = β₀ β) :
    (active (c₀ γ)).length = (active (c₀ β)).length := by
  simpa only [List.length_map] using congrArg List.length
    (same_queries hd Q ε h p x w hx he)

theorem code_injective (s : Finset Ω₀) (ref : Ω₀) (hs : ∀ γ ∈ s, β₀ γ = β₀ ref) :
    Set.InjOn (fun γ => code (c₀ ref) (c₀ γ)) (s : Set Ω₀) := by
  intro γ hγ β hβ he
  have hh : β₀ γ = β₀ β := (hs γ hγ).trans (hs β hβ).symm
  have ht : (active (c₀ γ)).map label = (active (c₀ β)).map label := by
    rw [← active_tags _ _ (active_length hd Q ε h p x w hx (hs γ hγ)),
      ← active_tags _ _ (active_length hd Q ε h p x w hx (hs β hβ))]
    exact congrArg List.ofFn he
  have hm := mask_tags ht (show mask (c₀ γ) = mask (c₀ β) from congrArg (fun z => z.2.2) hh)
  rw [labels_eq,labels_eq] at hm
  apply Subtype.ext
  apply (E₀).injective
  apply Subtype.ext
  refine Prod.ext (congrArg (fun z => z.1.1) hh) ?_
  rw [P1.ePl_spec,P1.ePl_spec]
  exact recover (decorated hd Q ε h p x w hx γ) (decorated hd Q ε h p x w hx β)
    (congrArg (fun z => z.1.2) hh) (congrArg (fun z => z.2.1) hh) hm

theorem menu_general {A : Type} (f : A → List (Part d x.t)) (R : A → A → Prop)
    (hdec : ∀ y, f y ∈ decorate L₀ p x w ((f y).map Part.hist))
    (hsort : ∀ y, ∀ I ∈ f y, sorted x I.hist)
    (hQ : ∀ {y z}, R y z → (active (f y)).map query = (active (f z)).map query)
    (ref : A) (i : Fin (active (f ref)).length) :
    ∃ (j : Fin x.t) (g : ℕ) (S : Finset ℕ), 1 ≤ g ∧ g ≤ x.t + 1 ∧
      ∀ γ : A, R γ ref →
      let e := entry (f ref) (f γ) i
      let t := code (f ref) (f γ) i
      e.2 = LinkForm.stopRow x w j t ∧ D5.stopGap e.1.base j.val = g ∧
        t ∈ insert CTerm.static (S.image (CTerm.u4E g)) := by
  let a := (active (f ref)).get i
  have ha : a ∈ active (f ref) := List.get_mem _ _
  obtain ⟨j,hj,hg,hu,_⟩ := entry_data (hdec ref)
    (hsort ref) ha
  refine ⟨j,(query a).2,range (D4.depth x w j.val (slotL (letterAt w j))),hg,hu,?_⟩
  intro γ he
  let e := entry (f ref) (f γ) i
  have hq : query e = query a := entry_query _ _ (hQ he) i
  have hp : e ∈ active (f γ) := by
    have hl : (active (f γ)).length = (active (f ref)).length := by
      simpa only [List.length_map] using congrArg List.length (hQ he)
    unfold e
    rw [entry_eq _ _ hl]
    exact List.getElem_mem _
  obtain ⟨k,hk,_,_,hr,ht⟩ := entry_data (hdec γ)
    (hsort γ) hp
  have hpj : e.2.1.pos = j.val := (congrArg Prod.fst hq).trans hj
  have hkj : k = j := Fin.ext (hk.symm.trans hpj)
  subst k
  change e.2 = LinkForm.stopRow x w j (label e) ∧ D5.stopGap e.1.base j.val = _ ∧ _
  refine ⟨hr,?_,?_⟩
  · rw [← hpj]
    exact congrArg Prod.snd hq
  · rw [hq] at ht
    exact ht

theorem menu_data (ref : Ω₀) (i : Fin (active (c₀ ref)).length) :
    ∃ (j : Fin x.t) (g : ℕ) (S : Finset ℕ), 1 ≤ g ∧ g ≤ x.t + 1 ∧
      ∀ γ : Ω₀, β₀ γ = β₀ ref →
      let e := entry (c₀ ref) (c₀ γ) i
      let t := code (c₀ ref) (c₀ γ) i
      e.2 = LinkForm.stopRow x w j t ∧ D5.stopGap e.1.base j.val = g ∧
        t ∈ insert CTerm.static (S.image (CTerm.u4E g)) := by
  exact menu_general hd Q ε h p x w c₀ (fun y z => β₀ y = β₀ z)
    (decorated hd Q ε h p x w hx) (arranged hd Q ε h p x w hx)
    (fun {_ _} he => same_queries hd Q ε h p x w hx he) ref i

def branches (l : List (Part d t)) := (l.map fun I => I.recd.base.tslot, mask l)
def bits (hs : List (Replay d t)) := (hs.map (fun r => (stretch r).length)).sum

def available (hs : List (Replay d t)) :=
  (D4.product (hs.map D4.slots)).toFinset ×ˢ
    (D4.product (List.replicate (bits hs) [true,false])).toFinset

theorem slot_bound (r : Replay d t) : (D4.slots r).length ≤ d ^ (terminal r).free := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  unfold D4.slots
  cases hterm : terminal r with
  | ob => simp [D4.kind,Item.free]
  | wd u => split <;> simp [Item.free]

include hd in
theorem available_card (hs : List (Replay d t)) :
    (available hs).card ≤ d ^ (hs.map slotsUsed).sum := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  rw [available,card_product]
  refine (Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _)).trans ?_
  rw [P7.altKimi.product_length,P7.altKimi.product_length,List.map_replicate,List.prod_replicate]
  change ((hs.map D4.slots).map List.length).prod * 2 ^ bits hs ≤ _
  induction hs with
  | nil => simp [bits]
  | cons r hs ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,pow_add]
    rw [show bits (r :: hs) = (stretch r).length + bits hs from rfl,pow_add,mul_mul_mul_comm]
    refine Nat.mul_le_mul ?_ ih
    rw [slotsUsed,pow_add,mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (slot_bound r)

theorem bool_product (l : List Bool) : l ∈ D4.product (List.replicate l.length [true,false]) := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  induction l with
  | nil => exact List.mem_singleton_self _
  | cons b l ih =>
    rw [List.length_cons,List.replicate_succ,D4.product]
    exact List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem branch_bounds {l : List (Part d x.t)} {u : List (Replay d x.t)}
    (hc : l ∈ decorate L₀ p x w u) :
    branches l ∈ available (l.map Part.hist) ∧
    2 * (listEntries l).length + (l.flatMap back).length ≤ 2 * ((l.map Part.hist).map slotsUsed).sum := by
  have step : ∀ l' : List (Part d x.t), l' ⊆ l →
      (l'.map fun I => I.recd.base.tslot) ∈ D4.product ((l'.map Part.hist).map D4.slots) ∧
      (listEntries l').length = bits (l'.map Part.hist) ∧
      2 * (listEntries l').length + (l'.flatMap back).length ≤ 2 * ((l'.map Part.hist).map slotsUsed).sum := by
    intro l'
    induction l' with
    | nil => exact fun _ => ⟨List.mem_singleton_self _,rfl,le_rfl⟩
    | cons I l' ih =>
      intro hl
      have hf := front_spec hc (hl List.mem_cons_self)
      have hlen := hf.1.length_eq.symm.trans (links_length I.hist)
      have hb := hf.2.2.2.2.2
      obtain ⟨hm,he,hl'⟩ := ih (fun J hJ => hl (List.mem_cons_of_mem _ hJ))
      refine ⟨List.mem_flatMap.mpr ⟨_,hf.2.2.2.2.1,List.mem_map.mpr ⟨_,hm,rfl⟩⟩,?_⟩
      simp only [listEntries,bits,List.map_cons,List.flatMap_cons,List.length_append,List.length_map,
        List.sum_cons,slotsUsed] at he hl' ⊢
      constructor <;> omega
  obtain ⟨hm,he,hl⟩ := step l (List.Subset.refl _)
  refine ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hm,List.mem_toFinset.mpr ?_⟩,hl⟩
  have hlen : (mask l).length = bits (l.map Part.hist) := (List.length_map ..).trans he
  change mask l ∈ D4.product (List.replicate (bits (l.map Part.hist)) [true,false])
  rw [← hlen]
  exact bool_product _

local notation "n₀" => (P4cx.degree hd Q ε h p x w)

include hx in
theorem rows_bound (hw : x.P.live w) (γ : Ω₀) :
    2 * (listEntries (c₀ γ)).length + ((c₀ γ).flatMap back).length ≤ 4 * n₀ γ := by
  have hl := (branch_bounds hd Q ε h p x w (decorated hd Q ε h p x w hx γ)).2
  have ha : (((c₀ γ).map Part.hist).map slotsUsed).sum ≤ 2 * n₀ γ :=
    (accounting hd Q ε h p x w hx hw γ).1
  omega

theorem branch_eq {γ β : Ω₀} (hl : Λ₀ γ = Λ₀ β)
    (hm : branches (c₀ γ) = branches (c₀ β))
    (ht : (c₀ γ).map back = (c₀ β).map back) : β₀ γ = β₀ β := by
  have ht' (l : List (Part d x.t)) :
      l.map tailCode = (branches l).1.zip (l.map back) := by
    induction l with
    | nil => rfl
    | cons I l ih => exact congrArg (List.cons (tailCode I)) ih
  unfold ReqLayout.branch
  rw [hl,ht',ht',hm,ht]
  rw [show mask (c₀ γ) = mask (c₀ β) from congrArg Prod.snd hm]

def scal (q : Inc d) : Inc d := (D4.eraseRow q.1,D4.eraseOut q.2)

def template (γ : Ω₀) := (Λ₀ γ,branches (c₀ γ))
local notation "τ₀" => (template hd Q ε h p x w hx)

theorem card_templates {A B C : Type} [DecidableEq B] [DecidableEq (B × C)] (s : Finset A)
    (f : A → B) (g : A → C) (V : B → Finset C) {k : ℕ} {K : ℝ}
    (he : ((s.image f).card : ℝ) ≤ K) (hs : ∀ y ∈ s, g y ∈ V (f y) ∧ (V (f y)).card ≤ k) :
    ((s.image fun y => (f y,g y)).card : ℝ) ≤ K * k := by
  let F (y : A) := (f y,g y)
  have him : (s.image F).image Prod.fst = s.image f := Finset.image_image (s := s) (f := F) (g := Prod.fst)
  refine card_bound (s.image F) Prod.fst (by rwa [him]) (by positivity) ?_
  intro b hb
  rw [him] at hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hsub : (s.image F).filter (fun z => z.1 = f y) ⊆
      ({f y} : Finset B) ×ˢ V (f y) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    change f a = f y at hz'
    have hh : g a ∈ V (f y) := (congrArg (fun b => g a ∈ V b) hz').mp (hs a ha).1
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hz',hh⟩
  have hn := card_le_card hsub
  rw [card_product,card_singleton,one_mul] at hn
  exact_mod_cast hn.trans (hs _ hy).2

theorem template_count (hw : x.P.live w) {q δ : ℝ} (hq : 0 < q) (hh : q < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (V : Finset ℕ) (k T : ℕ) (s : Finset Ω₀)
    (hs : ∀ γ ∈ s, n₀ γ ≤ k ∧ duration (Λ₀ γ).1.2 ≤ T ∧
      D2.support p.R (Λ₀ γ).1.1.src ⊆ V) :
    ((s.image τ₀).card : ℝ) ≤
      (2 * (sourceRate d / δ)^(2*k) * (1+δ)^V.card) *
        pathBound d (L₀).block.g k T q * (2:ℝ)^(2*k) * (d:ℝ)^(2*k) := by
  rw [← Nat.cast_pow]
  refine card_templates (k := d ^ (2*k)) s Λ₀ (fun y => branches (c₀ y))
    (fun z => available z.2) (count hd Q ε h p x w hx hw hq hh hδ hδ' V k T s hs) ?_
  intro y hy
  have hk := (accounting hd Q ε h p x w hx hw y).1.trans (Nat.mul_le_mul_left _ (hs y hy).1)
  exact ⟨(branch_bounds hd Q ε h p x w (decorated hd Q ε h p x w hx y)).1,
    (available_card hd _).trans (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd) hk)⟩
end Family

end CritFPTAS.CA1V2J.P16.P16K3.ReqLayout
end
