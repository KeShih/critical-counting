import CritFPTAS.CA1V2_P16K3_JointTail
import CritFPTAS.CA1V2_P22K_B2_Lists
import CritFPTAS.CA1V2_P25_Menu

/-! Terminal choices in a fixed template. The matrix output is retained as
a channel, without charging for the choice of its target. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Joint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D4 ReqLayout P7K.S1
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {d m t : ℕ}

def offered (q : Inc d) : Inc d :=
  if q.1.ch = .mat then ({q.1 with tgt := none},{q.2 with out := .mat,rcv := none})
  else if demand q.1 then (P7K.S3w.coreRow q.1,P7K.S3w.coreX q.2)
  else plain q

section Encoding

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {ds : List (Declaration x.V)}
    {rs : List (Inc d)} {c : List (Part d x.t)} {hist : List (Replay d x.t)}

theorem offered_eq {q y : Inc d} (hy : y ∈ arrows x w ds rs q) : plain y = offered q := by
  rcases P7K.S3w.arrows_cases hy with ⟨hm,_,_,_,_,_,_,_,_,rfl⟩ |
    ⟨hd,a,D,f,n,_,_,_,_,rfl⟩ | ⟨hn,hf,rfl⟩
  · simp [offered,plain,ReqLayout.scal,D4.eraseRow,D4.eraseOut,eraseMatrix,demand,hm]
  · have hn : q.1.ch ≠ .mat := by intro he; simp [demand,he] at hd
    rw [offered,if_neg hn,if_pos hd]
    have hd' := of_decide_eq_true hd
    cases h1 : D.wall <;> cases h2 : D.str <;>
      simp [plain,ReqLayout.scal,D4.eraseRow,D4.eraseOut,eraseMatrix,demand,hd',hn,
        P7K.S3w.landInc,h1,h2,P7K.S3w.coreRow,P7K.S3w.coreX]
  · simp [offered,hn,hf]

def options (L : Plan d) (x : Instc d) (w : Word d x.t) (z : Replay d x.t × Fin d) :=
  (terminalRows L x w z.1 z.2).map (List.map offered)

def site (I : Part d t) := (I.hist,I.recd.base.tslot)

theorem offered_mem (hc : c ∈ decorate L p x w hist) {I : Part d x.t} (hI : I ∈ c) :
    plainTail I ∈ options L x w (site I) := by
  obtain ⟨fs,ws,hf,hw,_,rfl⟩ := mem_decorate.mp hc
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hW⟩ := P7K.S3w.forall₂_mem hw hW
  obtain ⟨r,_,hF⟩ := P7K.S3w.forall₂_mem hf hF
  obtain ⟨s,hs,fr,hfr,b,hb,rfl⟩ := mem_frames.mp hF
  obtain ⟨qs,hq,rfl⟩ := mem_wire.mp hW
  dsimp only at hq
  rw [rows_project] at hq
  have hmap : qs.map plain = (fr ++ b).map offered :=
    P7K.S3w.forall₂_map_eq (fun _ _ hy => offered_eq hy)
      (List.forall₂_map_left_iff.mp (mem_product.mp hq))
  have hf' : List.Forall₂ (fun ij q => q ∈ stopped L x w ij) (links r) fr :=
    List.forall₂_map_left_iff.mp (mem_product.mp hfr)
  have hlen : (stretch r).length = (fr.map offered).length :=
    (links_length r).symm.trans (hf'.length_eq.trans (List.length_map ..).symm)
  refine List.mem_map.mpr ⟨b,hb,?_⟩
  change b.map offered =
    ((D4.rows (D4.project (skeleton p.R r s) qs)).drop (stretch r).length).map plain
  rw [rows_project,List.map_drop,hmap,List.map_append,hlen,List.drop_left]

theorem offers_mem (hc : c ∈ decorate L p x w hist) :
    c.map plainTail ∈ D4.product ((c.map site).map (options L x w)) := by
  refine P7K.S1.mem_product.mpr ?_
  have hi : ∀ a : List (Part d x.t), a ⊆ c →
      List.Forall₂ (fun m q => q ∈ m) ((a.map site).map (options L x w)) (a.map plainTail) := by
    intro a
    induction a with
    | nil => exact fun _ => .nil
    | cons I a ih =>
      intro h
      exact .cons (offered_mem hc (h List.mem_cons_self))
        (ih fun _ ha => h (List.mem_cons_of_mem _ ha))
  exact hi c (List.Subset.refl _)
end Encoding

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "τ₀" => (ReqLayout.template hd Q ε h p x w hx)

def suffixes (γ : Ω₀) := (c₀ γ).map plainTail
def sites (γ : Ω₀) := (c₀ γ).map site
local notation "B₀" => (suffixes hd Q ε h p x w)
local notation "A₀" => (sites hd Q ε h p x w)

theorem sites_eq {γ β : Ω₀} (ht : τ₀ γ = τ₀ β) : A₀ γ = A₀ β := by
  have he (l : List (Part d x.t)) :
      l.map site = (l.map Part.hist).zip (branches l).1 := by
    induction l with
    | nil => rfl
    | cons I l ih => exact congrArg (List.cons (site I)) ih
  have hh : (c₀ γ).map Part.hist = (c₀ β).map Part.hist :=
    congrArg (fun z => z.1.2) ht
  have hb : branches (c₀ γ) = branches (c₀ β) := congrArg Prod.snd ht
  unfold sites
  rw [he,he,hh,hb]

theorem list_bound {α : Type} [DecidableEq α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (l : List α) :
    (∑ a ∈ l.toFinset, f a) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hf a))
    · rw [sum_insert h]
      exact add_le_add le_rfl ih

/-- Once scalar declarations are summed, terminal rows can be summed
independently at the sites in the template. -/
theorem menu_sum (s : Finset Ω₀) (ref : Ω₀) (ht : ∀ γ ∈ s, τ₀ γ = τ₀ ref)
    (W : Ω₀ → ℝ) (f : List (Inc d) → ℝ) (hf : ∀ l, 0 ≤ f l) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ β ∈ s, (∑ γ ∈ s.filter (fun γ => B₀ γ = B₀ β), W γ) ≤
        K * ((B₀ β).map f).prod) :
    (∑ γ ∈ s, W γ) ≤ K * ((A₀ ref).map fun z =>
        P25.Menu.mass (terminalRows L₀ x w z.1 z.2) (fun b => f (b.map offered))).prod := by
  let M := (A₀ ref).map (options L₀ x w)
  let G := fun L : List (List (Inc d)) => (L.map f).prod
  have hG : ∀ L, 0 ≤ G L := by
    intro L
    exact List.prod_nonneg (by
      intro y hy
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact hf b)
  have hsub : s.image B₀ ⊆ (D4.product M).toFinset := by
    intro z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
    apply List.mem_toFinset.mpr
    unfold M
    rw [← sites_eq hd Q ε h p x w hx (ht γ hγ)]
    exact offers_mem (decorated hd Q ε h p x w hx γ)
  have hw : (∑ γ ∈ s, W γ) ≤ K * ∑ b ∈ s.image B₀, G b := by
    rw [← sum_fiberwise_of_maps_to (g := B₀) (fun γ hγ => mem_image_of_mem _ hγ),Finset.mul_sum]
    refine sum_le_sum fun b hb' => ?_
    obtain ⟨β,hβ,rfl⟩ := mem_image.mp hb'
    exact hb β hβ
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hG b)).trans ?_
  refine (list_bound G hG (D4.product M)).trans_eq ?_
  rw [show G = fun L : List (List (Inc d)) => (L.map f).prod from rfl,
    P22.K.B2.sum_product_prod]
  simp only [M,List.map_map,Function.comp_def,options,P25.Menu.mass]

end CritFPTAS.CA1V2J.P16.P16K3.Joint
end
