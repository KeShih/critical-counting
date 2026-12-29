import CritFPTAS.CA1V2_P22K_Rows_cx_Factor

/-! # An exact length criterion for factorization

The signs of the nonzero single-piece coefficients are fixed by the trial.
One choice of the local test functions therefore turns the row sum into
a count. This deals also with several distinct early sources having the
same local projection. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Des Probe)
open D10 (Trial)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {n : ℕ} {b : Trial} {D : Finset (Des L p x)} {f : Config L p x}
  {k : Fin x.t} {u : Trace.Base L p x} {Q : Quadrature d m} {ρ : Fin x.t → Fin m}
  {v : x.V} {G : Label p x → D11.Context x} {R : List (Run.Event L p x)}

def Active (w : Word d x.t) (n : ℕ) (D : Finset (Des L p x)) (f : Config L p x) :=
  ∀ j ∈ D, ∀ z, f j = some z → z.val w n ≠ 0

def normalizeWt (b : Trial) (_ : Des L p x) (l : Loc L p x) : RPol :=
  if l.ws = [] ∨ trialKind b = .o13 then 1 else -1

private theorem mask (a : Probe x.V) (vs : List x.V) :
    (vs.map a.u).prod = 0 ∨ (vs.map a.u).prod = 1 := by
  induction vs with
  | nil => simp
  | cons y vs ih =>
    rw [List.map_cons,List.prod_cons]
    by_cases he : y ∈ a.bad <;> rcases ih with h|h <;> simp [h,Probe.u,he]

theorem normalize_one {z : Atom L p x} (hz : z.allowed w n b) (hn : z.val w n ≠ 0)
    (j : Des L p x) (v : x.V) :
    unitWt w n (some z) * normalizeWt b j (unitLoc L p x b v (some z)) = 1 := by
  have hm := hz.1
  have hx : ∀ y, z.a.b y = 0 ∨ z.a.b y = -1 := by
    intro y
    simp only [Probe.b,Probe.u]
    split <;> simp
  have hy := mask z.a (Remote.chain x w z.i z.a.width).tail
  have hi := hx (D6.vertex x w z.i)
  have hv := hx (D6.vertex x w n)
  simp only [unitWt,normalizeWt,unitLoc,List.cons_ne_nil,false_or]
  cases he : trialKind b <;> simp [he,D11.modes] at hm
  · rcases hi with hi|hi <;> rcases hy with hy|hy <;>
      simp only [Atom.val,hm,auxVal,hi,hy] at hn ⊢ <;> simp at hn ⊢
  · rcases hi with hi|hi <;> rcases hy with hy|hy <;> rcases hv with hv|hv <;>
      simp only [Atom.val,hm,auxVal,hi,hy,hv] at hn ⊢ <;> simp at hn ⊢
  · rcases hm with hm|hm|hm <;> rcases hv with hv|hv <;>
      simp [Atom.val,hm,auxVal,hv] at hn ⊢

theorem term_zero (h : ¬Active w n D f) (b : Trial) (v : x.V)
    (g : Des L p x → Loc L p x → RPol) : term w n b v D g f = 0 := by
  unfold Active at h
  push Not at h
  obtain ⟨j,hj,z,hf,hz⟩ := h
  exact prod_eq_zero hj (by simp [hf,unitWt,hz])

theorem normalized (hf : f ∈ configs w n b D) (v : x.V) :
    term w n b v D (normalizeWt b) f = if Active w n D f then 1 else 0 := by
  split
  · rename_i ha
    apply prod_eq_one
    intro j hj
    cases he : f j with
    | none => simp [unitWt,normalizeWt,unitLoc]
    | some z => exact normalize_one (mem_configs.mp hf _ _ he).2.2 (ha _ hj _ he) j v
  · exact term_zero ‹_› _ _ _


private theorem count (S : Finset (Config L p x)) (hs : S ⊆ configs w n b D) (v : x.V) :
    (∑ f ∈ S, term w n b v D (normalizeWt b) f) = ((S.filter (Active w n D)).card : RPol) := by
  rw [sum_congr rfl (fun f hf => normalized (hs hf) v),← sum_filter]
  simp

theorem sum_iff (w : Word d x.t) (n : ℕ) (b : Trial) (v : x.V) (D : Finset (Des L p x)) :
    (∀ g, (∑ f ∈ (configs w n b D).filter (Affordable w n b D), term w n b v D g f) =
      ∑ f ∈ configs w n b D, term w n b v D g f) ↔
    (∀ f ∈ configs w n b D, Active w n D f → Affordable w n b D f) := by
  constructor
  · intro he f hf ha
    have h := he (normalizeWt b)
    rw [count _ (filter_subset _ _) v,count _ (Subset.refl _) v] at h
    have hc := Nat.cast_injective (R := RPol) h
    have hs : ((configs w n b D).filter (Affordable w n b D)).filter (Active w n D) =
        (configs w n b D).filter (Active w n D) := by
      apply eq_of_subset_of_card_le _ hc.ge
      intro f' h'
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h').1).1,(mem_filter.mp h').2⟩
    have hh := (show f ∈ (configs w n b D).filter (Active w n D) from mem_filter.mpr ⟨hf,ha⟩)
    rw [← hs] at hh
    exact (mem_filter.mp (mem_filter.mp hh).1).2
  · intro h g
    apply sum_subset (filter_subset _ _)
    intro f hf hn
    exact term_zero (fun ha => hn (mem_filter.mpr ⟨hf,h f hf ha⟩)) _ _ _

/-- The length constraint restricted to the actual frames and to choices
whose weight survives the test on the remote chain. -/
def ActiveFits (w : Word d x.t) (D : Finset (Des L p x)) : Prop :=
  ∀ (k : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → D11.Context x),
    P22.frame p x w k b = some (v,G) → trialKind b ≠ .rcd →
    ∀ zs, Fits w (D10.time k b) b D zs → (∀ z ∈ zs, z.val w (D10.time k b) ≠ 0) →
      (List.intercalate [Fin.last (d+1)] (zs.map (Atom.word w (D10.time k b)))).length ≤
        cutL p.CQ x.n x.s

theorem active_pick {zs : List (Atom L p x)} (h : Fits w n b D zs) :
    Active w n D (pick zs) ↔ ∀ z ∈ zs, z.val w n ≠ 0 := by
  constructor
  · exact fun ha z hz => ha z.j (h.2 z hz).1 z ((pick_iff h.1 z.j z).mpr ⟨rfl,hz⟩)
  · exact fun ha j _ z hz => ha z (pick_some hz).2

theorem factor_iff_frame (hd : 2 ≤ d) (hw : x.P.live w)
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd)
    (h₁ : AV1 w u D) :
    (let r := (Run.offers Q L p x w ρ u k b v G).filter (okEv D)
     ∀ g : Des L p x → Loc L p x → RPol,
      (r.map fun e => wt e * ∏ j ∈ D, g j (loc j e)).sum =
        ∏ j ∈ D, ((optsOf r j).map fun y => y.2 * g j y.1).sum) ↔
    (∀ f ∈ configs w (D10.time k b) b D, Active w (D10.time k b) D f →
      Affordable w (D10.time k b) b D f) := by
  rw [← sum_iff w _ b v D]
  apply forall_congr'
  intro g
  rw [offer_sum hd hw hf hb h₁,← option_sum]
  exact iff_of_eq (congrArg (_ = ·) (prod_congr rfl fun j hj => opts_aux hd hw hf hb h₁ j hj (g j)))

theorem factor_iff (hd : 2 ≤ d) (hw : x.P.live w)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (hav : AV1 w u (wD R)) :
    RowFactor Q L p x w ρ u R ↔ ActiveFits w (wD R) := by
  constructor
  · intro hr k b v G hf hb zs hz ha
    let r := (Run.offers Q L p x w ρ u k b v G).filter (okEv (wD R))
    have hm : Run.offers Q L p x w ρ u k b v G ∈ rows Q L p x w ρ u := by
      refine List.mem_flatMap.mpr ⟨k,by simp,List.mem_flatMap.mpr ⟨b,by simp,?_⟩⟩
      simp [Run.rows,hf]
    have hrow : r ∈ frows Q L p x w ρ u R := by
      apply List.mem_map_of_mem
      exact (fixRows_perm isRcd _ R hR).symm.subset (List.mem_append_right _
        (List.mem_filter.mpr ⟨hm,by rw [isRcd_offers]; simp [hb]⟩))
    have he : isRcd r = false := by
      unfold r
      rw [Run.offers,List.filter_cons_of_pos (by simp [okEv,Run.Event.Valid])]
      simp [isRcd,hb]
    exact (factor_iff_frame hd hw hf hb hav).mp (hr r hrow he) (pick zs)
      (pick_mem hz) ((active_pick hz).mpr ha) zs hz rfl
  intro hl r hr hk
  obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp ((fixRows_perm isRcd _ R hR).subset hr') with h|h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨rs,hrs,he'⟩ := mem_product_mem hR e he
    obtain ⟨hrs',hk'⟩ := List.mem_filter.mp hrs
    have hrc := rcd_kind Q L p x w ρ u hrs' hk' he'
    rw [List.filter_cons_of_pos (by simp [okEv,isRcdEv,hrc])] at hk
    simp [isRcd,hrc] at hk
  obtain ⟨hm,hb⟩ := List.mem_filter.mp h
  obtain ⟨k,b,v,G,hf,rfl⟩ := mem_rows Q L p x w ρ u hm
  have hbr : trialKind b ≠ .rcd := by rw [isRcd_offers] at hb; simpa using hb
  apply (factor_iff_frame hd hw hf hbr hav).mpr
  intro f _ ha zs hz hp
  exact hl k b v G hf hbr zs hz ((active_pick hz).mp (hp.symm ▸ ha))

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
