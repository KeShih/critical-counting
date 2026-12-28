import CritFPTAS.CA1V2_P22K_Rows_cx_Configs

/-! # P22K. Factorization of one auxiliary row -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

open scoped Classical
variable {n : ℕ} {b : Trial} {D : Finset (Des L p x)} {zs : List (Atom L p x)}
  {k : Fin x.t} {u : Trace.Base L p x} {Q : Quadrature d m} {ρ : Fin x.t → Fin m}
  {v : x.V} {G : Label p x → D11.Context x}

def idle (L : Plan d) (p : Par) (x : Instc d) (b : Trial) (v : x.V) : Run.Event L p x :=
  ⟨b,v,1,0,[],{pol := 1}⟩

theorem ok_iff {l} (hb : trialKind b ≠ .rcd) :
    okEv D (ev w n b v l zs) = true ↔
      (zs.map Atom.j).Nodup ∧ ∀ z ∈ zs, z.j ∈ D := by
  simp [okEv,isRcdEv,ev,Run.Event.Valid,hb,List.map_map,Function.comp_def]

theorem pick_nonempty {s} (hc : Encodes w n b s zs) :
    pick zs ≠ fun _ => none := by
  intro he
  have hm : zs ≠ [] := by
    intro h
    exact hc.1.1 (hc.2.1.symm.trans (by rw [h]; rfl))
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hm
  have h : pick zs z.j = none := congrFun he _
  have := List.find?_eq_none.mp h z hz
  simp at this

theorem row_sum (hd : 2 ≤ d) (hw : x.P.live w)
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd)
    (h₁ : AV1 w u D)
    (F : Run.Event L p x → RPol) (H : Config L p x → RPol)
    (h₀ : F (idle L p x b v) = H (fun _ => none))
    (he : ∀ (l : ℕ) (ys), Fits w (D10.time k b) b D ys →
      F (ev w (D10.time k b) b v l ys) = H (pick ys)) :
    (((Run.offers Q L p x w ρ u k b v G).filter (okEv D)).map F).sum =
      ∑ f ∈ (configs w (D10.time k b) b D).filter (Affordable w (D10.time k b) b D), H f := by
  let n := D10.time k b
  let cs (a : Label p x) := (choices Q w ρ u k b v G a).filter (okEv D)
  let S := univ.filter fun a => cs a ≠ []
  let f₀ : Config L p x := fun _ => none
  let J := (configs w n b D).filter (Affordable w n b D)
  have hf₀ : f₀ ∈ J := mem_filter.mpr ⟨mem_configs.mpr (by simp [f₀]),affordable_empty⟩
  have origin (a) (ha : a ∈ S) : ∃ ys : List (Atom L p x),
      Fits w n b D ys ∧ Encodes w n b (List.ofFn a.2) ys ∧ cs a = [ev w n b v a.1.val ys] := by
    obtain ⟨e,he'⟩ := List.exists_mem_of_ne_nil _ (mem_filter.mp ha).2
    obtain ⟨hm,hok⟩ := List.mem_filter.mp he'
    obtain ⟨ys,hc,rfl⟩ := encodes_of_mem hd hw hf hb hm
    obtain ⟨hn,hD⟩ := (ok_iff hb).mp hok
    refine ⟨ys,⟨hn,fun z hz => ⟨hD z hz,(hc.2.2 z hz).1⟩⟩,hc,?_⟩
    unfold cs
    rw [choices_of_encodes hd hw hf hb h₁ hc hD,List.filter_cons_of_pos hok,List.filter_nil]
  choose! ys hys using origin
  have hs : (∑ a ∈ S, ((cs a).map F).sum) =
      ∑ f ∈ J.erase f₀, H f := by
    refine sum_bij (fun a _ => pick (ys a)) ?_ ?_ ?_ ?_
    · intro a ha
      exact mem_erase.mpr ⟨pick_nonempty (hys a ha).2.1,mem_filter.mpr
        ⟨pick_mem (hys a ha).1,affordable_of_label (hys a ha).1 (hys a ha).2.1⟩⟩
    · intro a ha a' ha' h
      exact enc_label (hys a ha).1 (hys a' ha').1 h (hys a ha).2.1 (hys a' ha').2.1
    · intro f h
      obtain ⟨hne,hf'⟩ := mem_erase.mp h
      obtain ⟨hf',h₂⟩ := mem_filter.mp hf'
      obtain ⟨a,zs,hz,rfl,hc⟩ := encode_available hw h₁ h₂ hf' hne
      have ha : a ∈ S := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        have hok : okEv D (ev w n b v a.1.val zs) = true :=
          (ok_iff hb).mpr ⟨hz.1,fun z hm => (hz.2 z hm).1⟩
        unfold cs
        rw [choices_of_encodes hd hw hf hb h₁ hc (fun z hm => (hz.2 z hm).1),
          List.filter_cons_of_pos hok]
        simp
      refine ⟨a,ha,?_⟩
      have heq := (hys a ha).2.1.2.1.trans hc.2.1.symm
      have hmap : ∀ (ts rs : List (Atom L p x)),
          (∀ z ∈ ts, z.allowed w n b ∧ z.code w n = some (z.word w n)) →
          (∀ z ∈ rs, z.allowed w n b ∧ z.code w n = some (z.word w n)) →
          ts.map (Atom.word w n) = rs.map (Atom.word w n) → ts = rs := by
        intro ts
        induction ts with
        | nil => intro rs _ _ e; exact (List.map_eq_nil_iff.mp e.symm).symm
        | cons z ts ih =>
          rintro (_|⟨r,rs⟩) ht hr e
          · simp at e
          obtain ⟨e₁,e₂⟩ := List.cons.inj e
          obtain ⟨ht₁,ht₂⟩ := List.forall_mem_cons.mp ht
          obtain ⟨hr₁,hr₂⟩ := List.forall_mem_cons.mp hr
          have eq := atom_inj hw (Reports.time_le x k b) ht₁.1 hr₁.1 ht₁.2
            (hr₁.2.trans (congrArg some e₁.symm))
          rw [eq,ih _ ht₂ hr₂ e₂]
      rw [hmap _ _ (hys a ha).2.1.2.2 hc.2.2 heq]
    · intro a ha
      rw [(hys a ha).2.2,List.map_singleton,List.sum_singleton,he _ _ (hys a ha).1]
  have hsum : (∑ a, ((cs a).map F).sum) = ∑ a ∈ S, ((cs a).map F).sum := by
    symm
    apply sum_subset (subset_univ _)
    intro a ha hn
    have hh : cs a = [] := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨ha,h⟩)
    simp [hh]
  rw [← add_sum_erase _ H hf₀,← hs,← hsum,← h₀]
  change (((idle L p x b v :: univ.toList.flatMap (choices Q w ρ u k b v G)).filter _).map _).sum = _
  rw [List.filter_cons_of_pos (by simp [okEv,idle,Run.Event.Valid]),
    List.map_cons,List.sum_cons,List.filter_flatMap,List.map_flatMap,List.flatMap_def,List.sum_flatten,
    List.map_map,Finset.sum_map_toList]
  rfl


def unitLoc (L : Plan d) (p : Par) (x : Instc d) (b : Trial) (v : x.V) :
    Option (Atom L p x) → Loc L p x
  | none => ⟨trialKind b,v,[],0,0⟩
  | some z => ⟨trialKind b,v,[z.wr],(opening z.mode).toNat,0⟩

def unitWt (w : Word d x.t) (n : ℕ) : Option (Atom L p x) → RPol
  | none => 1
  | some z => MvPolynomial.C (z.val w n)

theorem filter_pick (j : Des L p x) (hn : (zs.map Atom.j).Nodup) :
    (zs.filter fun z => decide (z.j = j)) = (pick zs j).toList := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hn
    by_cases h : z.j = j
    · have he : (zs.filter fun y => decide (y.j = j)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy he
        exact h₁ (List.mem_map.mpr ⟨y,hy,(of_decide_eq_true he).trans h.symm⟩)
      simp [pick,h,he]
    · simpa [pick,h] using ih h₂

theorem ev_loc (j : Des L p x) (l : ℕ) (hn : (zs.map Atom.j).Nodup) :
    loc j (ev w n b v l zs) = unitLoc L p x b v (pick zs j) := by
  have he :
      ((zs.filter fun z => opening z.mode).map Atom.j).count j =
        (((pick zs j).toList).filter fun z => opening z.mode).length := by
    rw [← filter_pick _ hn,List.count_eq_length_filter,List.filter_map,List.length_map,
      List.filter_filter,List.filter_filter]
    congr 2
    funext z
    simp [Bool.and_comm,Bool.beq_eq_decide_eq]
  simp only [loc,ev,batch,he,List.filter_map,Function.comp_def,wr_addr,List.count_nil,
    filter_pick j hn]
  cases pick zs j with
  | none => rfl
  | some z =>
    cases z with
    | mk j a m i => cases m <;> rfl

theorem ev_wt (hb : trialKind b ≠ .rcd) (l : ℕ) (h : Fits w n b D zs) :
    wt (ev w n b v l zs) = ∏ j ∈ D, unitWt w n (pick zs j) := by
  simp only [wt,ev,batch,if_neg hb,rd5i_setE1_C]
  rw [prod_by_key zs Atom.j (Atom.val w n) D (fun z hz => (h.2 z hz).1),map_prod]
  apply prod_congr rfl
  intro j _
  rw [filter_pick j h.1]
  cases pick zs j <;> simp [unitWt]

def cellSum (w : Word d x.t) (n : ℕ) (b : Trial) (v : x.V) (j : Des L p x)
    (g : Loc L p x → RPol) :=
  ∑ z ∈ insertNone (atoms w n b j), unitWt w n z * g (unitLoc L p x b v z)

def term (w : Word d x.t) (n : ℕ) (b : Trial) (v : x.V) (D : Finset (Des L p x))
    (g : Des L p x → Loc L p x → RPol) (f : Config L p x) : RPol :=
  ∏ j ∈ D, unitWt w n (f j) * g j (unitLoc L p x b v (f j))

theorem offer_sum (hd : 2 ≤ d) (hw : x.P.live w)
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd)
    (h₁ : AV1 w u D) (g : Des L p x → Loc L p x → RPol) :
    (((Run.offers Q L p x w ρ u k b v G).filter (okEv D)).map fun e =>
      wt e * ∏ j ∈ D, g j (loc j e)).sum =
        ∑ f ∈ (configs w (D10.time k b) b D).filter (Affordable w (D10.time k b) b D),
          term w (D10.time k b) b v D g f := by
  apply row_sum hd hw hf hb h₁
  · simp [term,unitWt,wt,idle,hb]
    rfl
  · intro l ys h
    rw [term,prod_mul_distrib,ev_wt hb l h]
    exact congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg (g j) (ev_loc j l h.1))

theorem option_sum (w : Word d x.t) (n : ℕ) (b : Trial) (v : x.V) (D : Finset (Des L p x))
    (g : Des L p x → Loc L p x → RPol) :
    (∏ j ∈ D, cellSum w n b v j (g j)) =
      ∑ f ∈ configs w n b D, term w n b v D g f := by
  let W (j : Des L p x) (a : Option (Atom L p x)) :=
    if j ∈ D then unitWt w n a * g j (unitLoc L p x b v a) else 1
  have hprod (f : Config L p x) :
      (∏ j, W j (f j)) = (∏ j ∈ D, unitWt w n (f j)) * ∏ j ∈ D, g j (unitLoc L p x b v (f j)) := by
    rw [← prod_subset (subset_univ D) (fun j _ hj => if_neg hj),← prod_mul_distrib]
    exact prod_congr rfl fun j hj => if_pos hj
  have he : (∏ j ∈ D, cellSum w n b v j (g j)) =
      ∏ j, ∑ a ∈ options w n b D j, W j a := by
    rw [← prod_subset (subset_univ D) (fun j _ hj => by simp [options,W,hj])]
    apply prod_congr rfl
    intro j hj
    simp only [options,W,hj,if_true,cellSum]
  rw [he,prod_univ_sum]
  apply sum_congr rfl
  intro f _
  rw [hprod,term,prod_mul_distrib]

theorem factor_aux (hd : 2 ≤ d) (hw : x.P.live w)
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd)
    (h₁ : AV1 w u D) (h₂ : AV2 w D) (g : Des L p x → Loc L p x → RPol) :
    (((Run.offers Q L p x w ρ u k b v G).filter (okEv D)).map fun e =>
      wt e * ∏ j ∈ D, g j (loc j e)).sum =
        ∏ j ∈ D, cellSum w (D10.time k b) b v j (g j) := by
  rw [offer_sum hd hw hf hb h₁,option_sum]
  have he : (configs w (D10.time k b) b D).filter (Affordable w (D10.time k b) b D) =
      configs w (D10.time k b) b D :=
    filter_true_of_mem fun f _ ys h _ => h₂ k b ys h.2 h.1
  rw [he]

theorem opts_aux (hd : 2 ≤ d) (hw : x.P.live w)
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd)
    (h₁ : AV1 w u D) (j : Des L p x) (hj : j ∈ D)
    (g : Loc L p x → RPol) :
    ((optsOf ((Run.offers Q L p x w ρ u k b v G).filter (okEv D)) j).map
      fun y => y.2 * g y.1).sum = cellSum w (D10.time k b) b v j g := by
  have H₁ : AV1 w u {j} := by
    intro k b z hz
    exact h₁ k b z ((mem_singleton.mp hz).symm ▸ hj)
  have H₂ : AV2 w {j} := by
    intro k b ys hy hn
    cases ys with
    | nil => simp
    | cons y ys =>
      obtain ⟨hm,ha⟩ := hy y List.mem_cons_self
      cases ys with
      | nil =>
        obtain ⟨s,hs,_,_,hl,_⟩ := H₁ k b y hm ha
        simpa [hs] using hl
      | cons z zs =>
        have he : y.j = z.j := (mem_singleton.mp hm).trans
          (mem_singleton.mp (hy z (by simp)).1).symm
        exact ((List.nodup_cons.mp hn).1 (by simp [he])).elim
  have h := factor_aux (Q := Q) (ρ := ρ) hd hw hf hb H₁ H₂ (fun _ => g)
  simp only [prod_singleton] at h
  rw [← h]
  let rest := univ.toList.flatMap (choices Q w ρ u k b v G)
  have hfilter : (rest.filter (okEv D)).filter (singleAt j) = rest.filter (okEv {j}) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro e he
    obtain ⟨a,_,he'⟩ := List.mem_flatMap.mp he
    obtain ⟨ys,hc,rfl⟩ := encodes_of_mem hd hw hf hb he'
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,ok_iff hb,ok_iff hb]
    cases ys with
    | nil => exact (hc.1.1 hc.2.1.symm).elim
    | cons y ys =>
      cases ys with
      | nil => simp [singleAt,ev]; exact fun h => h.symm ▸ hj
      | cons z ys =>
        have hn (h : (List.map Atom.j (y::z::ys)).Nodup)
            (ha : ∀ a ∈ y::z::ys, a.j ∈ ({j} : Finset (Des L p x))) : False := by
          have he : y.j = z.j := (mem_singleton.mp (ha _ List.mem_cons_self)).trans
            (mem_singleton.mp (ha z (by simp))).symm
          exact (List.nodup_cons.mp h).1 (by simp [he])
        simp only [singleAt,ev,List.map_cons,decide_eq_true_eq,List.cons.injEq,
          List.cons_ne_nil,and_false,false_and,exists_false]
        exact iff_of_false id (fun h => hn h.1 h.2)
  change ((optsOf (((idle L p x b v)::rest).filter (okEv D)) j).map _).sum =
    ((((idle L p x b v)::rest).filter (okEv {j})).map _).sum
  rw [List.filter_cons_of_pos (by simp [okEv,idle,Run.Event.Valid]),
    List.filter_cons_of_pos (by simp [okEv,idle,Run.Event.Valid]),optsOf,
    if_neg (by simp [isRcdEv,idle,hb]),hfilter]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  rw [show wt (idle L p x b v) = 1 by simp [wt,idle,hb]]

theorem rowFactor_of_av (hd : 2 ≤ d) (hw : x.P.live w) {R : List (Run.Event L p x)}
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (h₁ : AV1 w u (wD R)) (h₂ : AV2 w (wD R)) :
    RowFactor Q L p x w ρ u R := by
  intro r hr hk g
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
  rw [factor_aux hd hw hf hbr h₁ h₂]
  exact prod_congr rfl fun j hj => (opts_aux hd hw hf hbr h₁ j hj _).symm

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
