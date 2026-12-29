import CritFPTAS.CA1V2_P7K_S5b

/-!
# CA-1 v2, P7K, Step 5. Tables of the blocks and the joint table

`table_factor`: on every pre-placement of a grouping, the block tables multiply to the
joint table of the history at the concatenated resolved slots (words.md:61,134), by
`Shuffle.Allocation` (signs, windows, pieces) and `P7.beta_product`. With
`rawAverage_cond` this proves `Step5` (`step5_proof`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D3
open P7.Shuffle (Allocation allocate piece window Tables)
open private leaves_restrict Stopped group_stopped from CritFPTAS.CA1V2_P7_Slots

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Lists

theorem flatten_map_iff {α γ : Type} (zs : List γ) (f g : γ → List α)
    (h : ∀ z ∈ zs, (f z).length = (g z).length) :
    (zs.map f).flatten = (zs.map g).flatten ↔ ∀ z ∈ zs, f z = g z := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons, List.forall_mem_cons]
    constructor
    · intro he
      obtain ⟨h1, h2⟩ := List.append_inj he (h z List.mem_cons_self)
      exact ⟨h1, (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).mp h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).mpr h2]

theorem zip_snd {α β γ : Type} {e : List α} {bs : List β} {hist : α → γ} {R : β → γ}
    (h : e.map hist = bs.map R) : ∀ z ∈ bs.zip e, hist z.2 = R z.1 := by
  induction e generalizing bs with
  | nil => simp
  | cons a e ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1
      · exact ih h.2 z hz

end Lists

section Factor
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
  (Q : Quadrature d m) (ρ : Fin x.t → Fin m)

theorem words_flatMap (bs : List (D4.Block d)) :
    words (bs.flatMap D4.Block.work) = bs.flatMap fun b => words b.work := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    exact List.filterMap_append

theorem joint_flatMap (s : Source d x.t) (β : Beta d x.t) (bs : List (D4.Block d)) :
    P7.joint x w s (bs.flatMap fun b => words b.work) β =
      (bs.map fun b => P7.joint x w s (words b.work) β).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatten_cons, ← ih]
    simp [P7.joint, P7.leaves, List.flatMap_append]

/-- One block's table as a permutation mean on the joint history. -/
theorem joint_block {r : Replay d x.t} {l : Layer d} {bs : List (D4.Block d)} {b : D4.Block d}
    (hal : Allocation L.block.g r l bs) (hb : b ∈ bs) (ht : Tables x w L p Q ρ r l b)
    (σ : Finset x.V) (js : List (Option ℕ)) :
    P7.jointWeight L p x w σ Q ρ (D4.restrictTo L.block.g p.R r b) js =
      PhiIn.sgnC (D4.restrictSource r.src b.span).sign *
        P7.betaMean (fun β => if P7.joint x w r.src (words b.work) β = js then
          ((piece l (physical x w r.src β σ) b : ℝ) : ℂ) else 0) := by
  obtain ⟨k, hk, hk'⟩ := ht
  unfold P7.jointWeight
  rw [hk]
  change PhiIn.sgnC (D4.restrictSource r.src b.span).sign *
    ((P7.atSlots x w (D4.restrictSource r.src b.span) σ k (words b.work) js : ℝ) : ℂ) = _
  congr 1
  simp only [P7.atSlots, P7.betaMean, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← hal.restrict_joint x w hb β β (fun _ _ => rfl)]
  split_ifs
  · rw [hk', ← hal.restrict_piece x w σ hb β β (fun _ _ => rfl)]
  · simp

theorem block_reads {r : Replay d x.t} {l : Layer d} {bs : List (D4.Block d)} {b : D4.Block d}
    (hal : Allocation L.block.g r l bs) (hb : b ∈ bs) (σ : Finset x.V) (js : List (Option ℕ)) :
    P7.readsOnly (window x.t b) (fun β => if P7.joint x w r.src (words b.work) β = js then
      ((piece l (physical x w r.src β σ) b : ℝ) : ℂ) else 0) := by
  intro β γ he
  have hj : P7.joint x w r.src (words b.work) β = P7.joint x w r.src (words b.work) γ :=
    (hal.restrict_joint x w hb β γ he).trans
      (hal.restrict_joint x w hb γ γ (fun _ _ => rfl)).symm
  have hp : piece l (physical x w r.src β σ) b = piece l (physical x w r.src γ σ) b :=
    (hal.restrict_piece x w σ hb β γ he).trans
      (hal.restrict_piece x w σ hb γ γ (fun _ _ => rfl)).symm
  simp only [hj, hp]

/-- The factor of one zipped block in the joint permutation mean. -/
def blockTerm (l : Layer d) (r : Replay d x.t) (σ : Finset x.V)
    (z : D4.Block d × Part d x.t) (β : Beta d x.t) : ℂ :=
  if P7.joint x w r.src (words z.1.work) β = (D8.resolved z.2).map some then
    ((piece l (physical x w r.src β σ) z.1 : ℝ) : ℂ) else 0

theorem blockTerm_reads {r : Replay d x.t} {l : Layer d} {bs : List (D4.Block d)}
    (hal : Allocation L.block.g r l bs) (σ : Finset x.V) (z : D4.Block d × Part d x.t)
    (hb : z.1 ∈ bs) : P7.readsOnly (window x.t z.1) (blockTerm x w l r σ z) := by
  intro β γ he
  have hj : P7.joint x w r.src (words z.1.work) β = P7.joint x w r.src (words z.1.work) γ :=
    (hal.restrict_joint x w hb β γ he).trans
      (hal.restrict_joint x w hb γ γ (fun _ _ => rfl)).symm
  have hp : piece l (physical x w r.src β σ) z.1 = piece l (physical x w r.src γ σ) z.1 :=
    (hal.restrict_piece x w σ hb β γ he).trans
      (hal.restrict_piece x w σ hb γ γ (fun _ _ => rfl)).symm
  unfold blockTerm
  rw [hj, hp]

theorem pointwise_blocks (l : Layer d) (r : Replay d x.t) (σ : Finset x.V)
    (bs : List (D4.Block d)) (e : List (Part d x.t)) (hlen : bs.length = e.length)
    (hal : Allocation L.block.g r l bs) (hw : l.work = r.work)
    (hlens : ∀ z ∈ bs.zip e, (P7.joint x w r.src (words z.1.work) (1 : Beta d x.t)).length =
      ((D8.resolved z.2).map some).length) (β : Beta d x.t) :
    ((bs.zip e).map fun z => blockTerm x w l r σ z β).prod =
      ((if P7.joint x w r.src (words r.work) β = slotsOf x e then
        let θ := physical x w r.src β σ
        ((words r.work).map fun v => l.free v θ).prod * (l.frozen.map fun a => a.2 θ).prod
        else 0 : ℝ) : ℂ) := by
  classical
  have hfst : (bs.zip e).map Prod.fst = bs := List.map_fst_zip (le_of_eq hlen)
  have hsnd : (bs.zip e).map Prod.snd = e := List.map_snd_zip (le_of_eq hlen.symm)
  have hj : P7.joint x w r.src (words r.work) β =
      ((bs.zip e).map fun z => P7.joint x w r.src (words z.1.work) β).flatten := by
    rw [← hw, ← hal.free, words_flatMap, joint_flatMap]
    conv_lhs => rw [← hfst]
    rw [List.map_map]
    rfl
  have hs : slotsOf x e = ((bs.zip e).map fun z => (D8.resolved z.2).map some).flatten := by
    change (e.map fun I => (D8.resolved I).map some).flatten = _
    conv_lhs => rw [← hsnd]
    rw [List.map_map]
    rfl
  have hl' : ∀ z ∈ bs.zip e, (P7.joint x w r.src (words z.1.work) β).length =
      ((D8.resolved z.2).map some).length := by
    intro z hz
    rw [← hlens z hz]
    simp [P7.joint]
  have hiff : P7.joint x w r.src (words r.work) β = slotsOf x e ↔
      ∀ z ∈ bs.zip e, P7.joint x w r.src (words z.1.work) β = (D8.resolved z.2).map some := by
    rw [hj, hs]
    exact flatten_map_iff _ _ _ hl'
  unfold blockTerm
  rw [prod_ite_list]
  by_cases hc : ∀ z ∈ bs.zip e,
      P7.joint x w r.src (words z.1.work) β = (D8.resolved z.2).map some
  · rw [if_pos hc, if_pos (hiff.mpr hc)]
    have hp := hal.prod (physical x w r.src β σ)
    rw [hw] at hp
    have hz : ((bs.zip e).map fun z => ((piece l (physical x w r.src β σ) z.1 : ℝ) : ℂ)) =
        (bs.map (piece l (physical x w r.src β σ))).map Complex.ofReal := by
      conv_rhs => rw [← hfst]
      simp only [List.map_map]
      rfl
    have e1 : (((bs.map (piece l (physical x w r.src β σ))).prod : ℝ) : ℂ) =
        ((bs.map (piece l (physical x w r.src β σ))).map Complex.ofReal).prod :=
      map_list_prod Complex.ofRealHom _
    rw [hz, ← e1, hp]
  · rw [if_neg hc, if_neg (mt hiff.mp hc)]
    simp

variable (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)

theorem rhs_joint {r : Replay d x.t} {l : Layer d}
    (hl : D4.localLayer Q L.block.g p.R (D3.draw w ρ) r = some l)
    (σ : Finset x.V) (js : List (Option ℕ)) :
    P7.jointWeight L p x w σ Q ρ r js = PhiIn.sgnC r.src.sign *
      P7.betaMean (fun β => ((if P7.joint x w r.src (words r.work) β = js then
        let θ := physical x w r.src β σ
        ((words r.work).map fun v => l.free v θ).prod * (l.frozen.map fun a => a.2 θ).prod
        else 0 : ℝ) : ℂ)) := by
  unfold P7.jointWeight
  rw [hl]
  change PhiIn.sgnC r.src.sign * ((P7.atSlots x w r.src σ l (words r.work) js : ℝ) : ℂ) = _
  congr 1
  simp only [P7.atSlots, P7.betaMean, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem lhs_zip {r : Replay d x.t} {bs : List (D4.Block d)} {e : List (Part d x.t)}
    (hh : e.map Part.hist = bs.map (D4.restrictTo L.block.g p.R r))
    (hlen : bs.length = e.length) (σ : Finset x.V) :
    (e.map (P7.slotProduct L p x Q w ρ σ)).prod =
      ((bs.zip e).map fun z => P7.jointWeight L p x w σ Q ρ
        (D4.restrictTo L.block.g p.R r z.1) ((D8.resolved z.2).map some)).prod := by
  have hsnd : (bs.zip e).map Prod.snd = e := List.map_snd_zip (le_of_eq hlen.symm)
  have hzh : ∀ z ∈ bs.zip e, z.2.hist = D4.restrictTo L.block.g p.R r z.1 := zip_snd hh
  conv_lhs => rw [← hsnd]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  change P7.jointWeight L p x w σ Q ρ z.2.hist ((D8.resolved z.2).map some) = _
  rw [hzh z hz]

theorem beta_blocks {r : Replay d x.t} {l : Layer d} {bs : List (D4.Block d)}
    (hal : Allocation L.block.g r l bs) (σ : Finset x.V) (zs : List (D4.Block d × Part d x.t))
    (hpair : zs.Pairwise fun a b => Disjoint (window x.t a.1) (window x.t b.1))
    (hzb : ∀ z ∈ zs, z.1 ∈ bs) :
    (zs.map fun z => P7.betaMean (blockTerm x w l r σ z)).prod =
      P7.betaMean (fun β => (zs.map fun z => blockTerm x w l r σ z β).prod) :=
  P7.beta_product (fun z : D4.Block d × Part d x.t => window x.t z.1) (blockTerm x w l r σ) hpair
    (fun z hz => blockTerm_reads L x w hal σ z (hzb z hz))

variable (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)

include hd hr hg in
/-- **Table factorisation.** -/
theorem table_factor {r : Replay d x.t} (ha : r ∈ finals L p x (permanents x.P w))
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w (bs.map (D4.restrictTo L.block.g p.R r))) (σ : Finset x.V) :
    (e.map (P7.slotProduct L p x Q w ρ σ)).prod =
      P7.jointWeight L p x w σ Q ρ r (slotsOf x e) := by
  classical
  obtain ⟨l, hl, hrep, hw, _⟩ := P7.local_replay Q hd L p x _ (D3.draw w ρ) r ha
  have hal := allocate hd hr hg Q ρ ha hrep hbs
  have htab : ∀ b ∈ bs, Tables x w L p Q ρ r l b := by
    intro b hb
    have hc := hal.covers_work hd hr hg ha hbs
    have ha' : r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := ha
    obtain ⟨ys, hy, _⟩ := P7.Shuffle.follows_induction hd hr hg hal.sorted hb
      (fun s hs hcs => P7.Shuffle.init_tracks hd hr hg hal.sorted hb hs hcs) ha' hc
    exact P7.Shuffle.tables_of_follows Q x w L p ρ hy hrep (hal.inside b hb)
  have hh := decoratePre_hist L p x w he
  have hres := decoratePre_resolved L p x w he
  have hlen : bs.length = e.length := by
    have := congrArg List.length hh
    simpa using this.symm
  have hfst : (bs.zip e).map Prod.fst = bs := List.map_fst_zip (le_of_eq hlen)
  have hsnd : (bs.zip e).map Prod.snd = e := List.map_snd_zip (le_of_eq hlen.symm)
  have hzh : ∀ z ∈ bs.zip e, z.2.hist = D4.restrictTo L.block.g p.R r z.1 := zip_snd hh
  have hzb : ∀ z ∈ bs.zip e, z.1 ∈ bs := fun z hz => (List.of_mem_zip hz).1
  have hblocks : ((bs.zip e).map fun z => P7.jointWeight L p x w σ Q ρ
      (D4.restrictTo L.block.g p.R r z.1) ((D8.resolved z.2).map some)) =
      (bs.zip e).map fun z => PhiIn.sgnC (D4.restrictSource r.src z.1.span).sign *
        P7.betaMean (blockTerm x w l r σ z) :=
    List.map_congr_left fun z hz =>
      joint_block L p x w Q ρ hal (hzb z hz) (htab _ (hzb z hz)) σ _
  have hsg : ((bs.zip e).map fun z => PhiIn.sgnC (D4.restrictSource r.src z.1.span).sign).prod =
      PhiIn.sgnC r.src.sign := by
    rw [← hal.signs]
    conv_rhs => rw [← hfst]
    rw [List.map_map]
    rfl
  have hpair : (bs.zip e).Pairwise fun a b => Disjoint (window x.t a.1) (window x.t b.1) := by
    have h0 : ((bs.zip e).map Prod.fst).Pairwise
        fun a b => Disjoint (window x.t a) (window x.t b) := by
      rw [hfst]; exact hal.disjoint
    exact (List.pairwise_map (R := fun a b => Disjoint (window x.t a) (window x.t b))).mp h0
  have hlens : ∀ z ∈ bs.zip e, (P7.joint x w r.src (words z.1.work) (1 : Beta d x.t)).length =
      ((D8.resolved z.2).map some).length := by
    intro z hz
    have hs := leaves_restrict L.block.g p.R r z.1
      (group_stopped _ _ _ _ (by simp [Stopped]) _ hbs z.1 (hzb z hz))
    have hr2 := hres z.2 (by rw [← hsnd]; exact List.mem_map_of_mem hz)
    simp only [P7.joint, List.length_map]
    rw [hr2, hzh z hz]
    exact congrArg List.length hs
  have hbeta := beta_blocks L x w hal σ (bs.zip e) hpair hzb
  rw [lhs_zip L p x w Q ρ hh hlen σ, hblocks, List.prod_map_mul, hsg, hbeta,
    rhs_joint L p x w Q ρ hl σ]
  exact congrArg (PhiIn.sgnC r.src.sign * ·) (congrArg P7.betaMean
    (funext fun β => pointwise_blocks L x w l r σ bs e hlen hal hw hlens β))

end Factor

section Assembly
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

private theorem exchange {ι κ : Type} (s : List ι) (t : Finset κ) (q : ι → κ → ℂ) :
    (s.map fun i => ∑ j ∈ t, q i j).sum = ∑ j ∈ t, (s.map fun i => q i j).sum := by
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem jointWeight_off {r : Replay d x.t} (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (σ : Finset x.V) {js : List (Option ℕ)} (hj : js ∉ P7.images x w r.src (words r.work)) :
    P7.jointWeight L₀ p x w σ Q ρ r js = 0 := by
  unfold P7.jointWeight
  split
  · rfl
  · have h0 : ∀ β : Beta d x.t, P7.joint x w r.src (words r.work) β ≠ js := fun β hb =>
      hj (Finset.mem_image.mpr ⟨β, Finset.mem_univ _, hb⟩)
    simp [P7.atSlots, h0]

/-- **Step 5 holds.** -/
theorem step5_proof : Step5 hd Q ε h p x := by
  classical
  intro hx w hw ρ r hr
  have hk := (P6.grid hd Q ε h p x).2.1
  have h₁ : 1 ≤ (L₀).block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have h₂ : 2 ≤ (L₀).block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  obtain ⟨_, _, _, _, _, _, hProm, _⟩ := N2.K0_ok
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have ha := (List.mem_filter.mp hr).1
  have hspin (σ : Finset x.V) : (Hid2.spinLaw x.P σ : ℂ) =
      if σ ∈ indepSets x.P.G x.P.S then (gibbsW x.P σ : ℂ) else 0 := by
    by_cases hσ : σ ∈ indepSets x.P.G x.P.S <;> simp [Hid2.spinLaw, hσ]
  let G := D4.group (L₀).block.g r r.work []
  let P := fun bs : List (D4.Block d) => pre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))
  let jw := fun (σ : Finset x.V) (js : List (Option ℕ)) => P7.jointWeight L₀ p x w σ Q ρ r js
  let cv := fun (σ : Finset x.V) (e : List (Part d x.t)) => condValue L₀ p x w σ e
  -- Each pre-placement value as a Gibbs sum.
  have hval : ∀ bs ∈ G, ∀ e ∈ P bs,
      P7.rawAverage L₀ p x Q w ρ e =
        ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) * (jw σ (slotsOf x e) * cv σ e) := by
    intro bs hbs e he
    have hd' : e ∈ decoratePre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)) :=
      (List.mem_filter.mp (List.mem_filter.mp (List.mem_dedup.mp he)).1).1
    rw [rawAverage_cond L₀ p x Q w ρ hd hk (hProm 2) h₁ h₂ e]
    simp_rw [hspin, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [table_factor L₀ p x w Q ρ hd hx.1 hg ha hbs hd' σ]
  have hL : (G.map fun bs => ((P bs).map (P7.rawAverage L₀ p x Q w ρ)).sum).sum =
      ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
        (G.map fun bs => ((P bs).map fun e => jw σ (slotsOf x e) * cv σ e).sum).sum := by
    rw [List.map_congr_left fun bs hbs =>
      (congrArg List.sum (List.map_congr_left (hval bs hbs))).trans (exchange _ _ _), exchange]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun bs _ => ?_)
    rw [← List.sum_map_mul_left]
  have hR (σ : Finset x.V) :
      (∑ js ∈ P7.images x w r.src (words r.work), jw σ js * Kexp L₀ p x w σ r js) =
        (G.map fun bs => ((P bs).map fun e => jw σ (slotsOf x e) * cv σ e).sum).sum := by
    have h1 : ∀ js, jw σ js * Kexp L₀ p x w σ r js =
        (G.map fun bs => ((P bs).map fun e =>
          if slotsOf x e = js then jw σ js * cv σ e else 0).sum).sum := by
      intro js
      unfold Kexp
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun bs _ => ?_)
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      rw [mul_ite, mul_zero]
    rw [Finset.sum_congr rfl fun js _ => h1 js, ← exchange]
    refine congrArg List.sum (List.map_congr_left fun bs _ => ?_)
    rw [← exchange]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · rw [show jw σ (slotsOf x e) = 0 from jointWeight_off hd Q ε h p x w ρ σ hm, zero_mul]
  change (G.map fun bs => ((P bs).map (P7.rawAverage L₀ p x Q w ρ)).sum).sum = _
  rw [hL]
  exact Finset.sum_congr rfl fun σ _ => congrArg _ (hR σ).symm

end Assembly

end CritFPTAS.CA1V2J.P7K
end
