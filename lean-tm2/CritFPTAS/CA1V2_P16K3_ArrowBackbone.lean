import CritFPTAS.CA1V2_P16K3_DartSpine
import CritFPTAS.CA1V2_P16K3_ReqLayout
import CritFPTAS.CA1V2_P25_Supply
import CritFPTAS.CA1V2_P16K3_MatEnergy

/-! A single optional record. All row charges except the terminal charge
are attached to their original stopping links. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX P7K
open scoped Classical
open private P5.in_product from CritFPTAS.CA1V2_P5
open private P25.Volume.LeanRow P25.Volume.slot_legs from CritFPTAS.CA1V2_P25_Supply
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
  (M : Fin (x.t + 1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "g₀" => (D0.gap d (D0.small hd ε))

def frontMajor (I : IRec2 d) : ℝ :=
  ((D4.rows I).dropLast.map (fun r => Real.exp (ν₀ * (r.1.kappa : ℝ)) *
    rowMajor hd Q ε h p x w η M (I,r))).prod

def backbone (k l G : ℕ) : ℝ :=
  SCAn.A20.a20C (D0.layout hd ε).ε0 * (ν₀ * (3 * replayUnit d)) ^ k * thetaW d ^ l *
    Real.exp (2 * s₀ * ((G + (D0.span d s₀ + 2 * g₀ + 4) * k + l + (g₀ + 1) + 1 : ℕ) : ℝ))

theorem frontMajor_nonneg (hm : ∀ i, 0 < M i) (I : IRec2 d) :
    0 ≤ frontMajor hd Q ε h p x w η M I := by
  refine List.prod_nonneg fun z hz => ?_
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (rebate_nonneg x M hm _))

theorem backbone_nonneg (k l G : ℕ) : 0 ≤ backbone hd ε h k l G := by
  have ht := thetaW_pos hd
  have hr := replayUnit_pos d
  have hν := D0.tube_pos hd ε h
  have ha : 0 < SCAn.A20.a20C (D0.layout hd ε).ε0 :=
    SCAn.A20.a20C_pos (by
      change 0 < s₀ / (2 * D0.tagPrice d s₀)
      exact div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd _)))
  unfold backbone
  positivity

private def extent (I : IRec d) : ℕ :=
  I.Gst + (D0.span d s₀ + 2 * g₀ + 4) * I.kDeg + I.lCont + (g₀ + 1) + 1

section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {I : Part d x.t} {q : D4.Inc d}
  {c : List (Part d x.t)} {rs : List (D4.Inc d)} {hist : List (Replay d x.t)}

private theorem from_frame (hd : c ∈ D4.decorate L p x w hist) (hI : I ∈ c) :
    I.intrinsic = I.hist.src.degree p.R ∧ I.recd.base.udeg = I.intrinsic ∧
    I.cost = I.recd.base.cost L.block.toV1 ∧ I.recd.base.dec = D4.added I.hist ∧
    I.recd.base.rows = (D4.rows I.recd).map Prod.fst := by
  have he := (ReqLayout.front_spec hd hI).2.2.2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · conv => lhs; rw [he]
    rfl

private theorem from_menu {a : Replay d x.t} (hI : [I] ∈ split L p x a) :
    I.intrinsic = I.hist.src.degree p.R := by
  unfold split at hI
  split at hI
  · contradiction
  split at hI
  · simp at hI
  obtain ⟨bs,_,hm⟩ := List.mem_flatMap.mp hI
  obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp
    (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
  exact (from_frame (List.mem_toFinset.mp hw) List.mem_cons_self).1

private theorem stop_fields (hr : rs ∈ D4.product (D4.stopMenus L x w I.recd.base)) :
    ∀ u ∈ rs, u.1.ch = .stop ∧ u.1.alt = none ∧ P25.Volume.rowUnits u = 2 := by
  intro u hu
  obtain ⟨ij,_,hj⟩ := P5.in_product hr hu
  unfold D4.stopped at hj
  dsimp only at hj
  split at hj
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
    obtain ⟨t,ρ,k,rfl⟩ := S1.mem_terms hr
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

end

private theorem geom_free {J : Part d x.t} {idx : P21.Path.Index d x.t}
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hJ : FreeIso L₀ p x idx J) :
    (∃ u, D4.terminal J.hist = .wd u) ∧ degTotal (J.hist.src.degree p.R) = J.recd.base.kDeg ∧
    cont J = J.recd.base.lCont ∧ J.recd.base.strPiv.length + 1 ≤ J.recd.base.kDeg ∧
    (J.recd.base.pad (L₀).block.toV1).card + 1 ≤ extent hd ε J.recd.base ∧
    J.recd.base.term.e + 1 - J.recd.base.term.s ≤ extent hd ε J.recd.base := by
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨_,z,hz,hfit⟩ := free_has_profile hd Q ε h p x hr hJ
  have hi := from_menu hJ.2.1
  have hdeg := (free_bounds hd Q ε h p x hr ht hJ hfit rfl hi).2.2.2.2.2
  rw [hi] at hdeg
  obtain ⟨v,hv,hwork,hstr,hterm,hpiv,_⟩ := P12.split_marks hJ.2.1 List.mem_cons_self hJ.2.2
  refine ⟨⟨v,hv⟩,hdeg,?_,?_,Nat.add_le_add_right (free_pad_card_le hd Q ε h p x hr hJ) _,?_⟩
  · rw [cont,hwork,IRec.lCont,hstr,hterm]
    simp [SC.Phi.words,List.filterMap_map,Function.comp_def]
  · have hlen : z.1 < J.recd.base.kDeg := mem_range.mp (Finset.mem_sigma.mp hz).1
    obtain ⟨u,_,he⟩ := hfit.1
    have he' := congrArg List.length he
    simp only [List.length_ofFn,List.length_map,List.length_cons] at he'
    rw [hpiv,List.length_map]
    omega
  · have ha : P21.Path.replayAt L₀ p x ∅ idx ∈ finals L₀ p x ∅ := P12.altCodex.final_at hJ.1
    obtain ⟨hm,hreach⟩ := P23.sentinel_reach L₀ p x (n := rounds L₀ p x ∅) ha
    have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
    have hn : (L₀).block.g + 2 ≤ (L₀).block.c1WL := by
      change (L₀).block.g + 2 ≤ 4 * (d + 1) + (L₀).block.g
      omega
    have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
      (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
    obtain ⟨he,_,_,hseg⟩ := P21.split_segment hJ.2.1 List.mem_cons_self hJ.2.2
    have hspan := SC.Words.span_free hinit hg (P21.final_of_reach hinit hg hreach he)
    have hmem : v ∈ SC.Phi.words J.hist.work := by
      rw [hwork]
      simp [SC.Phi.words, List.filterMap_map]
    have hspan' := hspan v (by
      rw [hseg]
      simp only [SC.Phi.words, List.filterMap_append, List.mem_append]
      exact Or.inl (Or.inr hmem))
    let K := D0.span d s₀ + 2 * g₀ + 4
    change v.e + 1 - v.s ≤ K * v.deg + v.l at hspan'
    unfold extent IRec.kDeg IRec.lCont
    rw [hterm,Nat.mul_add]
    exact hspan'.trans (by unfold K; omega)

section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {I : Part d x.t}
  {q : D4.Inc d} {rs : List (D4.Inc d)} {c : List (Part d x.t)}
  {u : WWord d} {n : ℕ}

private theorem front_fields (x : Instc d) (q : D4.Inc d)
    (hs : ∀ r ∈ rs, r.1.ch = .stop ∧ r.1.alt = none ∧ P25.Volume.rowUnits r = 2) :
    let rows := (rs ++ [q]).map Prod.fst
    (rows.map RowD.suppWin).foldr (· ∪ ·) ∅ = q.1.suppWin ∧
    P7.Matrix.darts x rows = P7.Matrix.darts x [q.1] ∧
    rows.filterMap (D4.tagOf x) = [q.1].filterMap (D4.tagOf x) ∧
    (rs.map P25.Volume.rowUnits).sum = 2 * rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hch,ha,hunit⟩ := hs r List.mem_cons_self
    obtain ⟨hw,hm,ht,hv⟩ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    refine ⟨?_,?_,?_,?_⟩
    · simp only [List.cons_append,List.map_cons,List.foldr_cons,hw]
      simp [RowD.suppWin,ha]
    · rw [← hm]
      simp [P7.Matrix.darts,hch]
    · rw [← ht]
      simp [D4.tagOf,hch]
    · simp only [List.map_cons,List.sum_cons,hv,hunit,List.length_cons]
      omega

private theorem footprints (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) (ht : D4.terminal I.hist = .wd u)
    (hr : D4.rows I.recd = rs ++ [q]) (hf : rs ∈ D4.product (D4.stopMenus L x w I.recd.base))
    (hn : (I.recd.base.pad L.block.toV1).card + 1 ≤ n) :
    Outer.demands L x w I ≤ 1 ∧
    (Fibre.sites L I).card ≤ n + q.1.suppWin.card + 1 ∧
    (sites' L x I).card ≤ n + q.1.suppWin.card + 2 := by
  obtain ⟨hw,hm,htg,-⟩ := front_fields x q (stop_fields hf)
  have hrows := (from_frame (hc.decorate (List.ne_nil_of_mem hI)) hI).2.2.2.2
  rw [hr] at hrows
  have hwins : I.recd.base.wins = q.1.suppWin := by rw [IRec.wins,hrows,hw]
  have hslots : (Fibre.sites L I).card ≤ n + q.1.suppWin.card + 1 := by
    have hb : (univ.filter (fun j : Fin (x.t+1) =>
        j.val ∈ I.recd.base.supp L.block.toV1)).card ≤
        (I.recd.base.supp L.block.toV1).card :=
      card_le_card_of_injOn Fin.val (fun j hj => (mem_filter.mp hj).2)
        (fun _ _ _ _ e => Fin.ext e)
    have htg' := hc.card_tgts ho hI
    unfold Fibre.sites
    apply (card_insert_le _ _).trans
    rw [IRec.supp,hwins] at hb ⊢
    have hc₁ := card_union_le (I.recd.base.pad L.block.toV1) q.1.suppWin
    have hc₂ := card_union_le (I.recd.base.pad L.block.toV1 ∪ q.1.suppWin) I.recd.base.tgts
    omega
  refine ⟨?_,hslots,?_⟩
  · rw [Outer.service,ht]
    dsimp only
    rw [hrows,htg]
    exact (List.toFinset_card_le _).trans (List.length_filterMap_le ..)
  · have hm' : (matDartsRow x I).card ≤ 1 := by
      rw [matDartsRow,hr,hm]
      exact (List.toFinset_card_le _).trans (List.length_filterMap_le ..)
    unfold sites'
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by omega))

open P25.Volume

private theorem volume_le (hd : 2 ≤ d) (hw : 1 ≤ L.block.Dc)
    (ht : D4.terminal I.hist = .wd u)
    (hr : D4.rows I.recd = rs ++ [q]) (hf : rs ∈ D4.product (D4.stopMenus L x w I.recd.base))
    (hat : ∃ y ∈ D4.atSlot L x w I.recd.base.tmark I.recd.base.tmark none I.recd.base.tslot,
      S3w.Same y q)
    (hg : I.recd.base.Gst + 1 ≤ n) (hn : rs.length + 1 ≤ n)
    (hs : I.recd.base.term.e + 1 - I.recd.base.term.s ≤ n) :
    Outer.volume L x w I ≤ (8*n + 2*(q.1.traj + 2)) * P25.Volume.cap d L.block.Dc := by
  have hvol : Outer.volume L x w I ≤ P25.Volume.units I.hist I.recd * P25.Volume.cap d L.block.Dc := by
    refine le_trans ?_ (declarations_bound L x w hd hw I.hist I.recd)
    unfold Outer.volume tags D4.tagSets
    rw [List.map_map]
    exact List.sum_le_sum fun _ _ => card_le_card sdiff_subset
  refine hvol.trans (Nat.mul_le_mul_right _ ?_)
  have hu := (front_fields x q (stop_fields hf)).2.2.2
  have hfr : frontUnits I.recd ≤ 2 * n := by
    unfold frontUnits
    unfold IRec.Gst at hg
    cases he : I.recd.base.strPiv <;> simp only [he] at hg ⊢ <;> omega
  obtain ⟨y,hy,he⟩ := hat
  have hback : rowUnits q ≤ 2 * (q.1.traj + 2) := by
    obtain ⟨hlegs,htraj⟩ := P25.Volume.slot_legs L x w _ _ _ _ y hy
    unfold rowUnits SC.Phi.legsEdgeCount
    unfold SC.Phi.legsEdgeCount at htraj
    rw [he.legs,he.traj]
    omega
  unfold P25.Volume.units
  rw [ht]
  simp only [terminalUnits,hr,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,hu]
  omega

end

private theorem vol_exp (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) {V Z B : ℕ}
    (hv : V ≤ (8*Z + 2*B) * P25.Volume.cap d (D0.disp d (D0.small hd ε))) :
    D0.small hd ε / (2 * D0.tagPrice d (D0.small hd ε)) * (V : ℝ) ≤
      D0.small hd ε / 4 * Z + D0.small hd ε / 16 * B := by
  let s := D0.small hd ε
  let C : ℝ := P25.Volume.cap d (D0.disp d s)
  have hs := D0.small_pos hd h
  have hp := D0.tagPrice_pos hd s
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hc : 16 * C ≤ D0.tagPrice d s := by
    have he : D0.tagPrice d s = C * (D0.roles d + 1 : ℝ) := by
      unfold C P25.Volume.cap D0.tagPrice
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rw [he,mul_comm]
    have hr : (16 : ℝ) ≤ D0.roles d + (1 : ℝ) := by
      unfold D0.roles
      push_cast
      linarith [show (2 : ℝ) ≤ d from by exact_mod_cast hd]
    exact mul_le_mul_of_nonneg_left hr hC
  have hv' : (V : ℝ) ≤ (8 * (Z : ℝ) + 2 * B) * C := by
    simpa only [C,s,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ) |>.mpr hv)
  have hs' : 0 < s := hs
  change s / (2 * D0.tagPrice d s) * V ≤ s / 4 * Z + s / 16 * B
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hv' hs'.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ s / 4 * Z + s / 16 * B by positivity))
  ring
private theorem size_fields (r : RowD) :
    r.suppWin.card ≤ P16K3.Terminal.size r ∧ r.traj ≤ P16K3.Terminal.size r := by
  cases he : r.alt with
  | none => simp [RowD.suppWin,he,P16K3.Terminal.size]
  | some v =>
    obtain ⟨g,b⟩ := v
    simp [RowD.suppWin,he,P16K3.Terminal.size,Nat.card_Icc]

private theorem exp_total {V Z B C A E : ℕ} (r : RowD)
    (hv : V ≤ (8*Z + 2*(r.traj+2)) * P25.Volume.cap d (D0.disp d s₀))
    (hc : C ≤ 4*Z + r.kappa + B)
    (hs : A ≤ Z + r.suppWin.card + 1) (ht : E ≤ Z + r.suppWin.card + 2)
    (a : ℝ) (ha : a ≤ s₀ / 128 * ((A : ℝ) + (P16K3.Terminal.size r : ℝ) + 1)) :
    ν₀ * (C : ℝ) + (D0.layout hd ε).ε0 * V + δ₀ * E + s₀ / 128 * A + a ≤
      2 * s₀ * Z + MatJoint.charge hd ε h r + ν₀ * B := by
  have hν := D0.tube_pos hd ε h
  have hδ := δK_pos hd ε h
  have h₀ := D0.small_pos hd h
  have h₁ : (D0.layout hd ε).ε0 * V ≤ s₀ / 4 * Z + s₀ / 16 * ((r.traj+2 : ℕ) : ℝ) :=
    vol_exp hd ε h hv
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc) hν.le
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr ht) hδ.le
  have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hs) h₀.le
  have h₅ := mul_le_mul_of_nonneg_right (tube_le_small_div_16 hd ε h) (Nat.cast_nonneg (α := ℝ) Z)
  have h₆ : δ₀ ≤ s₀ := D0.etaE_le_small hd ε h (D0.tolerance hd ε h)
  have h₇ := mul_le_mul_of_nonneg_right h₆ (Nat.cast_nonneg (α := ℝ) Z)
  have h₈ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (size_fields r).1) h₀.le
  have h₉ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (size_fields r).2) h₀.le
  unfold MatJoint.charge
  push_cast at h₁ h₂ h₃ h₄ ⊢
  linarith only [hν,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,ha,
    mul_nonneg h₀.le (Nat.cast_nonneg (α := ℝ) Z),
    mul_nonneg h₀.le (Nat.cast_nonneg (α := ℝ) (P16K3.Terminal.size r))]

private theorem combine {R T A t b c u f q v : ℝ} {k l D n N : ℕ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hA : 1 ≤ A) (ht : 0 ≤ t) (hf : 0 ≤ f) (hu : 0 ≤ u)
    (hq : 1 ≤ q) (hq' : q ≤ Real.exp v) (hD : D ≤ 1)
    (X Y Z a : ℝ)
    (he : t * n + X + Y + v * N + a ≤ Z + c + t * b) :
    t^k * Real.exp t ^ n * (R^k * T^l * (A^D * Real.exp X)) * (f * u) *
      Real.exp Y * q^N * Real.exp a ≤
      A * (t * R)^k * T^l * Real.exp Z * (Real.exp c * u) *
        (Real.exp (t * b) * f) := by
  have hp := zero_le_one.trans hA
  have hq₀ := zero_le_one.trans hq
  have hd : A^D ≤ A := (pow_le_pow_right₀ hA hD).trans_eq (pow_one _)
  have hn : q^N ≤ Real.exp v ^ N := pow_le_pow_left₀ hq₀ hq' _
  refine le_trans (b := (t^k * R^k * T^l * f * u) * A^D *
       (Real.exp t ^ n * Real.exp X * Real.exp Y * q^N * Real.exp a)) (le_of_eq (by ring)) ?_
  rw [mul_pow]
  refine le_trans (b := (t^k * R^k * T^l * f * u) * A *
       (Real.exp Z * Real.exp c * Real.exp (t * b))) ?_ (le_of_eq (by ring))
  refine mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) ?_ (by positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ Real.exp t ^ n * Real.exp X * Real.exp Y)) (Real.exp_pos _).le) ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simpa only [mul_comm t (n:ℝ),mul_comm v (N:ℝ)] using he)

private theorem front_eq (I : IRec2 d) (rs : List (D4.Inc d)) (q : D4.Inc d)
    (hr : D4.rows I = rs ++ [q]) :
    frontMajor hd Q ε h p x w η M I =
    Real.exp (ν₀ * (((rs.map Prod.fst).map RowD.kappa).sum : ℝ)) *
      (rs.map (fun r => rowMajor hd Q ε h p x w η M (I,r))).prod := by
  unfold frontMajor
  rw [hr,List.dropLast_append_of_ne_nil (by simp),List.dropLast_singleton,List.append_nil]
  clear hr
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.cast_add,ih]
    rw [mul_add,Real.exp_add]
    ring

variable {I J : Part d x.t} {c : List (Part d x.t)} {idx : P21.Path.Index d x.t}
  {q : D4.Inc d} {rs : List (D4.Inc d)}

private theorem extent_field (I : IRec d) :
    I.Gst + 1 ≤ extent hd ε I ∧ I.kDeg ≤ extent hd ε I ∧ I.lCont ≤ extent hd ε I := by
  unfold extent
  rw [Nat.add_mul]
  omega

private theorem transfer (hr : 1 ≤ p.R) (ht : (L₀).block.g+1 < x.t)
    (hc : Context L₀ p x w c) (ho : isOpt L₀ p x c) (hI : I ∈ c)
    (hrw : D4.rows I.recd = rs ++ [q]) (hf : rs ∈ D4.product (D4.stopMenus L₀ x w I.recd.base))
    (hJ : FreeIso L₀ p x idx J) (hh : J.hist = I.hist)
    (he : J.recd.base.term = I.recd.base.term) (hs : J.recd.base.str = I.recd.base.str)
    (hp : J.recd.base.strPiv = I.recd.base.strPiv) (hmk : J.recd.base.tmark = I.recd.base.tmark) :
    let Z := extent hd ε I.recd.base
    (∃ u, D4.terminal I.hist = .wd u) ∧ degTotal I.intrinsic = I.recd.base.kDeg ∧
    cont I = I.recd.base.lCont ∧ rs.length + 1 ≤ Z ∧
    (I.recd.base.pad (L₀).block.toV1).card + 1 ≤ Z ∧
    I.recd.base.term.e + 1 - I.recd.base.term.s ≤ Z ∧
    I.cost ≤ 4*Z + q.1.kappa + ((rs.map Prod.fst).map RowD.kappa).sum := by
  dsimp only
  obtain ⟨hin,hu,hcost,hdec,hrows⟩ := from_frame (hc.decorate (List.ne_nil_of_mem hI)) hI
  obtain ⟨htm,hdeg,hcont,hpiv,hpad,hspan⟩ := geom_free hd Q ε h p x hr ht hJ
  have hk : J.recd.base.kDeg = I.recd.base.kDeg := by rw [IRec.kDeg,IRec.kDeg,hs,he]
  have hl : J.recd.base.lCont = I.recd.base.lCont := by rw [IRec.lCont,IRec.lCont,hs,he]
  have hg : J.recd.base.Gst = I.recd.base.Gst := by rw [IRec.Gst,IRec.Gst,hp,hmk]
  have hz : extent hd ε J.recd.base = extent hd ε I.recd.base := by
    rw [extent,extent,hk,hl,hg]
  have hpd : J.recd.base.pad (L₀).block.toV1 = I.recd.base.pad (L₀).block.toV1 := by
    unfold IRec.pad IRec.first IRec.last
    rw [hs,he]
  have hct : cont J = cont I := by unfold cont; rw [hh]
  rw [hh] at htm
  rw [hh,← hin,hk] at hdeg
  rw [hct,hl] at hcont
  rw [hp,hk] at hpiv
  rw [hpd,hz] at hpad
  rw [he,hz] at hspan
  obtain ⟨_,hk',hl'⟩ := extent_field hd ε I.recd.base
  have hlen := (S1.mem_product.mp hf).length_eq
  simp only [D4.stopMenus,List.length_map,List.length_zip] at hlen
  have hnr : rs.length + 1 ≤ extent hd ε I.recd.base := by omega
  refine ⟨htm,hdeg,hcont,hnr,hpad,hspan,?_⟩
  obtain ⟨u,htm⟩ := htm
  rw [D4.added,htm] at hdec
  have hnw : I.recd.base.tkind ≠ .wall := by rw [(ho I hI).1]; decide
  rw [hcost,IRec.cost,if_neg hnw,hdec,hu,hrows,hrw]
  simp only [List.map_append,List.map_singleton,List.length_append,List.length_map,
    List.length_singleton,List.sum_append,List.sum_singleton]
  unfold degTotal at hdeg
  omega

/-- One actual optional record, with either the original or the empty
obstacle set. The separate free record supplies only the history and
the stretch and terminal geometry. -/
theorem dartWeight_backbone (hr : 1 ≤ p.R) (ht : (L₀).block.g+1 < x.t)
    (hm : ∀ i, 0 < M i)
    (hc : Context L₀ p x w c) (ho : isOpt L₀ p x c) (hI : I ∈ c)
    (hq : Terminal I.recd q)
    (hJ : FreeIso L₀ p x idx J) (hh : J.hist = I.hist)
    (he : J.recd.base.term = I.recd.base.term) (hs : J.recd.base.str = I.recd.base.str)
    (hp : J.recd.base.strPiv = I.recd.base.strPiv) (hmk : J.recd.base.tmark = I.recd.base.tmark)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (ha : a (canonPart L₀ p I) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p I)).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1)) :
    dartWeight hd Q ε h p x w η M q₀ a (canonPart L₀ p I) ≤
      backbone hd ε h I.recd.base.kDeg I.recd.base.lCont I.recd.base.Gst *
        (Real.exp (MatJoint.charge hd ε h q.1) * rowMajor hd Q ε h p x w η M (I.recd,q)) *
        frontMajor hd Q ε h p x w η M I.recd := by
  obtain ⟨rs,hf,y,hrw,hat⟩ := split_rows (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1
  have hqy : q = y := by
    have hmem := hq.1
    rw [hrw] at hmem
    rcases List.mem_append.mp hmem with hmem|hmem
    · exact (hq.2 (S1.stop_of_front hf q hmem)).elim
    exact List.mem_singleton.mp hmem
  subst y
  obtain ⟨⟨u,htm⟩,hdeg,hcont,hn,hpad,hspan,hcost⟩ :=
    transfer hd Q ε h p x w hr ht hc ho hI hrw hf hJ hh he hs hp hmk
  obtain ⟨hdm,hf₁,hf₂⟩ := footprints hc ho hI htm hrw hf hpad
  have hw : 1 ≤ (L₀).block.Dc := Nat.succ_le_succ (Nat.zero_le _)
  have hv := volume_le hd hw htm hrw hf hat (extent_field hd ε I.recd.base).1 hn hspan
  have hex := exp_total hd ε h q.1 hv hcost hf₁ hf₂ _ ha
  have htags : tags L₀ x w (localPart x (canonPart L₀ p I)) = tags L₀ x w I := by
    have htm' : D4.terminal (localPart x (canonPart L₀ p I)).hist = .wd u := htm
    unfold tags D4.tagSets D4.declarations
    rw [htm',htm]
    rfl
  let R := fun r => rowMajor hd Q ε h p x w η M (I.recd,r)
  have hR : ∀ r, 0 ≤ R r :=
    fun r => mul_nonneg (norm_nonneg _) (rebate_nonneg x M hm _)
  have hF : 0 ≤ (rs.map R).prod := by
    refine List.prod_nonneg fun z hz => ?_
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact hR r
  have ho' : ((P7.ordered x [I]).map (rowMajor hd Q ε h p x w η M)).prod =
      (rs.map R).prod * R q := by
    simp [P7.ordered,hrw,List.map_map,Function.comp_def,R]
  have hmajor : major hd Q ε h p x w η M (canonPart L₀ p I) =
      ν₀ ^ degTotal I.intrinsic * Real.exp ν₀ ^ I.cost *
        oneOuter hd Q ε h p x w I *
        ((P7.ordered x [I]).map (rowMajor hd Q ε h p x w η M)).prod *
        Real.exp (δ₀ * ((sites' L₀ x I).card : ℝ)) := by
    rw [major_eq]
    simp only [oneOuter,Outer.demands,Outer.volume,htags]
    rfl
  have hA : 1 ≤ SCAn.A20.a20C (D0.layout hd ε).ε0 :=
    SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x)
  rw [dartWeight,hmajor,ho',front_eq hd Q ε h p x w η M I.recd rs q hrw,oneOuter,
    replayCost,hdeg,hcont]
  exact combine (mul_nonneg (by norm_num) (replayUnit_pos d).le) (thetaW_pos hd).le
    hA (D0.tube_pos hd ε h).le hF (hR q) hq₀ hq₁ hdm _ _ _ _ hex

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
