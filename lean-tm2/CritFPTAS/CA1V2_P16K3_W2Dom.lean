import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp

/-! Expand active requests before decomposing the decorated placement.
The emitter set can then be restricted to the reader's connected component
whenever individual edge prices are antitone in the allowed emitter set. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.W2Dom
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "T₀" => (CanonPart d x.t)
local notation "F₀" => (canonPart L₀ p)

/-- Exact expansion at a fixed price for every reader-emitter pair. -/
theorem product_eq (hx : OK (L₀).K ε p x) (partW : T₀ → ℝ) (edgeW : P7.Entry d → T₀ → ℝ)
    (r : PlacedReq hd Q ε h p x w) :
    let c := r.1.1.2
    (∏ i : Fin c.length, partW (F₀ (c.get i)) *
      ∏ q : Fin (D4.rows (c.get i).recd).length,
        if A₀ ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
          ∑ j : Fin c.length, edgeW ((c.get i).recd, (D4.rows (c.get i).recd).get q) (F₀ (c.get j))
        else 1) =
      ∑ f ∈ validChoices hd Q ε h p x w η r,
        ∏ γ ∈ mkComp hd Q ε h p x w r f, compWeight partW edgeW γ := by
  intro c
  let act := A₀
  let RowIdx := (i : Fin c.length) × Fin (D4.rows (c.get i).recd).length
  let opts : RowIdx → Finset (Option (Fin c.length)) := fun iq =>
    if act ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2) then
      (Finset.univ : Finset (Fin c.length)).image some
    else {none}
  let term : (iq : RowIdx) → Option (Fin c.length) → ℝ := fun iq opt =>
    match opt with
    | none => 1
    | some j => edgeW ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2)
        (W2.canonPart L₀ p (c.get j))
  have hprod_expand :
      (∏ i : Fin c.length,
        ∏ q : Fin (D4.rows (c.get i).recd).length,
          if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
            ∑ j : Fin c.length,
              edgeW ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                (W2.canonPart L₀ p (c.get j))
          else 1) =
      ∑ f ∈ W2.validChoices hd Q ε h p x w η r,
        ∏ i : Fin c.length,
          (List.zipWith (fun q opt =>
            match opt with
            | none => (1 : ℝ)
            | some tgt => edgeW ((c.get i).recd, q) tgt)
            (D4.rows (c.get i).recd)
            ((List.finRange (D4.rows (c.get i).recd).length).map fun q =>
              (f i q).map fun j => W2.canonPart L₀ p (c.get j))).prod := by
    have hsigma :
        (∏ i : Fin c.length,
          ∏ q : Fin (D4.rows (c.get i).recd).length,
            if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
              ∑ j : Fin c.length,
                edgeW ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                  (W2.canonPart L₀ p (c.get j))
            else 1) =
        ∏ iq : RowIdx, ∑ opt ∈ opts iq, term iq opt := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
      dsimp only [opts, term]
      split_ifs with ha
      · rw [Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
      · simp
    rw [hsigma, Finset.prod_univ_sum]
    -- Biject `g ∈ Fintype.piFinset opts` with `W2.validChoices η r`:
    refine Finset.sum_bij (fun g _ i q => g ⟨i, q⟩) ?_ ?_ ?_ ?_
    · intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i q => ?_⟩
      have hmem := Fintype.mem_piFinset.mp hg ⟨i, q⟩
      dsimp only [opts] at hmem
      by_cases ha : act ((c.get i).recd, (D4.rows (c.get i).recd).get q)
      · rw [if_pos ha] at hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        dsimp only; rw [← hj]; exact iff_of_true rfl ha
      · rw [if_neg ha] at hmem
        dsimp only; rw [Finset.mem_singleton.mp hmem]; exact iff_of_false Bool.false_ne_true ha
    · intro g₁ _ g₂ _ he
      funext ⟨i, q⟩
      exact congrFun (congrFun he i) q
    · intro f hf
      have hvc := (Finset.mem_filter.mp hf).2
      refine ⟨fun iq => f iq.1 iq.2, Fintype.mem_piFinset.mpr fun iq => ?_, rfl⟩
      dsimp only [opts]
      by_cases ha : act ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2)
      · rw [if_pos ha]
        cases hfiq : f iq.1 iq.2 with
        | none => have := (hvc iq.1 iq.2).mpr ha; simp [hfiq] at this
        | some j => exact Finset.mem_image_of_mem some (Finset.mem_univ j)
      · rw [if_neg ha]
        cases hfiq : f iq.1 iq.2 with
        | none => exact Finset.mem_singleton_self none
        | some j => exact absurd ((hvc iq.1 iq.2).mp (by simp [hfiq])) ha
    · intro g _
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hzip : ∀ (l : List (D4.Inc d)) (f0 : Fin l.length → Option (Fin c.length)),
          (List.zipWith (fun q opt =>
            match opt with
            | none => (1 : ℝ)
            | some tgt => edgeW ((c.get i).recd, q) tgt)
            l ((List.finRange l.length).map fun q => (f0 q).map fun j => W2.canonPart L₀ p (c.get j))).prod =
          ∏ q : Fin l.length,
            match f0 q with
            | none => 1
            | some j => edgeW ((c.get i).recd, l.get q) (W2.canonPart L₀ p (c.get j)) := by
        intro l f0
        rw [← Fin.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange, List.getElem_ofFn,
          Fin.cast_mk]
        cases f0 ⟨k, by simpa using hk₂⟩ <;> rfl
      exact (hzip (D4.rows (c.get i).recd) (fun q => g ⟨i, q⟩)).symm
  rw [Finset.prod_mul_distrib, hprod_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mkComp_prod hd Q ε h p x w hx partW edgeW r f, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold W2.nodeWeight W2.mkNode
  dsimp only [c]
  have hrecd : (W2.canonPart L₀ p (r.1.1.2.get i)).core.recd = (r.1.1.2.get i).recd := rfl
  rw [hrecd]
  congr 3
  funext q opt
  cases opt <;> rfl

/-- Exact expansion at a fixed price for every reader-emitter pair. -/
theorem product_eq_nodes (hx : OK (L₀).K ε p x) (partW : T₀ → ℝ) (edgeW : P7.Entry d → T₀ → ℝ)
    (r : PlacedReq hd Q ε h p x w) :
    let c := r.1.1.2
    (∏ i : Fin c.length, partW (F₀ (c.get i)) *
      ∏ q : Fin (D4.rows (c.get i).recd).length,
        if A₀ ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
          ∑ j : Fin c.length, edgeW ((c.get i).recd, (D4.rows (c.get i).recd).get q) (F₀ (c.get j))
        else 1) =
      ∑ f ∈ validChoices hd Q ε h p x w η r,
        ∏ i : Fin c.length, nodeWeight partW edgeW (mkNode hd Q ε h p x w r f i) := by

  refine (product_eq hd Q ε h p x w η hx partW edgeW r).trans ?_
  exact sum_congr rfl fun f _ => mkComp_prod hd Q ε h p x w hx partW edgeW r f

private theorem zip_prod_mono {α β : Type*} (f g : α → β → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) (hfg : ∀ a b, f a b ≤ g a b) (l : List α) (u : List β) :
    0 ≤ (List.zipWith f l u).prod ∧ (List.zipWith f l u).prod ≤ (List.zipWith g l u).prod := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    cases u with
    | nil => simp
    | cons b u =>
      simp only [List.zipWith_cons_cons,List.prod_cons]
      obtain ⟨h₀,h₁⟩ := ih u
      exact ⟨mul_nonneg (hf a b) h₀,mul_le_mul (hfg a b) h₁ h₀ ((hf a b).trans (hfg a b))⟩

/-- Monotonicity in all local edge costs, without any restriction on node lists. -/
theorem comp_mono {t : ℕ} {partW : CanonPart d t → ℝ} {f g : P7.Entry d → CanonPart d t → ℝ}
    (hp : ∀ a, 0 ≤ partW a) (hf : ∀ e b, 0 ≤ f e b) (hfg : ∀ e b, f e b ≤ g e b)
    (γ : CanonComp d t) :
    compWeight partW f γ ≤ compWeight partW g γ := by
  refine prod_le_prod₀ (fun a _ => nodeWeight_nonneg hp hf a) fun a _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hp a.1)
  let edge (F : P7.Entry d → CanonPart d t → ℝ) (q : D4.Inc d) (b : Option (CanonPart d t)) :=
    match b with
    | none => (1 : ℝ)
    | some u => F (a.1.core.recd,q) u
  have he := zip_prod_mono (edge f) (edge g)
    (by intro q b; cases b; exact zero_le_one; rename_i u; exact hf (a.1.core.recd,q) u)
    (by intro q b; cases b; exact le_rfl; rename_i u; exact hfg (a.1.core.recd,q) u) (D4.rows a.1.core.recd) a.2
  exact he.2

/-- Each component uses only canonical parts from the original placement. -/
theorem parts_sub (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    {γ : CanonComp d x.t} (hγ : γ ∈ mkComp hd Q ε h p x w r f) :
    γ.image Prod.fst ⊆ univ.image (fun i : Fin r.1.1.2.length => F₀ (r.1.1.2.get i)) := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp hγ
  intro a ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

/-- Restrict each reader's prices to its connected component after summing choices. -/
theorem product_le (hx : OK (L₀).K ε p x)
    (partW : T₀ → ℝ) (edgeW : Finset T₀ → P7.Entry d → T₀ → ℝ)
    (hpW : ∀ u, 0 ≤ partW u) (heW : ∀ G e t, 0 ≤ edgeW G e t)
    (hanti : ∀ {G K}, G ⊆ K → ∀ e t, edgeW K e t ≤ edgeW G e t)
    (r : PlacedReq hd Q ε h p x w) :
    let c := r.1.1.2
    let G := univ.image (fun i : Fin c.length => F₀ (c.get i))
    (∏ i : Fin c.length, partW (F₀ (c.get i)) *
      ∏ q : Fin (D4.rows (c.get i).recd).length,
        if A₀ ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
          ∑ j : Fin c.length, edgeW G ((c.get i).recd, (D4.rows (c.get i).recd).get q) (F₀ (c.get j))
        else 1) ≤
      ∑ f ∈ validChoices hd Q ε h p x w η r,
        ∏ γ ∈ mkComp hd Q ε h p x w r f, compWeight partW (edgeW (γ.image Prod.fst)) γ := by
  intro c G
  have hx' := product_eq hd Q ε h p x w η hx partW (edgeW G) r
  refine le_trans (le_of_eq hx') ?_
  refine sum_le_sum fun f _ =>
    prod_le_prod₀ (fun γ _ => compWeight_nonneg hpW (heW G) γ) fun γ hγ => ?_
  exact comp_mono hpW (heW G) (hanti (parts_sub hd Q ε h p x w r f hγ)) γ

section Paid
variable (L : Plan d) (p' : Par) (x' : Instc d)

/-- Both time sites and matrix output darts occur in the enlarged footprint. -/
def fp (γ : CanonComp d x'.t) : Finset (Site' x') :=
  γ.biUnion (fun n => sites' L x' n.1.core)

theorem fp_eq (c : List (Part d x'.t)) (γ : CanonComp d x'.t)
    (hc : (c.map (canonPart L p')).toFinset = γ.image Prod.fst) :
    fp L x' γ = footprint' L x' c := by
  have he : fp L x' γ =
      (γ.image Prod.fst).biUnion (fun u => sites' L x' u.core) := by
    ext v
    simp only [fp,mem_biUnion]
    constructor
    · rintro ⟨u,hu,hv⟩
      exact ⟨u.1,mem_image_of_mem _ hu,hv⟩
    · rintro ⟨a,ha,hv⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      exact ⟨u,hu,hv⟩
  rw [he, ← hc]
  clear hc he γ
  induction c with
  | nil => simp [footprint'_nil]
  | cons I c ih =>
    rw [List.map_cons, List.toFinset_cons, biUnion_insert, ih, footprint'_cons]
    rfl

end Paid

theorem fp_mkComp (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    (mkComp hd Q ε h p x w r f).biUnion (fp L₀ x) = footprint' L₀ x r.1.1.2 := by
  rw [← fp_eq L₀ p x r.1.1.2 _ (mkComp_parts_toFinset hd Q ε h p x w r f).symm]
  ext s
  simp only [fp,mem_biUnion,id_eq]
  constructor
  · rintro ⟨γ,hγ,n,hn,hs⟩
    exact ⟨n,⟨γ,hγ,hn⟩,hs⟩
  · rintro ⟨n,⟨γ,hγ,hn⟩,hs⟩
    exact ⟨γ,hγ,n,hn,hs⟩


/-- The local footprint payment and indicator attached to a component. -/
def paid (L : Plan d) (X : Instc d) (P : CanonPart d X.t → ℝ)
    (E : Finset (CanonPart d X.t) → P7.Entry d → CanonPart d X.t → ℝ)
    (δ : ℝ) (good : CanonComp d X.t → Prop) (γ : CanonComp d X.t) : ℝ :=
  if good γ then Real.exp (δ * (fp L X γ).card) * compWeight P (E (γ.image Prod.fst)) γ else 0

theorem paid_nn (partW : T₀ → ℝ) (edgeW : Finset T₀ → P7.Entry d → T₀ → ℝ)
    (hpW : ∀ u, 0 ≤ partW u) (heW : ∀ G e t, 0 ≤ edgeW G e t)
    (δ : ℝ) (good : CanonComp d x.t → Prop) (γ : CanonComp d x.t) :
    0 ≤ paid L₀ x partW edgeW δ good γ := by
  unfold paid
  split
  · exact mul_nonneg (Real.exp_pos _).le (compWeight_nonneg hpW (heW (γ.image Prod.fst)) γ)
  · exact le_rfl

theorem product_le_paid (hx : OK (L₀).K ε p x)
    (partW : T₀ → ℝ) (edgeW : Finset T₀ → P7.Entry d → T₀ → ℝ)
    (hpW : ∀ u, 0 ≤ partW u) (heW : ∀ G e t, 0 ≤ edgeW G e t)
    (hanti : ∀ {G K}, G ⊆ K → ∀ e t, edgeW K e t ≤ edgeW G e t)
    (r : PlacedReq hd Q ε h p x w) (δ : ℝ) (hδ : 0 ≤ δ)
    (good : CanonComp d x.t → Prop)
    (hgood : ∀ f γ, γ ∈ mkComp hd Q ε h p x w r f →
      (P7.Matrix.darts x (P7.matrixRows x r.1.1.2)).Nodup → good γ) :
    let c := r.1.1.2
    let G := univ.image (fun i : Fin c.length => F₀ (c.get i))
    ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1:ℂ) else 0‖ *
      Real.exp (δ * (footprint' L₀ x c).card) *
      (∏ i : Fin c.length, partW (F₀ (c.get i)) *
        ∏ q : Fin (D4.rows (c.get i).recd).length,
          if A₀ ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
            ∑ j : Fin c.length, edgeW G ((c.get i).recd, (D4.rows (c.get i).recd).get q) (F₀ (c.get j))
          else 1) ≤
      ∑ f ∈ validChoices hd Q ε h p x w η r,
        ∏ γ ∈ mkComp hd Q ε h p x w r f, paid L₀ x partW edgeW δ good γ := by
  intro c G
  by_cases hdart : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup
  · rw [if_pos hdart,norm_one,one_mul]
    have heq := product_le hd Q ε h p x w η hx partW edgeW hpW heW hanti r
    refine (mul_le_mul_of_nonneg_left heq (Real.exp_pos _).le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun f _ => ?_
    have hcard : ((mkComp hd Q ε h p x w r f).biUnion (fp L₀ x)).card ≤
        ∑ γ ∈ mkComp hd Q ε h p x w r f, (fp L₀ x γ).card := card_biUnion_le
    rw [fp_mkComp] at hcard
    have hex : Real.exp (δ * ((footprint' L₀ x c).card : ℝ)) ≤
        ∏ γ ∈ mkComp hd Q ε h p x w r f, Real.exp (δ * ((fp L₀ x γ).card : ℝ)) := by
      rw [← Real.exp_sum, ← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hδ)
    have hprod : 0 ≤ ∏ γ ∈ mkComp hd Q ε h p x w r f, compWeight partW (edgeW (γ.image Prod.fst)) γ :=
      prod_nonneg fun γ _ => compWeight_nonneg hpW (heW (γ.image Prod.fst)) γ
    refine (mul_le_mul_of_nonneg_right hex hprod).trans_eq ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun γ hγ => ?_
    rw [paid,if_pos (hgood f γ hγ hdart)]
  · rw [if_neg hdart,norm_zero,zero_mul,zero_mul]
    exact sum_nonneg fun _ _ => prod_nonneg fun γ _ =>
      paid_nn hd Q ε h x partW edgeW hpW heW δ good γ


end CritFPTAS.CA1V2J.P16.P16K3.W2Dom
end
