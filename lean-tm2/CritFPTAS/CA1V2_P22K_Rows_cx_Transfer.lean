import CritFPTAS.CA1V2_P22K_Rows_cx_Factor
import CritFPTAS.CA1V2_P22K_B2_DP

/-! # P22K. Projected rows, fixed phase count and the transfer on actual trials -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)}

theorem opts_mem (j : Des L p x) {r : List (Run.Event L p x)}
    {y : Loc L p x × RPol} (hy : y ∈ optsOf r j) : ∃ a ∈ r, y.1 = loc j a := by
  cases r with
  | nil => contradiction
  | cons e r =>
    rw [optsOf] at hy
    split at hy
    · exact ⟨e,List.mem_cons_self,by rw [List.mem_singleton.mp hy]⟩
    rcases List.mem_cons.mp hy with rfl|h
    · exact ⟨e,List.mem_cons_self,rfl⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨a,List.mem_cons_of_mem _ (List.mem_filter.mp ha).1,rfl⟩

theorem lift_opts (j : Des L p x) (rs : List (List (Run.Event L p x)))
    {ys} (hy : ys ∈ D4.product (rs.map fun r => optsOf r j)) :
    ∃ es ∈ D4.product rs, ys.map Prod.fst = es.map (loc j) := by
  induction rs generalizing ys with
  | nil =>
    rw [List.map_nil] at hy
    rw [List.mem_singleton.mp hy]
    exact ⟨[],List.mem_singleton_self _,rfl⟩
  | cons r rs ih =>
    rw [List.map_cons] at hy
    obtain ⟨y,hy',hm⟩ := List.mem_flatMap.mp hy
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a,ha,e⟩ := opts_mem j hy'
    obtain ⟨es,hes,eq⟩ := ih hys
    refine ⟨a::es,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨es,hes,rfl⟩⟩,?_⟩
    rw [List.map_cons, List.map_cons, e, eq]

theorem fixed_full (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (j : Des L p x) {ys}
    (hy : ys ∈ D4.product ((frows Q L p x w ρ u R).map fun r => optsOf r j)) :
    ((ys.map Prod.fst).map Loc.full).sum = fullAt R j := by
  obtain ⟨es,hes,hmap⟩ := lift_opts j _ hy
  obtain ⟨A,hperm,haux,_⟩ := completion hR (frows_sub hes).1
  have hn : (A.flatMap fun a => a.term.full) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hi
    obtain ⟨_,_,_,_,he,_⟩ := (haux a ha).2
    rw [he] at hm
    contradiction
  rw [hmap,full_sum,List.count_eq_length_filter,
    ((hperm.flatMap_right fun a => a.term.full).filter _).length_eq,
    List.flatMap_append,hn,List.append_nil]
  simp only [Bool.beq_eq_decide_eq,fullAt]

abbrev State := Cell → ℕ → RPol

def action (j : Des L p x) (G : State) (c : Cell) (o : ℕ) (y : Loc L p x) : RPol :=
  if y.ws.length ≤ 1 then
    MvPolynomial.C (y.factor j c) *
      (match y.effect j c with
      | none => 0
      | some c' => G c' (o + y.opens))
  else 0

theorem step_eq (j : Des L p x) (r : List (Loc L p x × RPol)) (G : State) (c : Cell) (o : ℕ) :
    rowStep j r G c o = (r.map fun y => y.2 * action j G c o y.1).sum := by
  unfold rowStep action
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  split
  · rw [mul_assoc]; rfl
  · rw [mul_zero]


theorem frame_time (hw : x.P.live w) {k : Fin x.t} {b : Trial}
    {v : x.V} {G : Label p x → D11.Context x} (hf : P22.frame p x w k b = some (v,G)) :
    D11.atSite x w v = D10.time k b := by
  let a : Label p x := ⟨⟨0,Nat.zero_lt_succ _⟩,Fin.elim0⟩
  have he : (G a).site = v := by
    unfold P22.frame at hf
    split at hf
    · cases hf; rfl
    split at hf
    · obtain ⟨v',_,h⟩ := Option.map_eq_some_iff.mp hf
      cases h; rfl
    · contradiction
  rw [← he,(Reports.frame_report p x w hw k b hf a).2]
  exact atSite_vertex x w hw ⟨_,Nat.lt_succ_of_le (Reports.time_le x k b)⟩

def direct (w : Word d x.t) (j : Des L p x) : List (Run.Event L p x) → State → State
  | [], _ => fun _ _ => 0
  | a :: _, H => fun c o =>
    if isRcdEv a then action j H c o (loc j a)
    else cellSum w (D11.atSite x w a.site) a.trial a.site j (action j H c o)

theorem direct_eq (hd : 2 ≤ d) (hw : x.P.live w)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (h₁ : AV1 w u (wD R)) {j : Des L p x} (hj : j ∈ wD R)
    (r : List (Run.Event L p x)) (hr : r ∈ frows Q L p x w ρ u R) :
    rowStep j (optsOf r j) = direct w j r := by
  funext H c o
  rw [step_eq]
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp ((fixRows_perm isRcd _ R hR).subset hs) with h|h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨rs,hrs,he'⟩ := mem_product_mem hR e he
    obtain ⟨hrs',hk'⟩ := List.mem_filter.mp hrs
    have hrc : isRcdEv e = true := by
      simpa [isRcdEv] using rcd_kind Q L p x w ρ u hrs' hk' he'
    simp [okEv,hrc,direct,optsOf]
  obtain ⟨hm,hb⟩ := List.mem_filter.mp h
  obtain ⟨k,b,v,G,hf,rfl⟩ := mem_rows Q L p x w ρ u hm
  have hbr : trialKind b ≠ .rcd := by rw [isRcd_offers] at hb; simpa using hb
  rw [opts_aux hd hw hf hbr h₁ j hj]
  rw [Run.offers,List.filter_cons_of_pos (by simp [okEv,Run.Event.Valid]),direct]
  simp only [isRcdEv,frame_time hw hf,hbr,decide_false, Bool.false_eq_true,if_false]

/-- The remaining transfer acts on the actual trial sites and the retained record writes.
It uses no labels, code lengths, table products or menu enumeration. -/
def Transfer (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (R : List (Run.Event L p x)) : Prop :=
  ∀ j ∈ wD R, (frows Q L p x w ρ u R).foldr (direct w j) (fin (fullAt R j))
    (.empty,false) 0 = target w R j

theorem sweep_of_transfer (hd : 2 ≤ d) (hw : x.P.live w)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (h₁ : AV1 w u (wD R)) (ht : Transfer Q w ρ u R) :
    Sweep Q L p x w ρ u R := by
  intro j hj
  rw [sum_eq_run j (fullAt R j) _ (fun _ hy => fixed_full hR j hy),← ht j hj]
  suffices h : ∀ rs : List (List (Run.Event L p x)), rs ⊆ frows Q L p x w ρ u R →
      runRows j (rs.map fun r => optsOf r j) (fin (fullAt R j)) =
      rs.foldr (direct w j) (fin (fullAt R j)) by rw [h _ (List.Subset.refl _)]
  intro rs
  induction rs with
  | nil => intro; rfl
  | cons r rs ih =>
    intro hs
    have h := direct_eq hd hw hR h₁ hj r (hs List.mem_cons_self)
    rw [List.map_cons,runRows,List.foldr_cons,List.foldr_cons,h]
    exact congrArg (direct w j r) (ih (fun _ ha => hs (List.mem_cons_of_mem _ ha)))

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
