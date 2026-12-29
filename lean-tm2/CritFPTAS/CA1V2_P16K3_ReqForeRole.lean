import CritFPTAS.CA1V2_P16K3_ReqForeSum
import CritFPTAS.CA1V2_P16K3_ReqRoleRows
import CritFPTAS.CA1V2_P22K_A2_1_cx_Frames

/-! A real forecast row has no scalar or matrix destination. Its
clipped incarnation is recovered from the word mark, issuing pivot,
terminal role and forecast key alone. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFore
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d)
def slot (q : D4.Inc d) : Fin d :=
  if hq : q.1.slot.getD 0 < d then ⟨_,hq⟩ else ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 2) hd⟩

def label (q : D4.Inc d) : Key d := key (slot hd q) q
def role (q : D4.Inc d) := q.2.nm.map TieName.role

def decode (wd i : ℕ) (r : Option Role) (k : Key d) : D4.Inc d :=
  Joint.foreLabel wd i (r.map fun a => ⟨[],wd,a,false⟩) k.1 (symbol k) (radius k)

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I : Part d x.t} {hs : List (Replay d x.t)} {q : D4.Inc d}

theorem real_menu (hc : c ∈ D8.placements L p x w) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hf : q.1.ch = .fore) :
    ∃ s, q ∈ menu L x w q.2.wd q.1.pos q.2.nm s := by
  obtain ⟨fs,F,hF,q₀,hq₀,ha,hfs,_⟩ := P22.K.A2.CX.frame_of hc hI hq
  have he := (P7K.S3w.arrows_same ha).ch.symm.trans hf
  have hqq : q = q₀ := by simpa [D4.arrows,D4.demand,he] using ha
  subst q₀
  obtain ⟨hist,histF⟩ := hfs F hF
  rcases P7K.S1.Geo.frame_row_shape x w histF hq₀ with ⟨hst,_⟩|⟨wd,n,s,hu,_⟩
  · rw [hf] at hst
    contradiction
  obtain ⟨hdw,hn,_,_,hr⟩ := P7K.S3w.atSlot_facts hu
  refine ⟨s,mem_filter.mpr ⟨?_,hf⟩⟩
  have ho : Joint.offered q = q := by
    simp [Joint.offered,Joint.plain,ReqLayout.scal,D4.eraseRow,D4.eraseOut,
      Joint.eraseMatrix,D4.demand,hf,hr.out]
  rw [hdw,hn]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hu,ho⟩)

theorem real_decode (hc : c ∈ D8.placements L p x w)
    (hdc : c ∈ D4.decorate L p x w hs) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hf : q.1.ch = .fore) :
    ReqRole.clip q = decode I.recd.base.tmark q.1.pos (role q) (label hd q) := by
  obtain ⟨s,hmenu⟩ := real_menu hc hI hq hf
  obtain ⟨he,hz,_⟩ := Joint.bucket_fore (mem_filter.mp hmenu).1 hf
  have hback : q ∈ ReqLayout.back I := by
    rw [show D4.rows I.recd = ReqLayout.front I ++ ReqLayout.back I
      from (List.take_append_drop _ _).symm] at hq
    rcases List.mem_append.mp hq with ha|ha
    · have hb := (ReqRole.front_fields hdc hI ha).1
      rw [hf] at hb
      contradiction
    · exact ha
  have hwd := (ReqRole.back_fields hdc hI hback).2
  have hnm : q.2.nm ∈ ReqRole.names (D4.terminal I.hist) := by
    rw [← ReqRole.back_names hdc hI]
    exact List.mem_map_of_mem hback
  have hn : q.2.nm.map (fun n => {n with desc := []}) =
      (role q).map fun a => (⟨[],I.recd.base.tmark,a,false⟩ : TieName d) := by
    rw [(ReqLayout.front_spec hdc hI).2.2.1]
    unfold role
    generalize D4.terminal I.hist = z at hnm ⊢
    cases z with
    | ob => simp [ReqRole.names] at hnm
    | wd u =>
      cases hu : u.st <;> simp [ReqRole.names,hu] at hnm
      · rcases hnm with hn|hn <;> simp [hn,D4.mark,hu,WSt.cdPiv]
      · simp [hnm,D4.mark,hu,WSt.cdPiv]
      · simp [hnm]
  have hslot : slot hd q = s := by
    have hs' : q.1.slot = some s.val := congrArg (fun y => y.1.slot) he
    apply Fin.ext
    simp [slot,hs',s.isLt]
  have ht : symbol (label hd q) = q.1.term ∧ radius (label hd q) = q.1.rho := by
    by_cases hz' : q.1.term = .z4
    · simp [symbol,radius,label,key,hz']
    · simp [symbol,radius,label,key,hz',hz hz']
  have hc' (wd i : ℕ) (n : Option (TieName d)) (s : Fin d) (t : CTerm) (r : ℕ) :
      ReqRole.clip (Joint.foreLabel wd i n s t r) =
      Joint.foreLabel wd i (n.map fun b => {b with desc := []}) s t r := by
    cases n <;> rfl
  refine (congrArg ReqRole.clip he).trans ?_
  rw [hc',hn,hwd,decode,ht.1,ht.2]
  exact congrArg (fun j => Joint.foreLabel _ _ _ j _ _) hslot.symm

section Self
variable (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)

theorem self_decode (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {u : CanonPart d x.t} (hu : u ∈ γ.image Prod.fst)
    (hq : q ∈ D4.rows u.core.recd) (hf : q.1.ch = .fore) :
    ReqRole.clip q = decode u.core.recd.base.tmark q.1.pos (role q) (label hd q) := by
  obtain ⟨j,I,hI,hU⟩ := self_place hd Q ε h p x w η hx hw hγ hu
  rw [← hU] at hq ⊢
  exact real_decode hd (c := (C₀).get j.1) (I := I) (List.get_mem C₀ j.1)
    (ReqLayout.decorated hd Q ε h p x w hx j) hI hq hf

theorem atom_decode (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {a : ReqRole.Atom d x.t} (ha : a ∈ ReqRole.encode γ)
    (hq : a.row = some q) (hf : q.1.ch = .fore) :
    q = decode a.mark q.1.pos (role q) (label hd q) := by
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
  obtain ⟨r,hr,rfl⟩ := ReqRole.row_of_atom hau hq
  rw [ReqRole.mark_eq hau]
  have hrole : role (ReqRole.clip r) = role r := by
    simp [role,ReqRole.clip,Option.map_map,Function.comp_def]
  rw [hrole]
  exact self_decode hd Q ε h p x w η hx hw hγ hu (List.mem_of_mem_drop hr) hf

theorem atom_sink (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {a : ReqRole.Atom d x.t} (ha : a ∈ ReqRole.encode γ)
    (hq : a.row = some q) (hf : q.1.ch = .fore) (b : ReqRole.Atom d x.t) :
    ¬ ReqRole.sends a b := by
  rintro ⟨z,hz,ht,_⟩
  obtain rfl := Option.some.inj (hz.symm.trans hq)
  rw [atom_decode hd Q ε h p x w η hx hw hγ ha hq hf] at ht
  contradiction

end Self

theorem role_mass (ε : ℝ) (h : 0 < ε) (wd i : ℕ) (r : Option Role) (S : Finset (D4.Inc d))
    (hs : ∀ q ∈ S, q = decode wd i r (label hd q)) :
    ∑ q ∈ S, μ hd ε h q ≤ 1 := by
  have hi : Set.InjOn (label hd) S := by
    intro q hq y hy he
    exact (hs q hq).trans ((congrArg (decode wd i r) he).trans (hs y hy).symm)
  refine le_trans ?_ (key_inj_mass hd ε h S (label hd) hi)
  exact le_of_eq (sum_congr rfl fun q _ => (key_eq hd ε h _ q).symm)

section Modes
variable (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₁" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "s₀" => (D0.small hd ε)
local notation "V₀" => (root hd Q ε h p x w η)
local notation "A₀" => (factor hd ε h)
local notation "M₀" => (total hd ε h)
local notation "R₀" => (row hd Q ε h p x w η H)

/-- For each issuing pivot and clipped label take one actual occurrence,
possibly from a different component for every label. -/
theorem mode_sq (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (J : Finset (Fin x.t)) (T : Fin x.t → Finset (D4.Inc d))
    (k : ℕ) (wd : Fin x.t → ℕ) (r : Option Role) (f : Fin x.t → D4.Inc d → ℝ)
    (hT : ∀ i ∈ J, ∀ q ∈ T i, ∃ γ, ReqSelf.goodSelf hd Q ε h p x w η γ ∧
      ∃ u ∈ γ.image Prod.fst, u.core.recd.base.tmark = wd i ∧
        u.core.recd.base.term.span = k ∧ ∃ z ∈ D4.rows u.core.recd,
          z.1.ch = .fore ∧ z.1.pos = i.val ∧ role z = r ∧ ReqRole.clip z = q ∧
          f i q = raise hd ε h z.1 * R₀ (u.core.recd,z)) :
    ∑ i ∈ J, (Real.exp (-(2*s₀*k)) * (∑ q ∈ T i, f i q))^2 ≤
      Real.exp (-(s₀*k)) * base hd ε h * E₁ := by
  refine paid_sq hd Q ε h p x w η a ht (x.P.sdl_bareLive_of_live w hw)
    J (fun i => i.castSucc) (fun _ _ _ _ he => Fin.ext (congrArg (fun z : Fin (x.t+1) => z.val) he))
    k (fun i => ∑ q ∈ T i, f i q) ?_
  intro i hi
  have hh (q) (hq : q ∈ T i) :
      q = decode (wd i) i.val r (label hd q) ∧
      0 ≤ f i q ∧ f i q ≤ A₀ k * M₀ * μ hd ε h q * V₀ i.castSucc := by
    obtain ⟨γ,hγ,u,hu,hu₁,hu₂,z,hz,hf,hpos,hr,rfl,he⟩ := hT i hi q hq
    have hdec := self_decode hd Q ε h p x w η hx hw hγ hu hz hf
    rw [hu₁,hpos,hr] at hdec
    rw [he]
    refine ⟨hdec,mul_nonneg (Real.exp_pos _).le (row_nn ..),?_⟩
    have hrow := key_actual hd Q ε h p x w η H hx ht hw hγ hu hz hf i hpos (slot hd z)
    rw [hu₂,key_eq] at hrow
    exact hrow
  have hm := role_mass hd ε h (wd i) i.val r (T i) (fun q hq => (hh q hq).1)
  refine ⟨sum_nonneg (fun q hq => (hh q hq).2.1),?_⟩
  refine (sum_le_sum (fun q hq => (hh q hq).2.2)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg (factor_pos ..).le (total_pos ..).le) hm) (root_nn ..)

end Modes
end CritFPTAS.CA1V2J.P16.P16K3.ReqFore
end
