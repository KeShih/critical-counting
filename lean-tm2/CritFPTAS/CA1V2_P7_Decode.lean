import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Address

/-!
# P7. Decoding the prescription masks

The negative mask is stored only at vertices reached by the trie.
The containment test in D8.entries ensures that these bits determine it.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 SC.Proj
variable {d : ℕ} (L : Plan d) (x : Instc d)

set_option maxHeartbeats 480000

section Decode
open D5
open private SC.Proj.N.mem_blockPos from CritFPTAS.SCProjN_k1_mean_zero
variable {n : ℕ}
private theorem read_children {α : Type} {f g : α → Bits} {P : α → Prop}
    (h : ∀ i u v, f i ++ u = g i ++ v → u = v ∧ P i)
    (l : List α) (u v : Bits) (he : l.flatMap f ++ u = l.flatMap g ++ v) :
    u = v ∧ ∀ i ∈ l, P i := by
  induction l with
  | nil => simpa using he
  | cons i l ih =>
    simp only [List.flatMap_cons,List.append_assoc] at he
    obtain ⟨ht,hi⟩ := h i _ _ he
    obtain ⟨hu,hl⟩ := ih ht
    exact ⟨hu,by simpa using And.intro hi hl⟩

private def SameSub (T U : Finset (Pos n)) (h : ℕ) (v : Pos n) :=
  ∀ z, v <+: z → z.length < v.length+h → (z ∈ T ↔ z ∈ U)

private theorem read_trie {A B T U : Finset (Pos n)}
    (ht : T ⊆ A) (hu : U ⊆ B) (h : ℕ) (v : Pos n) (s t : Bits)
    (he : trie ∅ A T h v ++ s = trie ∅ B U h v ++ t) :
    s = t ∧ SameSub T U h v := by
  induction h generalizing v s t with
  | zero =>
    exact ⟨he,fun z hv hl => False.elim ((not_lt_of_ge hv.length_le) hl)⟩
  | succ h ih =>
    rw [trie,trie,empty_union,empty_union] at he
    split at he <;> split at he
    · simp only [List.cons_append,List.nil_append,List.cons.injEq,true_and,
        decide_eq_decide] at he
      obtain ⟨_,hv,he⟩ := he
      obtain ⟨hs,hh⟩ := read_children (P := fun i => SameSub T U h (v ++ [i]))
        (fun i => ih (v ++ [i])) _ _ _ he
      refine ⟨hs,?_⟩
      intro z hz hl
      obtain ⟨w,rfl⟩ := hz
      cases w with
      | nil => simpa using hv
      | cons i w =>
        apply hh i (by simp)
        · exact ⟨w,by simp⟩
        · simp at hl ⊢; omega
    · simp at he
    · simp at he
    · rename_i ha hb
      refine ⟨(List.cons.inj he).2,fun z hz _ => ⟨fun h => False.elim ?_,fun h => False.elim ?_⟩⟩
      · exact ha ⟨z,mem_filter.mpr ⟨ht h,hz⟩⟩
      · exact hb ⟨z,mem_filter.mpr ⟨hu h,hz⟩⟩

theorem same_neg (hl : 1 ≤ L.block.Lblk) {a a' : Request x}
    {b b' : ℕ} {A B T U : Mask d} (hA : A ∈ (roots L x a).powerset)
    (hT : T ∈ A.powerset) (hB : B ∈ (roots L x a').powerset) (hU : U ∈ B.powerset)
    (hr : a.inc.1.rho = a'.inc.1.rho)
    (he : lowBits x a b A T = lowBits x a' b' B U) : T = U := by
  simp only [lowBits,List.cons.injEq,true_and,← hr] at he
  have ht := mem_powerset.mp hT
  have hu := mem_powerset.mp hU
  have hd := (read_tally _ _ _ _ he).2
  have hsub := (read_trie ht hu (1+a.inc.1.rho+1) [] [] [] (by simpa using hd)).2
  ext z
  by_cases hz : z.length ≤ 1+a.inc.1.rho
  · exact hsub z (by simp) (by simpa using Nat.lt_succ_of_le hz)
  refine ⟨fun h => False.elim (hz ?_),fun h => False.elim (hz ?_)⟩
  · exact (SC.Proj.N.mem_blockPos _ _).1 (roots_in_menu L x a hl (mem_powerset.mp hA (ht h)))
  · rw [hr]
    exact (SC.Proj.N.mem_blockPos _ _).1 (roots_in_menu L x a' hl (mem_powerset.mp hB (hu h)))

theorem walsh_injective : Function.Injective (D5.walsh x) := by
  intro A B he
  have h := List.map_inj_left.mp (List.cons.inj he).2
  ext j
  simpa using h j (mem_toList.mpr (mem_univ _))

end Decode


section Format
open D4
open private P5.in_product from CritFPTAS.CA1V2_P5
open private row_project from CritFPTAS.CA1V2_P7_Address
variable (p : Par) (w : Word d x.t)

/-- Each channel determines the number of incidence fields following
the legs, once the length of the leg list is known. -/
def Formatted (r : RowD) : Prop :=
  r.matIO.isSome = decide (r.ch = .mat) ∧
    (r.matIO = none → r.phase.isSome = decide (r.ch = .aux))


def LayoutFmt (dir : Bool) (r : RowD) : Prop :=
  Formatted r ∧ bif dir then True else r.ch ≠ .stop ∧ r.alt = none

private theorem outputs_fmt (dir : Bool) (i : ℕ) (s : Fin d) (r : RowD) (hr : r ∈ outputs x w i s) :
    LayoutFmt dir r := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨⟨rfl,fun _ => rfl⟩,by cases dir <;> first | trivial | exact ⟨(by intro e; cases e),rfl⟩⟩
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl|hu
  · exact ⟨⟨rfl,fun _ => rfl⟩,by cases dir <;> first | trivial | exact ⟨(by intro e; cases e),rfl⟩⟩
  obtain ⟨⟨e,t⟩,_,he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  exact ⟨⟨rfl,fun e => by cases e⟩,by cases dir <;> first | trivial | exact ⟨(by intro e; cases e),rfl⟩⟩

private theorem alternatives_fmt (dir : Bool) (N : ℕ) (r q : RowD)
    (h : q ∈ alternatives N dir r) : LayoutFmt dir q ↔ LayoutFmt dir r := by
  rcases List.mem_cons.mp h with rfl|h₀
  · rfl
  split at h₀
  · rename_i hd
    have ht : dir = true := by cases dir <;> simp_all
    subst dir
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h₀
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> rfl
  · contradiction

private theorem terms_fmt (s : Fin d) (dir : Bool) (g : ℕ) (r q : RowD)
    (h : q ∈ terms L x w s dir g r) : LayoutFmt dir q ↔ LayoutFmt dir r := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  rcases List.mem_append.mp h with h|h
  · split at h
    · rcases List.mem_append.mp h with h|h
      · split at h
        · contradiction
        cases List.mem_singleton.mp h
        rfl
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl <;> rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
    · rcases List.mem_cons.mp h with rfl|h
      · rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl


private theorem slot_fmt (n i : ℕ) (a : Option (TieName d)) (s : Fin d) (q : Inc d)
    (h : q ∈ atSlot L x w n i a s) : LayoutFmt q.2.nm.isNone q.1 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hr
  obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp hv
  change LayoutFmt a.isNone r
  rw [terms_fmt L x w _ _ _ _ _ hv',alternatives_fmt _ _ _ _ hu']
  rcases List.mem_cons.mp hu with rfl|hu
  · exact ⟨⟨rfl,fun _ => rfl⟩,by cases a <;> first | trivial | exact ⟨(by intro e; cases e),rfl⟩⟩
  exact outputs_fmt x w _ i s u hu

private theorem side_fmt (a : Replay d x.t) (u : WWord d) (R : Role) (b : Side d)
    (q : Inc d) (h : q ∈ sideMenu L x w a u R b) : LayoutFmt q.2.nm.isNone q.1 := by
  unfold sideMenu at h
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    exact slot_fmt L x w _ _ _ _ _ hi
  · contradiction

private theorem terminal_fmt (a : Replay d x.t) (s : Fin d) (l : List (Inc d))
    (hl : l ∈ terminalRows L x w a s) (q : Inc d) (hq : q ∈ l) : LayoutFmt q.2.nm.isNone q.1 := by
  unfold terminalRows at hl
  split at hl
  · simp at hl; simp [hl] at hq
  · split at hl
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      exact slot_fmt L x w _ _ _ _ _ hb
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      exact side_fmt L x w _ _ _ _ _ hz
    · obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hl
      obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · exact side_fmt L x w _ _ _ _ _ hr
        · exact side_fmt L x w _ _ _ _ _ hz
      · contradiction
    · contradiction

private theorem frame_fmt (a : Replay d x.t)
    (F : D4.Frame d x.t) (hf : F ∈ frames L p x w a)
    (q : Inc d) (hq : q ∈ D4.rows F.recd) :
    LayoutFmt q.2.nm.isNone q.1 := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
  obtain ⟨front,hfront,hf⟩ := List.mem_flatMap.mp hs
  obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hf
  change q ∈ D4.rows (project _ (front ++ back)) at hq
  rw [row_project] at hq
  rcases List.mem_append.mp hq with hq|hq
  · unfold stopMenus at hfront
    obtain ⟨ij,_,hj⟩ := P5.in_product hfront hq
    simp only [D4.stopped] at hj
    split at hj

    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
      change LayoutFmt true r
      rw [terms_fmt L x w _ _ _ _ _ hr]
      exact ⟨⟨rfl,fun _ => rfl⟩,trivial⟩
    · contradiction
  · exact terminal_fmt L x w a s back hback q hq

private theorem arrows_fmt (ds : List (Declaration x.V)) (rs : List (Inc d))
    (q r : Inc d) (hr : r ∈ arrows x w ds rs q) : LayoutFmt r.2.nm.isNone r.1 ↔ LayoutFmt q.2.nm.isNone q.1 := by
  unfold arrows at hr
  split at hr
  · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
    unfold matchInput at ha
    obtain ⟨⟨b,e⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨u,c⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    rfl
  split at hr
  · split at hr
    · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
      unfold land at ha
      obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨f,n⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      rfl
    · contradiction
  cases List.mem_singleton.mp hr
  rfl



theorem issued_layout {a : Request x} (ha : Issued L p x a) : LayoutFmt a.inc.2.nm.isNone a.inc.1 := by
  classical
  obtain ⟨c,hc,I,hI,he,hq,_⟩ := ha
  rw [← he] at hq
  have hd := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired,hwire,hw⟩ := List.mem_filterMap.mp hw
  dsimp only at hw
  split at hw
  · have hm : I ∈ wired.map (D4.emit L x a.path (matrix wired)) := by
      rw [Option.some.inj hw]; exact hI
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hm
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨z,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    change a.inc ∈ D4.rows (project F.recd.base qs) at hq
    rw [row_project] at hq
    obtain ⟨r,hr,hqr⟩ := P5.in_product hqs hq
    exact (arrows_fmt x a.path _ _ _ _ hqr).2 (frame_fmt L x p a.path z F hF r hr)
  · contradiction


theorem issued_fmt {a : Request x} (ha : Issued L p x a) : Formatted a.inc.1 :=
  (issued_layout L x p ha).1

theorem named_read {a : Request x} (ha : Issued L p x a) (hn : a.inc.2.nm.isSome) :
    a.inc.1.ch ≠ .stop ∧ a.inc.1.alt = none := by
  have h := (issued_layout L x p ha).2
  obtain ⟨n,he⟩ := Option.isSome_iff_exists.mp hn
  rw [he] at h
  exact h

end Format
section Header
open D5
variable (p : Par)

private theorem read_fields {a b : List ℕ} (hl : a.length = b.length) {s t : Bits}
    (h : fields a ++ s = fields b ++ t) : a = b ∧ s = t := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [fields]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [fields,List.flatMap_cons,List.append_assoc] at h
      obtain ⟨rfl,h₁⟩ := read_tally _ _ _ _ h
      obtain ⟨rfl,h₂⟩ := ih hl h₁
      exact ⟨rfl,h₂⟩

theorem read_vector {a b : List ℕ} {s t : Bits}
    (h : vector a ++ s = vector b ++ t) : a = b ∧ s = t := by
  simp only [vector,List.append_assoc] at h
  obtain ⟨hl,he⟩ := read_tally _ _ _ _ h
  exact read_fields hl he

private theorem read_legs {a b : List (List ℕ)} (hl : a.length = b.length) {s t : Bits}
    (h : a.flatMap (fun vs => walk x (vs.map (ConcreteC.vDec x.P))) ++ s =
      b.flatMap (fun vs => walk x (vs.map (ConcreteC.vDec x.P))) ++ t) : s = t := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons z a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      simp only [List.flatMap_cons,List.append_assoc] at h
      exact ih (Nat.succ.inj hl) (read_vector h).2

private theorem read_incidence {u v : x.V} {a b : ℕ} {s t : Bits}
    (h : incidence x u a ++ s = incidence x v b ++ t) : s = t := by
  simp only [incidence] at h
  split at h <;> split at h <;> simp only [List.cons_append,List.cons.injEq,true_and,
    Bool.false_eq_true,Bool.true_eq_false,false_and] at h
  all_goals first | contradiction | exact (read_tally _ _ _ _ h).2

private def extra (r : RowD) : Bits :=
  let z := ConcreteC.vDec x.P (r.site.getD 0)
  match r.matIO with
  | some (a,b) => incidence x z a ++ (if r.legs.length = 1 then incidence x z b else [])
  | none => r.phase.toList.flatMap (incidence x z)

private theorem read_extra {r q : RowD} (hr : Formatted r) (hq : Formatted q)
    (hc : channel r.ch = channel q.ch) (hl : r.legs.length = q.legs.length)
    {s t : Bits} (h : extra x r ++ s = extra x q ++ t) : s = t := by
  have hch : r.ch = q.ch := by
    revert hc
    cases r.ch <;> cases q.ch <;> decide
  have hm : r.matIO.isSome = q.matIO.isSome := by rw [hr.1,hq.1,hch]
  unfold extra at h
  cases hm₁ : r.matIO with
  | some a =>
    cases hm₂ : q.matIO with
    | none => simp [hm₁,hm₂] at hm
    | some b =>
      simp only [hm₁,hm₂,hl,List.append_assoc] at h
      have he := read_incidence x h
      split at he
      · exact read_incidence x he
      · exact he
  | none =>
    cases hm₂ : q.matIO with
    | some b => simp [hm₁,hm₂] at hm
    | none =>
      have hp : r.phase.isSome = q.phase.isSome := by rw [hr.2 hm₁,hq.2 hm₂,hch]
      cases hp₁ : r.phase <;> cases hp₂ : q.phase <;>
        simp [hm₁,hm₂,hp₁,hp₂] at hp h
      · exact h
      · exact read_incidence x h

private theorem read_output {r q : RowD} (hr : Formatted r) (hq : Formatted q)
    (hc : channel r.ch = channel q.ch) {s t : Bits}
    (h : D5.output x r ++ s = D5.output x q ++ t) : s = t := by
  change (tally r.legs.length ++
      r.legs.flatMap (fun vs => walk x (vs.map (ConcreteC.vDec x.P))) ++ extra x r) ++ s =
    (tally q.legs.length ++
      q.legs.flatMap (fun vs => walk x (vs.map (ConcreteC.vDec x.P))) ++ extra x q) ++ t at h
  simp only [List.append_assoc] at h
  obtain ⟨hl,hh⟩ := read_tally _ _ _ _ h
  exact read_extra x hr hq hc hl (read_legs x hl hh)

private def alternative : Option (ℕ × Bool) → Bits
  | none => [false]
  | some (k,b) => [true,b] ++ tally k

private theorem read_alternative {r q : Option (ℕ × Bool)} {s t : Bits}
    (h : alternative r ++ s = alternative q ++ t) : r = q ∧ s = t := by
  cases r <;> cases q <;> simp [alternative] at h ⊢
  · exact h
  · obtain ⟨e,h⟩ := h
    obtain ⟨k,rfl⟩ := read_tally _ _ _ _ h
    exact ⟨Prod.ext k e,rfl⟩

def initial (a : Request x) : List ℕ :=
  let r := a.inc.1
  let (l,h) := extents a.recd.base r
  let gap := if r.ch = .stop then stopGap a.recd.base r.pos else 0
  [roleField a.inc,channel r.ch,r.slot.getD d,r.rho,l,h,gap]

theorem read_header {a a' : Request x} (ha : Issued L p x a) (ha' : Issued L p x a')
    {s t : Bits} (h : header x a.recd a.inc ++ s = header x a'.recd a'.inc ++ t) :
    initial x a = initial x a' ∧ own a.recd a.inc = own a'.recd a'.inc ∧
      a.inc.1.alt = a'.inc.1.alt ∧ s = t := by
  change (fields (initial x a) ++ vector (own a.recd a.inc) ++ alternative a.inc.1.alt ++
    D5.output x a.inc.1) ++ s = (fields (initial x a') ++ vector (own a'.recd a'.inc) ++
    alternative a'.inc.1.alt ++ D5.output x a'.inc.1) ++ t at h
  simp only [List.append_assoc] at h
  obtain ⟨hi,h⟩ := read_fields (by rfl) h
  obtain ⟨ho,h⟩ := read_vector h
  obtain ⟨he,h⟩ := read_alternative h
  exact ⟨hi,ho,he,read_output x (issued_fmt L x p ha) (issued_fmt L x p ha')
    (List.cons.inj (List.cons.inj hi).2).1 h⟩

private theorem read_window {a a' : Request x} {s t : Bits}
    (h : window L x a.path a.recd.base a.inc.1 ++ s =
      window L x a'.path a'.recd.base a'.inc.1 ++ t) : s = t := by
  simp only [window,List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq] at h
  exact (read_vector (read_vector h.2.2).2).2

/-- Two addresses have a common issuer and spell the same fixed header
and the same two directed path segments, including the end flags. -/
structure SameWindow (a a' : Request x) : Prop where
  vertex : D6.vertex x a.path a.inc.1.pos = D6.vertex x a'.path a'.inc.1.pos
  head : header x a.recd a.inc = header x a'.recd a'.inc
  raw : window L x a.path a.recd.base a.inc.1 = window L x a'.path a'.recd.base a'.inc.1
  init : initial x a = initial x a'
  own : D5.own a.recd a.inc = D5.own a'.recd a'.inc
  alt : a.inc.1.alt = a'.inc.1.alt

theorem SameWindow.rho {a a' : Request x} (h : SameWindow L x a a') :
    a.inc.1.rho = a'.inc.1.rho :=
  (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj h.init).2).2).2).1

theorem address_parse {a a' : Request x} (ha : Issued L p x a) (ha' : Issued L p x a')
    {s t : Bits} (h : address L x a s = address L x a' t) :
    SameWindow L x a a' ∧ s = t := by
  obtain ⟨hv,he⟩ := address_data L x (a := a) (a' := a') h
  simp only [spelling,List.append_assoc] at he
  obtain ⟨hi,ho,hA,hh⟩ := read_header L x p ha ha' he
  have hw := read_window L x (a := a) (a' := a') hh
  rw [hw] at hh
  rw [hw,hh] at he
  exact ⟨⟨(Fintype.equivFin x.V).injective (Fin.ext hv),List.append_cancel_right he,
    List.append_cancel_right hh,hi,ho,hA⟩,hw⟩

end Header
end CritFPTAS.CA1V2J.P7
