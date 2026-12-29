import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Rows

/-!
# P3. Interior W7 terms at a fixed pair of endpoints

Cut the history before translating the free component. Both sides use
the same exterior and the same test site. The sums below are on lists,
including all copies of each occurrence.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P3
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
variable {d m t g n : ℕ}

/-- The two adjacent positions have intervals [i,j] and [i+1,j+1]. -/
structure Cut where
  i : ℕ
  j : ℕ

namespace Cut
variable (C : Cut)

def offset (s : ℕ) : ℕ := if C.i ≤ s ∧ s ≤ C.j then 1 else 0

def move (z : Item d) : Item d := shI (C.offset z.lo) z

def away (g a b : ℕ) := b + g < C.i ∨ C.j + 1 + g < a

def fits (g k : ℕ) (z : Item d) : Prop :=
  C.away g z.lo z.hi ∨
    C.i + k ≤ z.lo ∧ z.hi ≤ C.j + k ∧ isOb z = false

def accepts (g k : ℕ) (a : Replay d t) : Prop :=
  (∀ z ∈ a.work, C.fits g k z) ∧ (∀ z ∈ a.src.centered, C.away g z.val z.val)

def pull (k : ℕ) (σ : Spins d) : Spins d :=
  ⟨fun i => σ.a (i+k),fun i => σ.z (i+k)⟩

structure Related (l l' : Layer d) : Prop where
  work : l'.work = l.work.map C.move
  frozen : l'.frozen = l.frozen
  free : ∀ v, .wd v ∈ l.work → ∀ σ,
    l'.free (shW (C.offset v.s) v) σ = l.free v (pull (C.offset v.s) σ)

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3)

structure Link (a b : Replay d x.t) : Prop where
  sign : b.src.sign = a.src.sign
  deg : b.src.degree p.R = a.src.degree p.R
  cen : b.src.centered = a.src.centered
  tables : ∀ l l', replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l →
    replay Q L.block.g p.R (permanents x.P w) (draw w ρ) b = some l' → C.Related l l'

/-- Equality of the two restricted sums for every pair of transported functions. -/
def Balanced (n : ℕ) :=
  ∀ F G : Replay d x.t → ℂ,
    (∀ a ∈ layer L p x w n, F a ≠ 0 → C.accepts L.block.g 0 a) →
    (∀ b ∈ layer L p x w n, G b ≠ 0 → C.accepts L.block.g 1 b) →
    (∀ a ∈ layer L p x w n, ∀ b ∈ layer L p x w n, C.accepts L.block.g 0 a →
      C.accepts L.block.g 1 b → C.Link Q L p x w ρ a b → F a = G b) →
    ((layer L p x w n).map F).sum = ((layer L p x w n).map G).sum

variable {C} {a a' : Replay d x.t} {pre post : List (Item d)} {b c : Item d} {v : WWord d}

@[simp] theorem move_lo (C : Cut) (z : Item d) : (C.move z).lo = z.lo + C.offset z.lo :=
  shI_lo _ _

@[simp] theorem move_hi (C : Cut) (z : Item d) : (C.move z).hi = z.hi + C.offset z.lo :=
  shI_hi _ _

@[simp] theorem move_wd (C : Cut) (v : WWord d) :
    C.move (.wd v) = .wd (shW (C.offset v.s) v) := rfl

@[simp] theorem move_unf (C : Cut) (z : Item d) : (C.move z).isUnf = z.isUnf := by
  cases z <;> simp [move,Item.isUnf,shI]

theorem outside_move {z : Item d} (ho : z.lo ≤ z.hi) (hz : C.away g z.lo z.hi) :
    C.move z = z := by
  unfold away at hz
  rw [move,offset,if_neg (by omega),shI_zero]

/- The reverse direction of focus_spec. Adapted from the private focus_of
in d6phiN_lemmaB_image.lean, so the same rightmost tie breaking applies. -/
private theorem focus_of {pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (hw : w.st.unfinished = true) (hrest : ∀ it ∈ R :: suf, it.isUnf = false) :
    focus (pre ++ L :: .wd w :: R :: suf) = some (pre, L, w, R, suf) := by
  have hfind : (pre ++ L :: .wd w :: R :: suf).reverse.findIdx? Item.isUnf =
      some (suf.length + 1) := by
    have e : (pre ++ L :: .wd w :: R :: suf).reverse =
        (R :: suf).reverse ++ (Item.wd w :: L :: pre.reverse) := by simp
    rw [e, List.findIdx?_append, List.findIdx?_eq_none_iff.mpr, List.findIdx?_cons]
    · simp [Item.isUnf, hw]
    · intro x hx
      simpa using hrest x (List.mem_reverse.mp hx)
  unfold focus
  simp only [hfind]
  have hk : (pre ++ L :: Item.wd w :: R :: suf).length - 1 - (suf.length + 1) = pre.length + 1 := by
    simp only [List.length_append, List.length_cons]
    omega
  simp only [hk]
  have h1 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length + 1]? = some (Item.wd w) := by
    rw [List.getElem?_append_right (by omega)]
    simp
  have h2 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length + 1 + 1]? = some R := by
    rw [List.getElem?_append_right (by omega)]
    rw [show pre.length + 1 + 1 - pre.length = 2 by omega]
    rfl
  have h3 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length]? = some L := by
    rw [List.getElem?_append_right (by omega)]
    simp
  simp only [h1, h2, h3]
  have h4 : (pre ++ L :: Item.wd w :: R :: suf).take pre.length = pre := by simp
  have h5 : (pre ++ L :: Item.wd w :: R :: suf).drop (pre.length + 1 + 2) = suf := by
    rw [show pre ++ L :: Item.wd w :: R :: suf = (pre ++ [L, Item.wd w, R]) ++ suf by simp,
      List.drop_left' (by simp)]
  rw [h4, h5]

theorem focus_move {xs : List (Item d)} (C : Cut) (hf : focus xs = some (pre,b,v,c,post)) :
    focus (xs.map C.move) =
      some (pre.map C.move,C.move b,shW (C.offset v.s) v,C.move c,post.map C.move) := by
  obtain ⟨he,hu,ht⟩ := focus_spec hf
  rw [he,List.map_append,List.map_cons,List.map_cons,List.map_cons,move_wd]
  refine focus_of (by simpa using hu) ?_
  intro z hz
  change z ∈ (c :: post).map C.move at hz
  obtain ⟨z,hz₁,rfl⟩ := List.mem_map.mp hz
  exact (move_unf C z).trans (ht z hz₁)

@[simp] theorem pull_formal (k d s n : ℕ) (I : Finset Site) :
    pull k (formal d (s+k) n I) = formal d s n I := by
  unfold pull formal
  congr 1
  · funext i
    simp only [show s+k+n = s+n+k by omega,show i+k+1 = i+1+k by omega,
      Nat.add_le_add_iff_right,Nat.add_lt_add_iff_right,Nat.add_sub_add_right]
  · funext i j
    simp only [show s+k+n = s+n+k by omega,Nat.add_le_add_iff_right,
      Nat.add_lt_add_iff_right,Nat.add_sub_add_right]

theorem frame (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n)
    (hf : focus a.work = some (pre,b,v,c,post)) (hl : b.hi + L.block.g < C.i)
    (hr' : C.j+1+L.block.g < c.lo) :
    ∀ z ∈ (pre ++ [b]) ++ c :: post, C.away L.block.g z.lo z.hi := by
  have hi := (layer_valid p x L w hr hg ha).1
  have hw := (focus_spec hf).1
  have hs := Barrier.all_gaps hi.gap hi.lohi
  have hb := hi.lohi b (by rw [hw]; simp)
  have hc := hi.lohi c (by rw [hw]; simp)
  rw [hw] at hs
  intro z hz
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with (h|rfl)|rfl|h
  · have := (List.pairwise_append.mp hs).2.2 z h b List.mem_cons_self
    exact Or.inl (by omega)
  · exact Or.inl hl
  · exact Or.inr hr'
  · have ht := (List.pairwise_append.mp hs).2.1
    have := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp ht).2).2).1 z h
    exact Or.inr (by omega)

def slice (C : Cut) (k : ℕ) (a : Replay d x.t) : ℂ :=
  match focus a.work with
  | none => 0
  | some (_,b,v,c,_) =>
    if v.s = C.i+k ∧ v.e = C.j+k ∧ b.hi + L.block.g < C.i ∧ C.j+1+L.block.g < c.lo then
      ((entry Q p x L w ρ u a).map fun r => r.1.test C.i).getD 0
    else 0

theorem slice_accepts (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {k : ℕ} (ha : a ∈ layer L p x w n)
    (hn : slice Q L p x w ρ u C k a ≠ 0) : C.accepts L.block.g k a := by
  obtain ⟨l,hl,he⟩ := layer_replay Q L p x w ρ n ha
  unfold slice at hn
  split at hn
  · contradiction
  rename_i pre b v c post hf
  split at hn
  case isFalse => contradiction
  rename_i h
  obtain ⟨h₁,h₂,hl',hr'⟩ := h
  rw [entry_eq Q p x L w ρ u hl,record,he,hf] at hn
  have hm : v.mrk = false := by
    cases h : v.mrk
    · rfl
    · simp [h] at hn
  have hout := frame L p x w hr hg ha hf hl' hr'
  have hw := (focus_spec hf).1
  have hy (z) (hz : z ∈ a.work) : C.away L.block.g z.lo z.hi ∨ z = .wd v := by
    rw [hw] at hz
    simp only [List.mem_append,List.mem_cons] at hz
    by_cases h : z = .wd v
    · exact Or.inr h
    exact Or.inl (hout _ (by simp; tauto))
  constructor
  · intro z hz
    rcases hy z hz with h|rfl
    · exact Or.inl h
    · exact Or.inr ⟨h₁.ge,h₂.le,rfl⟩
  · intro i hi
    have hc := Marks.layer_covered p x L w hr hg ha
    obtain ⟨z,hz,h₃,h₄,hz'⟩ := hc i hi
    rcases hy z hz with h|rfl
    · unfold away at *
      omega
    · simp [hm] at hz'


theorem unfinished_map (C : Cut) (xs : List (Item d)) :
    unfinishedAny (xs.map C.move) = unfinishedAny xs := by
  simp [unfinishedAny,List.any_map,Function.comp_def]

theorem no_focus {xs : List (Item d)} (hu : unfinishedAny xs = false) : focus xs = none := by
  cases hf : focus xs with
  | none => rfl
  | some win =>
    obtain ⟨pre,b,v,c,post⟩ := win
    obtain ⟨he,hv,_⟩ := focus_spec hf
    have ht : unfinishedAny xs = true :=
      List.any_eq_true.mpr ⟨.wd v,by rw [he]; simp,hv⟩
    simp [hu] at ht

theorem Link.work (h : C.Link Q L p x w ρ a a') (ha : a ∈ layer L p x w n)
    (ha' : a' ∈ layer L p x w n) : a'.work = a.work.map C.move := by
  obtain ⟨l,hl,he⟩ := layer_replay Q L p x w ρ n ha
  obtain ⟨l',hl',he'⟩ := layer_replay Q L p x w ρ n ha'
  rw [← he',← he,(h.tables l l' hl hl').work]

theorem slice_eq (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n)
    (ha' : a' ∈ layer L p x w n) (h : C.accepts L.block.g 0 a)
    (h' : C.Link Q L p x w ρ a a') :
    slice Q L p x w ρ u C 0 a = slice Q L p x w ρ u C 1 a' := by
  have heq := Link.work Q L p x w ρ h' ha ha'
  cases hu : unfinishedAny a.work with
  | false =>
    have hu' : unfinishedAny a'.work = false := by rw [heq,unfinished_map,hu]
    simp only [slice,no_focus hu,no_focus hu']
  | true =>
    obtain ⟨pre,b,v,c,post,hf,_,hleft,hse,hright,_⟩ := layer_focus p x L w hr hg ha hu
    have hf' := focus_move C hf
    rw [← heq] at hf'
    have hw := (focus_spec hf).1
    have hv : .wd v ∈ a.work := by rw [hw]; simp
    have hi := (layer_valid p x L w hr hg ha).1
    have hb := hi.lohi b (by rw [hw]; simp)
    have hc := hi.lohi c (by rw [hw]; simp)
    have hh : C.away L.block.g v.s v.e ∨ C.i ≤ v.s ∧ v.e ≤ C.j ∧ isOb (.wd v) = false :=
      h.1 _ hv
    have iff_cut :
        (v.s = C.i+0 ∧ v.e = C.j+0 ∧ b.hi+L.block.g < C.i ∧ C.j+1+L.block.g < c.lo) ↔
        ((shW (C.offset v.s) v).s = C.i+1 ∧ (shW (C.offset v.s) v).e = C.j+1 ∧
          (C.move b).hi+L.block.g < C.i ∧ C.j+1+L.block.g < (C.move c).lo) := by
      simp only [move_hi,move_lo,shW_s,shW_e,offset]
      unfold away at hh
      split_ifs <;> omega
    simp only [slice,hf,hf',← iff_cut]
    split
    case isFalse => rfl
    rename_i ht
    obtain ⟨h₁,h₂,hl,hr'⟩ := ht
    have hout := frame L p x w hr hg ha hf hl hr'
    have here (z) (hz : z ∈ (pre ++ [b]) ++ c :: post) : z ∈ a.work := by
      rw [hw]
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      tauto
    have mv (z) (hz : z ∈ (pre ++ [b]) ++ c :: post) :=
      outside_move (hi.lohi z (here z hz)) (hout z hz)
    have pre' : pre.map C.move = pre :=
      List.map_congr_left (g := id) (fun z hz => mv z (by simp [hz])) |>.trans (List.map_id _)
    have post' : post.map C.move = post :=
      List.map_congr_left (g := id) (fun z hz => mv z (by simp [hz])) |>.trans (List.map_id _)
    rw [pre',post',mv b (by simp),mv c (by simp)] at hf'
    obtain ⟨l,hL,he⟩ := layer_replay Q L p x w ρ n ha
    obtain ⟨l',hL',he'⟩ := layer_replay Q L p x w ρ n ha'
    have hm := h'.tables l l' hL hL'
    rw [← he] at hf hv
    rw [← he'] at hf'
    have hext (β : Beta d x.t) (I : Finset x.V) :
        outside l' (pre ++ [b]) (c :: post) (physical x w a'.src β I) =
          outside l (pre ++ [b]) (c :: post) (physical x w a.src β I) := by
      have hp : physical x w a'.src β I = physical x w a.src β I := by
        simp only [physical,h'.cen]
      rw [hp,outside,outside,hm.frozen]
      congr 2
      apply List.map_congr_left
      intro z hz
      have hz' : .wd z ∈ (pre ++ [b]) ++ c :: post := by
        obtain ⟨y,hy,hy'⟩ := List.mem_filterMap.mp hz
        cases y with
        | ob => contradiction
        | wd v => cases hy'; exact hy
      have hz'' := here _ hz'
      have ho : C.offset z.s = 0 := by
        have ht : z.s ≤ z.e := hi.lohi _ hz''
        have hu : z.e + L.block.g < C.i ∨ C.j+1+L.block.g < z.s := hout _ hz'
        rw [offset,if_neg (by omega)]
      rw [← he] at hz''
      have hz₀ := hm.free _ hz''
      rw [ho,shW_zero] at hz₀
      rw [show l'.free z = l.free z from funext hz₀]
    have hrw := record_shift p x w u a.src (g := L.block.g) hf hf' rfl rfl
      (fun I => by rw [hm.free _ hv,pull_formal]) hext h'.sign h'.deg
    rw [entry_eq Q p x L w ρ u hL,entry_eq Q p x L w ρ u hL',hrw]
    cases record p x w u L.block.g a.src l <;> rfl


/-- Every interior test is evaluated once, including when the lower and
upper limits coincide. -/
theorem split_loss (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n) :
    loss (entry Q p x L w ρ u a) =
    ∑ i ∈ range x.t, ∑ j ∈ range x.t,
      (slice Q L p x w ρ u ⟨i,j⟩ 0 a - slice Q L p x w ρ u ⟨i,j⟩ 1 a) := by
  obtain ⟨l,hl,he⟩ := layer_replay Q L p x w ρ n ha
  cases hu : unfinishedAny a.work with
  | false => simp [slice,entry_eq Q p x L w ρ u hl,record,he,no_focus hu,loss]
  | true =>
    obtain ⟨pre,b,v,c,post,hf,_,hleft,hse,hright,_⟩ := layer_focus p x L w hr hg ha hu
    have ht := (Barrier.layer_clear p x L w hr hg ha hf).ends
    have hk (k : ℕ) (hk : k ≤ 1) :
        (∑ i ∈ range x.t, ∑ j ∈ range x.t, slice Q L p x w ρ u ⟨i,j⟩ k a) =
          if b.hi+L.block.g < v.s-k ∧ v.e-k+1+L.block.g < c.lo then
            ((entry Q p x L w ρ u a).map fun r => r.1.test (v.s-k)).getD 0
          else 0 := by
      rw [sum_eq_single_of_mem (v.s-k) (mem_range.mpr (by omega))]
      · rw [sum_eq_single_of_mem (v.e-k) (mem_range.mpr (by omega))]
        · simp only [slice,hf,show v.s-k+k = v.s by omega,show v.e-k+k = v.e by omega,true_and]
        · intro j _ hj
          simp [slice,hf,show v.e ≠ j+k by omega]
      · intro i _ hi
        simp [slice,hf,show v.s ≠ i+k by omega]
    simp only [sum_sub_distrib,hk 0 (by decide),hk 1 le_rfl,entry_eq Q p x L w ρ u hl,
      record,he,hf]
    split
    · simp only [loss,Option.map_some,Option.getD_some,interior,Orbit.delta,SC.Phi.Rec.span,
        Nat.sub_zero]
      congr 1 <;> split_ifs <;> first | rfl | omega
    · simp [loss]

private theorem exchange {α : Type} (s : Finset ℕ) (xs : List α) (f : ℕ → α → ℂ) :
    (xs.map fun a => ∑ i ∈ s, f i a).sum = ∑ i ∈ s, (xs.map (f i)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem balance (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hb : ∀ C : Cut, C.Balanced Q L p x w ρ n) :
    ((layer L p x w n).map fun a => loss (entry Q p x L w ρ u a)).sum = 0 := by
  rw [List.map_congr_left (fun _ ha => split_loss Q L p x w ρ u hr hg ha),exchange]
  refine sum_eq_zero fun i _ => ?_
  rw [exchange]
  refine sum_eq_zero fun j _ => ?_
  let C : Cut := ⟨i,j⟩
  let f := slice Q L p x w ρ u C
  have hh := hb C (f 0) (f 1) (fun _ ha => slice_accepts Q L p x w ρ u hr hg ha)
    (fun _ ha => slice_accepts Q L p x w ρ u hr hg ha)
    (fun _ ha _ ha' hh _ => slice_eq Q L p x w ρ u hr hg ha ha' hh)
  have hs (xs : List (Replay d x.t)) :
      (xs.map fun a => f 0 a - f 1 a).sum = (xs.map (f 0)).sum - (xs.map (f 1)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  exact (hs _).trans (sub_eq_zero.mpr hh)

end Cut
end CritFPTAS.CA1V2J.P3
end
