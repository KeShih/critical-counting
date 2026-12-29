import CritFPTAS.CA1V2_P25_Menu
import CritFPTAS.CA1V2_P25_Budget

/-!
# CA-1 v2, P25. Counting stop decisions before wiring

An accepted list of cost at most q has at most q word occurrences
in its final work list. The proof counts the actual branches in
D4.group, including the possibility of stopping at a wall.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.Menu
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 P3 P3.Barrier
open private P4.slice_flat from CritFPTAS.CA1V2_P4
open private P5.terminal_local from CritFPTAS.CA1V2_P5
open private Volume.row_project Volume.stretch_eq from CritFPTAS.CA1V2_P25_Supply

set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {d m t : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
variable {g : ℕ} {a : Replay d t}

private def flag : Item d → ℕ
  | .ob .. => 0
  | .wd _ => 1

private def number (ys : List (Item d)) := (ys.map flag).sum

private theorem app (ys zs : List (Item d)) :
    number (ys ++ zs) = number ys + number zs := by simp [number]

private theorem wd (ws : List (WWord d)) : number (ws.map Item.wd) = ws.length := by
  simp [number,Function.comp_def,flag]

private theorem group_len (ys : List (Item d)) (ws : List (WWord d)) :
    (group g a ys ws).length ≤ 2 ^ number ys := by
  induction ys generalizing ws with
  | nil => cases ws <;> simp [group,number]
  | cons v ys ih =>
    cases v with
    | ob => simpa [group,number,flag] using ih []
    | wd u =>
      rw [group]
      split
      · simp
      simp only [number,List.map_cons,List.sum_cons,flag,add_comm 1,pow_succ]
      split
      · rw [List.length_append,List.length_map]
        simpa only [number,mul_two] using Nat.add_le_add (ih []) (ih (ws ++ [u]))
      · rw [List.length_map]
        exact (ih []).trans (Nat.le_mul_of_pos_right _ (by decide))

private theorem preserve (ys : List (Item d)) (ws : List (WWord d)) (bs : List (Block d))
    (ht : ∀ y ∈ ys, y.lo ≤ t) (hb : bs ∈ group g a ys ws) :
    number (bs.flatMap Block.work) = ws.length + number ys := by
  induction ys generalizing ws bs with
  | nil =>
    cases ws with
    | nil => simp [group] at hb; simp [hb,number]
    | cons => simp [group] at hb
  | cons y ys ih =>
    have ht' := fun u hu => ht u (List.mem_cons_of_mem _ hu)
    cases y with
    | ob l r att =>
      have hh : l ≤ t := ht _ List.mem_cons_self
      rw [group] at hb
      obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp hb
      rw [List.flatMap_append,app,P4.slice_flat _ _ _ _ _ _ hh,app,wd,ih _ _ ht' hc]
      simp [number,Function.comp_def,flag,sliceItem]
    | wd u =>
      have closed (h : bs ∈ (group g a ys []).map (⟨ws, .wd u⟩ :: ·)) :
          number (bs.flatMap Block.work) = ws.length + number (Item.wd u :: ys) := by
        obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp h
        rw [List.flatMap_cons,app,ih _ _ ht' hc,Block.work,app,wd]
        simp [number,flag,add_assoc]
      rw [group] at hb
      split at hb
      · contradiction
      split at hb
      · rcases List.mem_append.mp hb with h | h
        · exact closed h
        rw [ih _ _ ht' h]
        simp [number,flag,add_assoc]
      · exact closed hb

private theorem plen {α : Type} {xs : List (List α)} {l : List α} (h : l ∈ D4.product xs) :
    l.length = xs.length := by
  induction xs generalizing l with
  | nil => simp [D4.product] at h; simp [h]
  | cons a xs ih =>
    rw [D4.product] at h
    obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨us,hu,rfl⟩ := List.mem_map.mp h
    simp [ih hu]

/-- Every terminal word uses at least one row, even if it has only
one side left. A wall needs no terminal row. -/
private theorem terminal_count {r : Replay d x.t} {s : Fin d} {l : List (Inc d)}
    (hl : l ∈ terminalRows L x w r s) : flag (terminal r) ≤ l.length := by
  unfold terminalRows at hl
  split at hl
  · rename_i _ _ _ e
    simp [e,flag]
  · rename_i u e
    rw [e,flag]
    split at hl
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
      simp
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
      simp
    · obtain ⟨q,_,h⟩ := List.mem_flatMap.mp hl
      obtain ⟨v,_,e⟩ := List.mem_filterMap.mp h
      split at e
      · cases e
        simp
      · contradiction
    · contradiction

private theorem rows_count {a : Replay d x.t} {B : Block d} {F : Frame d x.t}
    (hf : F ∈ frames L p x w (restrictTo L.block.g p.R a B)) :
    number B.work ≤ (D4.rows F.recd).length := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
  obtain ⟨front,hfront,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨back,hb,rfl⟩ := List.mem_map.mp hs
  have h := terminal_count L x w hb
  rw [P5.terminal_local] at h
  have h₀ : front.length = B.stretch.length := by
    rw [plen hfront,stopMenus,List.length_map,List.length_zip]
    simp only [skeleton,List.length_map,Volume.stretch_eq,List.length_append,
      List.length_tail,List.length_singleton]
    omega
  simp only [Volume.row_project,List.length_append,Block.work,app,wd,h₀]
  exact Nat.add_le_add_left (by simpa [number] using h) _

private theorem lists_count {a : Replay d x.t} {bs : List (Block d)}
    {fs : List (Frame d x.t)}
    (hf : fs ∈ D4.product ((bs.map (restrictTo L.block.g p.R a)).map (frames L p x w))) :
    number (bs.flatMap Block.work) ≤ (allRows x fs).length := by
  induction bs generalizing fs with
  | nil => simp [number]
  | cons B bs ih =>
    rw [List.map_cons,List.map_cons,D4.product] at hf
    obtain ⟨F,hF,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨fs,hfs,rfl⟩ := List.mem_map.mp hf
    rw [List.flatMap_cons,app,allRows,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (rows_count L p x w hF) (ih hfs)

/-! ## Counting the actual active replay occurrences -/

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "N" => D0.contour hd ε

private theorem times (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} {n : ℕ} (ha : a ∈ layer L p x w n) :
    ∀ y ∈ a.work, y.lo ≤ x.t := by
  have hi := (P3.layer_valid p x L w hr hg ha).1
  have hp := all_gaps hi.gap hi.lohi
  obtain ⟨z,hz,_,he⟩ := (layer_protected p x L w hr hg ha).last
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
  have hzo := hi.lohi z (by rw [hl]; simp)
  intro y hy
  apply (hi.lohi y hy).trans
  rw [hl] at hy hp
  rcases List.mem_append.mp hy with hy|hy
  · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
    omega
  · rw [List.mem_singleton.mp hy,he]

variable {α β : Type}

private theorem flat_bound (xs : List α) (f : α → List β) (C : ℝ)
    (hf : ∀ a ∈ xs, ((f a).length : ℝ) ≤ C) :
    ((xs.flatMap f).length : ℝ) ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,Nat.cast_add,List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ C]
    exact add_le_add (hf _ List.mem_cons_self) (ih fun u hu => hf u (List.mem_cons_of_mem _ hu))

def viable (U : Finset x.V) (q : ℕ) : List (Replay d x.t) :=
  (finals L p x (permanents x.P w)).filter fun a =>
    !(activeReplay L p x w (test L p x w U q) a).isEmpty

private theorem drop_empty (xs : List α) (f : α → List β) :
    xs.flatMap f = (xs.filter fun a => !(f a).isEmpty).flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    cases e : f a <;> simp [e]

theorem replay_bound (hr : 1 ≤ p.R) (U : Finset x.V) (q : ℕ)
    (a : Replay d x.t) (ha : a ∈ viable L₀ p x w U q) :
    ((activeReplay L₀ p x w (test L₀ p x w U q) a).length : ℝ) ≤
      (2 * base d ^ 16)^q := by
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε)
    unfold D0.gap
    omega
  obtain ⟨hf,hne⟩ := List.mem_filter.mp ha
  obtain ⟨fs,hfs⟩ := List.exists_mem_of_ne_nil _ (show activeReplay L₀ p x w (test L₀ p x w U q) a ≠ []
    from by intro e; simp [e] at hne)
  have hl := (Volume.active_size p x w hd Q ε h hr U q fs (List.mem_flatMap.mpr ⟨a,hf,hfs⟩)).1
  obtain ⟨bs,hbs,hfs⟩ := List.mem_flatMap.mp hfs
  have hs := lists_count L₀ p x w (List.mem_filter.mp hfs).1
  have ht := times L₀ p x w hr hg (n := rounds L₀ p x (permanents x.P w)) hf
  have hn := (preserve a.work [] bs ht hbs)
  have hw : number a.work ≤ q := by simp only [List.length_nil,zero_add] at hn; omega
  rw [activeReplay,mul_pow]
  refine le_trans (flat_bound _ _ _ (fun _ _ => active_bound L₀ p x w U q _))
    (mul_le_mul_of_nonneg_right ?_ (by unfold base; positivity))
  exact_mod_cast (group_len (g:=(L₀).block.g) (a:=a) a.work []).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw)

theorem before_menus (hr : 1 ≤ p.R) (U : Finset x.V) (q : ℕ) :
    ((activeFrames L₀ p x w U q).length : ℝ) ≤
      (viable L₀ p x w U q).length * (2 * base d ^ 16)^q := by
  rw [activeFrames,drop_empty]
  exact flat_bound _ _ _ (replay_bound p x w hd Q ε h hr U q)

open private Budget.base Budget.base_one Budget.eighteen from CritFPTAS.CA1V2_P25_Budget
local notation "A" => Budget.base hd ε h

/-- The portion left over for D3 after charging stops and row menus. -/
def initialBase := A^(N / 4 - 17)

private theorem room : initialBase hd ε h * (2 * base d ^ 16) ≤ Budget.allowance hd ε h := by
  have hn : 72 ≤ N := by
    unfold D0.contour
    dsimp only
    have aux (m n : ℕ) : 3 ≤ 2 * ((m+1)*(n+1))+1 := by
      have hp : 0 < (m+1)*(n+1) := by positivity
      omega
    exact le_trans (b := 8 * 3 * 3) (by decide)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 8 (aux _ _)) (aux _ _)).trans (Nat.le_succ _))
  have hb : base d ≤ A := by
    have ht : 16 * (d + 2) ≤ D0.trial hd ε := by
      unfold D0.trial D0.roles
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    have hl : base d ≤ (D0.trial hd ε:ℝ) := by unfold base; exact_mod_cast ht
    unfold Budget.base
    refine hl.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) (by simp :
      (1:ℝ) ≤ D0.copies d + 1)).trans ?_)
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hp := zero_le_one.trans (Budget.base_one hd ε h)
  have ht : 2 ≤ A := le_trans (by norm_num) (Budget.eighteen hd ε h)
  unfold initialBase Budget.allowance
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ht (pow_le_pow_left₀
    (by unfold base; positivity) hb 16) (by unfold base; positivity) hp) (pow_nonneg hp _)).trans ?_
  rw [← pow_succ',← pow_add,show N/4-17+(16+1) = N/4 by omega]

def Initial : Prop :=
  ∀ v : Word d x.t, x.P.live v → ∀ U q, 1 ≤ q → U.card ≤ q+1 →
    ((viable L₀ p x v U q).length : ℝ) ≤ initialBase hd ε h ^ q

theorem histories (hr : 1 ≤ p.R) (hh : Initial p x hd Q ε h) :
    Budget.Histories hd Q ε h p x := by
  intro v hv U q hq hu
  refine (before_menus p x v hd Q ε h hr U q).trans ((mul_le_mul_of_nonneg_right
    (hh v hv U q hq hu) (by unfold base; positivity)).trans ?_)
  rw [← mul_pow]
  have hp := zero_le_one.trans (Budget.base_one hd ε h)
  exact pow_le_pow_left₀ (by unfold initialBase base; positivity) (room hd ε h) q

end CritFPTAS.CA1V2J.P25.Menu
end
