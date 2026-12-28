import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Order
import CritFPTAS.CA1V2_P7_alt_agy_Geom
import CritFPTAS.CA1V2_P25_alt_agy_Configs

/-! Shared work invariants for the wall splice of words.md:142. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P21.Path P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2
open private P4.Has P4.region P4.Apart P4.contains_of_cover P4.compare_spans
  P4.Account P4.Account.inside P4.accounts P4.cover_spans P4.at_ob P4.Ob
  from CritFPTAS.CA1V2_P4
open private P21.Path.move_spec from CritFPTAS.CA1V2_P21_Path
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {P : Finset ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {w : Word d x.t} {bs cs : List (D4.Block d)}

open private P7.Stretch.left_paid from CritFPTAS.CA1V2_P7_Blockers
open private P7.altAgy.right_paid from CritFPTAS.CA1V2_P7_alt_agy_Geom
open private P25.altAgy.Configs.AttCovered P25.altAgy.Configs.layer_att_covered
  from CritFPTAS.CA1V2_P25_alt_agy_Configs
open private cross owns_iff from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Trace

abbrev InBlocks (bs : List (D4.Block d)) (n : ℕ) := P4.Has (bs.map D4.Block.span) n

def Remote (g : ℕ) (bs cs : List (D4.Block d)) :=
  ∀ ⦃n m⦄, InBlocks bs n → InBlocks cs m → n + g < m ∨ m + g < n

theorem Remote.symm (h : Remote g bs cs) : Remote g cs bs :=
  fun _ _ hm hn => (h hn hm).symm

theorem in_iff {n : ℕ} : InBlocks bs n ↔ owns bs n = true := by
  simp [InBlocks,P4.Has,owns_iff,P4.region]

theorem remote (hs : Separated L bs cs) : Remote L.block.g bs cs := by
  rintro n m ⟨b,hb,h⟩ ⟨c,hc,h'⟩
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hc
  rw [mem_Icc] at h h'
  have := cross hs hB hC
  omega

abbrev Paid (a : CA2.Replay d t) (n : ℕ) := P4.Has a.walls n

def Joint (a b c : CA2.Replay d t) : Prop :=
  (∀ v, Item.wd v ∈ c.work ↔ Item.wd v ∈ a.work ∨ Item.wd v ∈ b.work) ∧
  (∀ n, Paid c n ↔ Paid a n ∨ Paid b n) ∧
  (∀ r, r ∈ attached c.work ↔ r ∈ attached a.work ∨ r ∈ attached b.work)

variable {a b c : CA2.Replay d t}
theorem Joint.swap (h : Joint a b c) : Joint b a c :=
  ⟨fun v => (h.1 v).trans or_comm, fun i => (h.2.1 i).trans or_comm,
    fun r => (h.2.2 r).trans or_comm⟩

def Pin (P : Finset ℕ) (a : CA2.Replay d t) (n : ℕ) := n ∈ P ∨ Paid a n
def Mark (P : Finset ℕ) (a : CA2.Replay d t) (n : ℕ) :=
  Pin P a n ∨ ∃ v, Item.wd v ∈ a.work ∧ n ∈ Icc v.s v.e

structure Good (g : ℕ) (P : Finset ℕ) (a : CA2.Replay d t) : Prop where
  sound : Sound g a.work
  bound : ∀ y ∈ a.work, y.hi ≤ t
  last : ∃ y, a.work.getLast? = some y ∧ isOb y = true
  pin : ∀ i, Pin P a i → P4.Ob a.work i
  left : ∀ y ∈ a.work, isOb y = true → Pin P a y.lo
  right : ∀ y ∈ a.work, isOb y = true → Pin P a y.hi
  atts : ∀ i j rs, Item.ob i j rs ∈ a.work →
    (∀ r ∈ rs, i ≤ r.s ∧ r.s ≤ r.e ∧ r.e ≤ j ∧ Paid a r.s) ∧
    rs.Pairwise (fun r s => r.e < s.s)

theorem Good.inv (h : Good g P a) : SC.Phi.Inv g a.work := h.sound.inv

theorem Good.paid_le (h : Good g P a) {n : ℕ} (hn : Paid a n) : n ≤ t := by
  obtain ⟨y,hy,hi⟩ := h.pin n (Or.inr hn)
  exact (mem_Icc.mp (P4.at_ob.mp hi).2).2.trans (h.bound y hy)

theorem Good.mark (h : Good g P a) {n : ℕ} (hn : Mark P a n) :
    ∃ y ∈ a.work, n ∈ Icc y.lo y.hi := by
  rcases hn with hp|⟨v,hv,hn⟩
  · obtain ⟨y,hy,hi⟩ := h.pin n hp
    exact ⟨y,hy,(P4.at_ob.mp hi).2⟩
  exact ⟨_,hv,hn⟩

theorem Good.edges (h : Good g P a) {y : Item d} (hy : y ∈ a.work) :
    Mark P a y.lo ∧ Mark P a y.hi := by
  cases y with
  | ob => exact ⟨.inl (h.left _ hy rfl),.inl (h.right _ hy rfl)⟩
  | wd v => exact ⟨.inr ⟨v,hy,mem_Icc.mpr ⟨le_rfl,h.inv.lohi _ hy⟩⟩,
      .inr ⟨v,hy,mem_Icc.mpr ⟨h.inv.lohi _ hy,le_rfl⟩⟩⟩

theorem Joint.mark (h : Joint a b c) (hc : Covers cs b) {n : ℕ} :
    (Mark P a n → Mark P c n) ∧ (Mark P c n → Mark P a n ∨ InBlocks cs n) := by
  simp only [Mark,Pin,h.1,h.2.1]
  constructor
  · rintro ((hn|hn)|⟨v,hv,hn⟩)
    · exact .inl (.inl hn)
    · exact .inl (.inr (.inl hn))
    · exact .inr ⟨v,.inl hv,hn⟩
  · rintro ((hn|hn|hn)|⟨v,hv|hv,hn⟩)
    · exact .inl (.inl (.inl hn))
    · exact .inl (.inl (.inr hn))
    · exact .inr (hc.paid _ hn)
    · exact .inl (.inr ⟨v,hv,hn⟩)
    · exact .inr (hc.free v hv _ hn)

structure Reachable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (a : CA2.Replay d x.t) : Prop where
  hd : 2 ≤ d
  hr : 1 ≤ p.R
  hg : 2 ≤ L.block.g
  mem : ∃ n, a ∈ P3.layer L p x w n

variable {r s u : CA2.Replay d x.t}
theorem Reachable.good (h : Reachable L p x w r) : Good L.block.g (permanents x.P w) r := by
  obtain ⟨hd,hr,hg,n,ha⟩ := h
  have hP : ∀ n ∈ insert 0 (insert x.t (permanents x.P w)), n ≤ x.t := by
    simp only [mem_insert]
    rintro i (rfl|rfl|hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w i hi
  obtain ⟨hsrc,hreach⟩ := P3.layer_reach p x L w ha
  have hinit := P3.initial_ok hsrc hr (show 1 ≤ L.block.g by omega) hP (by simp) (by simp)
  have hi := (P3.layer_valid p x L w hr hg ha).1
  have hp := P3.Barrier.layer_protected p x L w hr hg ha
  have ht := P7.Stretch.bounds_layer hr hg ha
  obtain ⟨y,hy,hy',_⟩ := hp.last
  refine ⟨⟨hg,_,_,hinit,hreach⟩,ht,⟨_,hy,(P4.at_ob.mp hy').1⟩,?_,?_,?_,?_⟩
  · rintro i (hi|hi)
    · exact hp.holds i (by simp [hi])
    exact P4.Account.inside (P4.accounts hd p x L w hr hg ha) i hi
  · exact fun y hy ho => P7.Stretch.left_paid hd hr hg ha _ hy ho ((hi.lohi y hy).trans (ht y hy))
  · exact fun y hy ho => P7.altAgy.right_paid L p x w hd hr hg ha _ hy ho (ht y hy)
  intro i j rs hy
  obtain ⟨hh,hp⟩ := (P25.altAgy.Configs.obsOK_reach hinit hg hreach).2 i j rs hy
  refine ⟨fun q hq => ?_,hp⟩
  obtain ⟨h₁,h₂,h₃⟩ := hh q hq
  exact ⟨h₁,h₂,h₃,P25.altAgy.Configs.layer_att_covered hd hr hg ha i j rs hy q hq _
    (mem_Icc.mpr ⟨le_rfl,h₂⟩)⟩

abbrev nextAt (L : Plan d) (x : Instc d) (w : Word d x.t) (r : CA2.Replay d x.t) (z : Path.Choice d) :=
  D3.advance L.block.g (permanents x.P w) r z.1 z.2

theorem Reachable.step (h : Reachable L p x w r) {z : Path.Choice d}
    (hz : z ∈ (D3.moves L.block.g r.work).zipIdx) : Reachable L p x w (nextAt L x w r z) := by
  obtain ⟨hd,hr,hg,n,ha⟩ := h
  refine ⟨hd,hr,hg,n+1,?_⟩
  rw [P3.layer_succ]
  obtain ⟨he,hv,_⟩ := focus_spec (P21.Path.move_spec (branch_mem hz)).1
  have hu : unfinishedAny r.work = true := List.any_eq_true.mpr ⟨.wd z.1.word,by rw [he]; simp,hv⟩
  refine List.mem_flatMap.mpr ⟨r,ha,?_⟩
  rw [reduce,if_pos hu]
  exact List.mem_map_of_mem hz

theorem Reachable.back (h : Reachable L p x w r) {z : Path.Choice d}
    (hz : z ∈ (D3.moves L.block.g r.work).zipIdx) (hc : Covers bs (nextAt L x w r z)) :
    Covers bs r ∧ ∀ i ∈ P4.region z.1.hull, InBlocks bs i := by
  obtain ⟨n,ha⟩ := h.mem
  exact Covers.preimage h.hd h.hg h.good.inv (P4.accounts h.hd p x L w h.hr h.hg ha)
    h.good.bound (h.step hz).good.bound (branch_mem hz) hc
end CritFPTAS.CA1V2J.P22.K.A22.Back
end
