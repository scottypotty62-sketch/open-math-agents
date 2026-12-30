import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from the length-14 support and interval certificates in
-- sun-consecutive-lcm at commit 5cb1ddc. Long runs of zeros or ones
-- in a bit mask are represented exactly by shifting and adding or
-- subtracting the remaining low bits.
namespace SunCheck14
def addDigits (a n b : Nat) := (a <<< n) + b
def subDigits (a n b : Nat) := (a <<< n) - b
end SunCheck14

-- SunRaster
section
namespace SunRaster

abbrev Site := Nat × List Nat

def roll (scale bits prev : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    if prev ≤ x then (bits ||| roll scale bits x xs) <<< ((x-prev)*scale)
    else 0

def pack (clip pitch : Nat) : List Site → Nat
  | [] => 1
  | u :: us =>
    let tail := pack clip pitch us
    clip &&& roll (pitch+u.1) tail 0 u.2

def collect (pitch t j bits : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let part := (bits >>> (pitch*(t-x))) &&& ((1 <<< pitch) - 1)
    (part <<< (x*j)) ||| collect pitch t j bits xs

structure Grid where
  width : Nat
  t : Nat
  pivot : Site
  rest : List Site
  out : Nat

def Grid.sites (g : Grid) : List Site := g.pivot :: g.rest

def Grid.pitch (g : Grid) := g.width * g.t + 1

def Grid.ok (g : Grid) : Bool :=
  let clip := (1 <<< (g.pitch*(g.t+1))) - 1
  let bits := pack clip g.pitch g.rest
  g.sites.all (fun u => decide (u.1 ≤ g.width)) &&
  g.pivot.2.all (fun x => decide (x ≤ g.t)) &&
  g.out &&& collect g.pitch g.t g.pivot.1 bits g.pivot.2 == g.out

end SunRaster
end

-- SunRows
section
open Finset

namespace SunRows

def Cap {k : ℕ} (i : Fin k) : ℕ :=
  i.val.factorial * (k-1-i.val).factorial

def Guard {k : ℕ} (P R : ℕ) (d : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
    Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
    p ^ (Cap i).factorization p ∣ d i

def Hit (k T z : ℕ) : Prop :=
  ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
    (∀ i, 0 < a i ∧ a i ∣ Cap i) ∧ Guard P R a ∧
    (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
    z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

def Cover (k : ℕ) : Prop :=
  ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T → Hit k T z

end SunRows

namespace SunSupports

def HasMoment {k : ℕ} (d : Fin k → ℕ) (S Z : ℕ) : Prop :=
  ∃ a : Fin k → ℕ, (∀ i, 0 < a i ∧ d i ∣ a i ∧ a i ∣ SunRows.Cap i) ∧
    (∑ i, a i) = S ∧ (∑ i, a i * i.val) = Z

def Span {k : ℕ} (d : Fin k → ℕ) (S lo hi : ℕ) : Prop :=
  ∀ Z, lo ≤ Z → Z < hi → HasMoment d S Z

end SunSupports

namespace SunRows
open SunSupports

def Conditions {k : ℕ} (T P R S : ℕ) (d : Fin k → ℕ) : Prop :=
  0 < P ∧ R < P ∧ Guard P R d ∧ S ≤ (k-1).factorial ∧ S * P ∣ T

theorem hit {k T P R S Z z : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (support : HasMoment d S Z)
    (eq : z ≡ S * R + Z [MOD S * P]) : Hit k T z := by
  obtain ⟨hp,hr,g,small,period⟩ := c
  obtain ⟨a,ha,mass,moment⟩ := support
  refine ⟨P,R,a,hp,hr,fun i => ⟨(ha i).1,(ha i).2.2⟩,?_,?_,?_,?_⟩
  · exact fun p prime lt i e => (g p prime lt i e).trans (ha i).2.1
  · exact mass.le.trans small
  · rwa [mass]
  · rwa [mass, moment]

theorem span_hit {k T P R S lo hi Z z : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (support : Span d S lo hi)
    (l : lo ≤ Z) (h : Z < hi)
    (eq : z ≡ S * R + Z [MOD S * P]) : Hit k T z :=
  hit c (support Z l h) eq

end SunRows
end

-- SunRasterSound
section
namespace SunRaster

inductive Choice : List Site → ℕ → ℕ → Prop where
  | nil : Choice [] 0 0
  | cons {u : Site} {x t y : ℕ} {us} :
    x ∈ u.2 → Choice us t y → Choice (u :: us) (x+t) (u.1*x+y)

theorem inside {a b i : ℕ} (sub : a &&& b = a)
    (hit : a.testBit i = true) : b.testBit i = true := by
  have e := congrArg (fun n : ℕ => n.testBit i) sub
  simpa only [Nat.testBit_and, hit, Bool.true_and] using e

theorem rolling {scale bits prev n : ℕ} {xs : List ℕ}
    (hit : (roll scale bits prev xs).testBit n = true) :
    ∃ x ∈ xs, ∃ c, n + prev*scale = c + x*scale ∧ bits.testBit c = true := by
  induction xs generalizing prev n with
  | nil => simp [roll] at hit
  | cons x xs ih =>
    by_cases h : prev ≤ x
    · simp only [roll, if_pos h, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_or, Bool.or_eq_true] at hit
      have e : (x-prev)*scale + prev*scale = x*scale := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h]
      rcases hit with ⟨_,one|more⟩
      · exact ⟨x, List.mem_cons_self, _, by omega, one⟩
      · obtain ⟨w,hw,c,hc,hb⟩ := ih more
        exact ⟨w,List.mem_cons_of_mem x hw,c,by omega,hb⟩
    · simp [roll,h] at hit

theorem packed {clip pitch w code : ℕ} {l : List Site}
    (hw : ∀ u ∈ l, u.1 ≤ w)
    (h : (pack clip pitch l).testBit code = true) :
    ∃ a b : ℕ, code = pitch*a + b ∧ b ≤ w*a ∧ Choice l a b := by
  induction l generalizing code with
  | nil =>
    simp only [pack, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨0,0, by simp [h], Nat.zero_le _, Choice.nil⟩
  | cons u us ih =>
    simp only [pack, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨x,hx,c,e,hc⟩ := rolling h.2
    obtain ⟨t,y,ec,lim,proof⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem u hv)) hc
    have l := Nat.mul_le_mul_right x (hw u (List.mem_cons_self ..))
    refine ⟨x+t, u.1*x+y, ?_, ?_, Choice.cons hx proof⟩
    · rw [Nat.zero_mul, Nat.add_zero, ec, Nat.mul_comm x, Nat.add_mul] at e
      rw [Nat.mul_add]
      omega
    · rw [Nat.mul_add]; omega

theorem collected {p t j y bits : ℕ} {xs : List ℕ}
    (h : (collect p t j bits xs).testBit y = true) :
    ∃ x ∈ xs, ∃ z < p, y = j*x + z ∧ bits.testBit (p*(t-x)+z) = true := by
  induction xs with
  | nil => simp [collect] at h
  | cons x xs ih =>
    simp only [collect, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight] at h
    rcases h with ⟨le,bit,mask⟩ | rest
    · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at mask
      refine ⟨x, List.mem_cons_self, _, mask, by rw [Nat.mul_comm j]; omega, ?_⟩
      simpa only [Nat.add_comm] using bit
    · obtain ⟨x,hx,ok⟩ := ih rest
      exact ⟨x,List.mem_cons_of_mem _ hx,ok⟩

theorem slice {a b w t s z : ℕ}
    (small : s ≤ t) (bound : b ≤ w*a) (hz : z < w*t+1)
    (h : (w*t+1)*s + z = (w*t+1)*a + b) : s = a ∧ z = b := by
  rcases lt_trichotomy a s with lt|eq|gt
  · have m := Nat.mul_le_mul_left (w*t+1) (show a+1 ≤ s from lt)
    have n := Nat.mul_le_mul_left w (show a ≤ t by omega)
    rw [Nat.mul_succ] at m
    omega
  · subst a; exact ⟨rfl, Nat.add_left_cancel h⟩
  · have m := Nat.mul_le_mul_left (w*t+1) (show s+1 ≤ a from gt)
    rw [Nat.mul_succ] at m
    omega

theorem Grid.sound {g : Grid} (ok : g.ok = true) {y : ℕ}
    (h : g.out.testBit y = true) : Choice g.sites g.t y := by
  simp only [Grid.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨x,hx,z,hz,e,hb⟩ := collected (inside ok.2 h)
  have hw : ∀ u ∈ g.rest, u.1 ≤ g.width :=
    fun u hu => ok.1.1 u (List.mem_cons_of_mem _ hu)
  obtain ⟨a,b,eq,lim,c⟩ := packed hw hb
  obtain ⟨rfl,rfl⟩ := slice (Nat.sub_le g.t x) lim hz eq
  rw [e]
  have step := Choice.cons (u:=g.pivot) hx c
  rwa [Nat.add_sub_of_le (ok.1.2 x hx)] at step

end SunRaster
end

-- SunPanels
section
namespace SunRaster
abbrev Panel := ℕ × List ℕ

def masks : List Panel → ℕ
  | [] => 0
  | p :: ps => p.1 ||| masks ps

def stretch (d L : ℕ) (sel : List ℕ) : ℕ :=
  if d = 1 then L else roll d 1 0 sel

def check (q low high goal : ℕ) (ps : List Panel) : Bool :=
  let want := (1 <<< q) - 1
  (want &&& masks ps == want) &&
    ps.all (fun p =>
       (goal &&& roll 1 high 0 p.2 == goal) &&
       p.2.all (fun j => p.1 &&& (low >>> (q*j)) == p.1))

theorem stretch_bit {d L i : ℕ} {sel : List ℕ}
    (valid : ∀ x ∈ sel, L.testBit x = true)
    (h : (stretch d L sel).testBit i = true) :
    ∃ x, L.testBit x = true ∧ i = d*x := by
  by_cases e : d = 1
  · exact ⟨i,by simpa [stretch,e] using h,by simp [e]⟩
  rw [stretch,if_neg e] at h
  obtain ⟨x,hx,c,eq,hc⟩ := rolling h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hc
  exact ⟨x,valid x hx,by simpa [hc,Nat.mul_comm] using eq⟩

theorem mask_hit {r : ℕ} {ps : List Panel} (h : (masks ps).testBit r = true) :
    ∃ p ∈ ps, p.1.testBit r = true := by
  induction ps with
  | nil => simp [masks] at h
  | cons p ps ih =>
    simp only [masks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with a|b
    · exact ⟨p,List.mem_cons_self,a⟩
    · obtain ⟨v,hv,bit⟩ := ih b
      exact ⟨v,List.mem_cons_of_mem p hv,bit⟩

theorem panel_hit {q X Y goal r b : ℕ} {ps : List Panel}
    (ok : check q X Y goal ps = true)
    (hr : r < q) (hb : goal.testBit b = true) :
    ∃ x y, X.testBit x = true ∧ Y.testBit y = true ∧ q*b+r = x + q*y := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have bit : ((1 <<< q)-1 : ℕ).testBit r = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hr
  obtain ⟨p,hp,hm⟩ := mask_hit (inside ok.1 bit)
  obtain ⟨a,c⟩ := ok.2 p hp
  obtain ⟨j,hj,y,e,hit⟩ := rolling (inside a hb)
  have hi := inside (c j hj) hm
  rw [Nat.testBit_shiftRight] at hi
  simp only [Nat.mul_one, Nat.add_zero] at e
  exact ⟨_,y,hi,hit,by rw [e,Nat.mul_add];omega⟩

structure Panels where
  d : ℕ
  q : ℕ
  off : ℕ
  sel : List ℕ
  goal : ℕ
  rows : List Panel

def Panels.ok (p : Panels) (L H : ℕ) : Bool :=
  decide (0 < p.q) &&
  p.sel.all (fun x => L.testBit x) &&
  check p.q (stretch p.d L p.sel <<< p.off) H p.goal p.rows

theorem Panels.apply {p : Panels} {L H r b : ℕ}
    (ok : p.ok L H = true)
    (hr : r < p.q) (hb : p.goal.testBit b = true) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧
      p.q*b + r = p.off + p.d*x + p.q*y := by
  simp only [Panels.ok, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨a,y,hh,hy,e⟩ := panel_hit ok.2 hr hb
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨x,hx,eq⟩ := stretch_bit ok.1.2 hh.2
  exact ⟨x,y,hx,hy,by omega⟩

end SunRaster
end

-- SunRasterStep
section
namespace SunRaster
open Finset SunRows SunSupports

def Legal {k : ℕ} (need : Fin k → ℕ) (i : Fin k) (x : ℕ) : Prop :=
  0 < x ∧ need i ∣ x ∧ x ∣ Cap i

instance {k : ℕ} (need : Fin k → ℕ) (i : Fin k) (x : ℕ) :
    Decidable (Legal need i x) := by unfold Legal; infer_instance

def ids (l : ℕ) (us : List Site) : List ℕ := us.map fun u => l + u.1

def menu {k : ℕ} (need a : Fin k → ℕ) (l d : ℕ) (u : Site) : Bool :=
  if h : l+u.1 < k then
    let i : Fin k := ⟨l+u.1,h⟩
    u.2.all fun x => decide (Legal need i (a i+d*x))
  else false

variable {k : ℕ} {need a : Fin k → ℕ} {l d t y : ℕ} {us : List Site}

theorem use_choice (c : Choice us t y)
    (goods : us.all (menu need a l d) = true)
    (nd : (ids l us).Nodup)
    (base : ∀ i, Legal need i (a i)) :
    ∃ f : Fin k → ℕ, (∀ i, Legal need i (f i)) ∧
      (∀ i : Fin k, i.val ∉ ids l us → f i = a i) ∧
      (∑ i, f i) = (∑ i, a i) + d*t ∧
      (∑ i, f i * i.val) = (∑ i, a i * i.val) + d*(l*t + y) := by
  induction c with
  | nil => exact ⟨a,base,fun _ _ => rfl,by simp,by simp⟩
  | @cons u x t y us hx _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at goods
    rw [show ids l (u::us) = (l+u.1) :: ids l us by rfl, List.nodup_cons] at nd
    obtain ⟨f,hf,off,w,z⟩ := ih goods.2 nd.2
    have idx : l+u.1 < k := by
      by_contra h
      have bad := goods.1
      simp [menu,h] at bad
    let p : Fin k := ⟨l+u.1,idx⟩
    have eq : f p = a p := off p nd.1
    let g := fun j : Fin k => f j + if j = p then d*x else 0
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases h : j = p
      · subst j
        have valid := goods.1
        simp only [menu, dif_pos idx, List.all_eq_true, decide_eq_true_eq] at valid
        simpa only [g, if_true, eq] using valid _ hx
      · simpa only [g, if_neg h, Nat.add_zero] using hf j
    · intro j hj
      have n : j.val ≠ l+u.1 ∧ j.val ∉ ids l us := by simpa only [ids,List.map_cons,List.mem_cons,not_or] using hj
      have e : j ≠ p := fun h => n.1 (congrArg Fin.val h)
      simp [g,e,off j n.2]
    · simp only [g, sum_add_distrib, w, Finset.sum_ite_eq', mem_univ, if_true]
      ring
    · simp only [g, Nat.add_mul, sum_add_distrib, z, ite_mul, Nat.zero_mul,
        sum_ite_eq', mem_univ, if_true, p]
      ring

theorem agree {b : Fin k → ℕ} (g : us.all (menu need a l d) = true)
    (eq : ∀ i : Fin k, i.val ∈ ids l us → b i = a i) :
    us.all (menu need b l d) = true := by
  rw [List.all_eq_true] at g ⊢
  intro u hu
  have h := g u hu
  by_cases e : l + u.1 < k
  · have he := eq ⟨l+u.1,e⟩ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    simpa only [menu, dif_pos e, he] using h
  · simp [menu, e] at h

theorem two {b q r z : ℕ} {L H : Grid}
    (left : L.ok = true) (right : H.ok = true)
    (base : ∀ i, Legal need i (a i))
    (ls : L.sites.all (menu need a l d) = true)
    (hs : H.sites.all (menu need a r q) = true)
    (nd : (ids l L.sites ++ ids r H.sites).Nodup)
    (x : L.out.testBit b = true) (y : H.out.testBit z = true) :
    HasMoment need ((∑ i, a i) + d*L.t + q*H.t)
      ((∑ i, a i * i.val) + d*(l*L.t + b) + q*(r*H.t + z)) := by
  rw [List.nodup_append] at nd
  obtain ⟨f,ok,off,w,u⟩ := use_choice (Grid.sound left x) ls nd.1 base
  have ready := agree (b:=f) hs (fun i hi => off i (fun e => nd.2.2 i.val e i.val hi rfl))
  obtain ⟨g,h,_,w',u'⟩ := use_choice (Grid.sound right y) ready nd.2.1 ok
  exact ⟨g,h,by rw [w',w],by rw [u',u]⟩

end SunRaster
end

-- SunReflect
section
namespace SunRows
open Finset

private theorem rev_cap {k : ℕ} (i : Fin k) : Cap i.rev = Cap i := by
  unfold Cap
  have u : k-1-i.rev.val = i.val := by rw [Fin.val_rev]; omega
  have v : i.rev.val = k-1-i.val := by rw [Fin.val_rev]; omega
  rw [u,v,mul_comm]

theorem rev_guard {k P R Q : ℕ} {a : Fin k → ℕ} (g : Guard P R a)
    (q : P ∣ R + Q + (k-1)) : Guard P Q (fun i => a i.rev) := by
  intro p hp pk i h
  rw [← rev_cap i]
  apply g p hp pk
  have s := Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans q) h
  rwa [show R+Q+(k-1) - (Q+i.val) = R+i.rev.val by rw [Fin.val_rev]; omega] at s

theorem rev_moment {k : ℕ} (a : Fin k → ℕ) :
    (∑ i, a i * i.val) + (∑ i : Fin k, a i.rev * i.val) = (∑ i, a i) * (k-1) := by
  have h := Equiv.sum_comp Fin.revPerm (fun i : Fin k => a i.rev * i.val)
  change ∑ i : Fin k, a i.rev.rev * i.rev.val = ∑ i : Fin k, a i.rev * i.val at h
  simp only [Fin.rev_rev] at h
  rw [← h, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  congr 1
  rw [Fin.val_rev]
  omega

theorem reflect {k T z w : ℕ} (h : Hit k T z) (e : T ∣ z+w) : Hit k T w := by
  obtain ⟨P,R,a,hp,_,ha,g,small,per,hz⟩ := h
  let Q := (P - (R + (k-1)) % P) % P
  have q : P ∣ R+Q+(k-1) := by
    apply Nat.dvd_of_mod_eq_zero
    let u := R+(k-1)
    have s := Nat.mod_lt u hp
    rw [show R+Q+(k-1) = u + ((P-u%P)%P) by dsimp [Q,u]; omega]
    rw [Nat.add_mod_mod,Nat.add_mod,Nat.add_mod_mod,
      Nat.add_sub_of_le s.le,Nat.mod_self]
  have mass : (∑ i : Fin k, a i.rev) = ∑ i, a i := Equiv.sum_comp Fin.revPerm a
  refine ⟨P,Q,(fun i => a i.rev),hp,Nat.mod_lt _ hp,?_,rev_guard g q,?_,?_,?_⟩
  · intro i
    simpa only [rev_cap] using ha i.rev
  · rwa [mass]
  · rwa [mass]
  rw [mass]
  apply Nat.ModEq.add_left_cancel hz
  apply (Nat.modEq_zero_iff_dvd.mpr (per.trans e)).trans
  symm
  apply Nat.modEq_zero_iff_dvd.mpr
  have idn :
      (∑ i, a i) * R + (∑ i, a i * i.val) +
        ((∑ i, a i) * Q + (∑ i : Fin k, a i.rev * i.val)) =
        (∑ i, a i) * (R+Q+(k-1)) := by
    rw [Nat.mul_add, Nat.mul_add, ← rev_moment a]
    omega
  rw [idn]
  exact Nat.mul_dvd_mul_left _ q

end SunRows
end

-- SunIntervals
section
open SunSupports
namespace SunRows

/-- A whole congruence class is good at the final common period T. -/
def Good (k T m x : ℕ) : Prop := ∀ z, z ≡ x [MOD m] → Hit k T z

/-- A chosen representative of an interval need not be reduced modulo m. -/
def Run (k T m a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x < b → Good k T m x

theorem Good.induce {k T m x u y : ℕ} (h : Good k T m x)
    (d : m ∣ u) (e : y ≡ x [MOD m]) : Good k T u y :=
  fun z hz => h z ((hz.of_dvd d).trans e)

theorem run_of_span {k T P R S lo hi : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (s : Span d S lo hi) :
    Run k T (S*P) (S*R+lo) (S*R+hi) := by
  intro x l h z eq
  apply span_hit (Z := x-S*R) c s (by omega) (by omega)
  rwa [Nat.add_sub_of_le (show S*R ≤ x by omega)]

theorem Run.trim {k T m a b c d : ℕ} (p : Run k T m a b)
    (l : a ≤ c) (h : d ≤ b) : Run k T m c d :=
  fun x lo hi => p x (l.trans lo) (hi.trans_le h)

theorem Run.join {k T m a b c d : ℕ} (p : Run k T m a b)
    (q : Run k T m c d) (l : c ≤ b) : Run k T m a d := by
  intro x lo hi
  by_cases e : x < b
  · exact p x lo e
  · exact q x (by omega) hi

theorem Run.translate {k T m a b c d u : ℕ} (p : Run k T m a b)
    (div : m ∣ u) (start : c ≡ a [MOD m]) (width : a+d ≤ b+c) :
    Run k T u c d := by
  intro x lo hi
  apply (p (a+(x-c)) (by omega) (by omega)).induce div
  have s := start.add_right (x-c)
  rwa [Nat.add_sub_of_le lo] at s

theorem Good.reflect {k T m x y : ℕ} (h : Good k T m x)
    (pos : 0 < T) (d : m ∣ T) (e : m ∣ x+y) : Good k T m y := by
  intro z hz
  let w := T - z%T
  have sum : T ∣ w+z := by
    have q : T ∣ w+z%T := by
      dsimp [w]
      rw [Nat.sub_add_cancel (Nat.mod_lt z pos).le]
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod_mod]
    exact Nat.mod_eq_zero_of_dvd q
  have e' : w+z ≡ x+y [MOD m] := (Nat.modEq_zero_iff_dvd.mpr
    (d.trans sum)).trans (Nat.modEq_zero_iff_dvd.mpr e).symm
  exact SunRows.reflect (h w (Nat.ModEq.add_right_cancel hz e')) sum

theorem Run.reverse {k T m a b c d : ℕ} (p : Run k T m a b)
    (pos : 0 < T) (dv : m ∣ T) (start : m ∣ b-1+c)
    (width : a+d ≤ b+c) : Run k T m c d := by
  intro y lo hi
  let x := b-1-(y-c)
  have xx : x+y = b-1+c := by dsimp [x]; omega
  apply (p x (by omega) (by omega)).reflect pos dv
  rwa [xx]

/-- A gap list may be redundant, unsorted or overlapping. -/
abbrev Ranges := List (ℕ × ℕ)
def Inside (x : ℕ) (g : Ranges) : Prop := ∃ j ∈ g, j.1 ≤ x ∧ x < j.2

def Screen (k T m : ℕ) (g : Ranges) : Prop :=
  ∀ z, z < T → Hit k T z ∨ Inside (z % m) g

theorem Screen.start (k T m : ℕ) (pos : 0 < m) : Screen k T m [(0,m)] :=
  fun z _ => Or.inr ⟨(0,m),by simp,Nat.zero_le _,Nat.mod_lt z pos⟩

theorem Screen.finish {k T m : ℕ} (p : Screen k T m []) (pos : 0 < T) : Cover k := by
  refine ⟨T,pos,fun z hz => (p z hz).resolve_right ?_⟩
  rintro ⟨i,h,_⟩
  exact List.not_mem_nil h

theorem Screen.lift {k T m n : ℕ} {g h : Ranges} (p : Screen k T m g)
    (d : m ∣ n) (pos : 0 < n)
    (copy : ∀ x, x < n → Inside (x % m) g → Inside x h) : Screen k T n h := by
  intro z hz
  apply (p z hz).imp_right
  intro a
  apply copy _ (Nat.mod_lt z pos)
  rwa [Nat.mod_mod_of_dvd _ d]

def cut (a b : ℕ) (g : Ranges) : Ranges :=
  g.flatMap fun j =>
    (if j.1 < min j.2 a then [(j.1,min j.2 a)] else []) ++
    (if max j.1 b < j.2 then [(max j.1 b,j.2)] else [])

theorem Screen.subtract {k T m a b : ℕ} {g : Ranges} (p : Screen k T m g)
    (r : Run k T m a b) : Screen k T m (cut a b g) := by
  intro z hz
  rcases p z hz with yes | ⟨j,hj,l,u⟩
  · exact Or.inl yes
  by_cases lo : a ≤ z % m
  · by_cases hi : z % m < b
    · exact Or.inl (r _ lo hi z (Nat.mod_modEq z m).symm)
    · right
      refine ⟨(max j.1 b,j.2),List.mem_flatMap.mpr ⟨j,hj,List.mem_append.mpr
        (Or.inr ?_)⟩,max_le l (by omega),u⟩
      simp [show max j.1 b < j.2 by omega]
  · right
    refine ⟨(j.1,min j.2 a),List.mem_flatMap.mpr ⟨j,hj,List.mem_append.mpr
      (Or.inl ?_)⟩,l,lt_min u (by omega)⟩
    simp [show j.1 < min j.2 a by omega]
end SunRows
end

-- SunSweep
section
namespace SunRows

def copies (m f : ℕ) (g : Ranges) : Ranges :=
  (List.range f).flatMap fun i => g.map (fun j => (j.1 + m*i,j.2 + m*i))

theorem Screen.replicate {k T m f : ℕ} {g : Ranges} (s : Screen k T m g)
    (hm : 0 < m) (hf : 0 < f) : Screen k T (m*f) (copies m f g) := by
  refine s.lift (dvd_mul_right m f) (Nat.mul_pos hm hf) ?_
  intro x h inside
  rcases inside with ⟨j,hj,l,u⟩
  have lim : x / m < f := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm])
  refine ⟨(j.1+m*(x/m),j.2+m*(x/m)),List.mem_flatMap.mpr
    ⟨x/m,List.mem_range.mpr lim,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,?_,?_⟩ <;>
    dsimp only <;> have := Nat.mod_add_div x m <;> omega

def sweep (g : Ranges) : Ranges → Ranges
  | [] => g
  | j::js => sweep (cut j.1 j.2 g) js

theorem Screen.sweep {k T m : ℕ} {g rays : Ranges} (s : Screen k T m g)
    (h : ∀ j ∈ rays, Run k T m j.1 j.2) :
    Screen k T m (SunRows.sweep g rays) := by
  induction rays generalizing g with
  | nil => exact s
  | cons j js ih =>
    exact ih (s.subtract (h j (List.mem_cons_self ..)))
      (fun l hl => h l (List.mem_cons_of_mem j hl))

structure Stage where
  factor : ℕ
  rays : Ranges

def ValidStage (k T m : ℕ) (s : Stage) : Prop :=
  0 < s.factor ∧ ∀ j ∈ s.rays, Run k T (m*s.factor) j.1 j.2

def Sound (k T m : ℕ) : List Stage → Prop
  | [] => True
  | s::ss => ValidStage k T m s ∧ Sound k T (m*s.factor) ss

def gaps (m : ℕ) (g : Ranges) : List Stage → Ranges
  | [] => g
  | s::ss => gaps (m*s.factor) (sweep (copies m s.factor g) s.rays) ss

theorem Screen.complete {k T m : ℕ} {g : Ranges} {stages : List Stage}
    (s : Screen k T m g) (hp : 0 < m) (ht : 0 < T)
    (h : Sound k T m stages) (done : gaps m g stages = []) : Cover k := by
  induction stages generalizing m g with
  | nil =>
    simp only [gaps] at done
    subst g
    exact s.finish ht
  | cons a as ih =>
    simp only [Sound] at h
    exact ih ((s.replicate hp h.1.1).sweep h.1.2) (Nat.mul_pos hp h.1.1) h.2 done

theorem certified {k T : ℕ} {stages : List Stage}
    (ht : 0 < T) (h : Sound k T 1 stages)
    (done : gaps 1 [(0,1)] stages = []) : Cover k :=
  (Screen.start k T 1 (by decide)).complete (by decide) ht h done

theorem certified_from {k T m : ℕ} {stages : List Stage}
    (ht : 0 < T) (hm : 0 < m) (h : Sound k T m stages)
    (done : gaps m [(0,m)] stages = []) : Cover k :=
  (Screen.start k T m hm).complete hm ht h done

end SunRows
end

-- SunBands14
section
namespace SunBands

def Band (k T P R S : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ b ∈ xs, SunRows.Run k T (S*P) (S*R+b.1) (S*R+b.2)

def bands14_1 : List (ℕ × ℕ) := [
  (3736471,10382551),(3692119,3714295),(3716311,3734455),(10399351,10406071),(3660535,3666583),
  (3684055,3690103),(3668599,3673303),(3655831,3659863),(10386583,10390615),(10434967,10438999),
  (10391287,10394647),(10448407,10451095),(3632311,3634327),(3645751,3647767),(3649783,3651799),
  (3675319,3677335),(3606103,3607447),(3643735,3645079),(10422871,10424215),(3610135,3610807),
  (3620215,3620887),(3679351,3680023),(10396663,10397335)]

def Valid14_1 : Prop := Band 14 5443200000 840 361 1080000 bands14_1

def bands14_2 : List (ℕ × ℕ) := [
  (1914549,12135669),(1565109,1668597),(1669269,1706229),(1735797,1751253),(1500597,1514037),
  (1716981,1730421),(1784853,1793589),(1540245,1546293),(1529493,1534869),(1548309,1551669),
  (1552341,1555701),(1708245,1711605),(1556373,1559061),(1535541,1537557),(1712277,1714293),
  (1753941,1755957),(1756629,1758645),(1766037,1768053),(1731093,1731765),(1764693,1765365),
  (1783509,1784181),(1800309,1800981),(1885653,1886325),(1911861,1912533),(1913205,1913877)]

def Valid14_2 : Prop := Band 14 5443200000 840 121 1080000 bands14_2

def bands14_3 : List (ℕ × ℕ) := [
  (1904470,12125590),(12371542,12475030),(12333910,12370870),(12288886,12304342),(12309046,12322486),
  (12526102,12539542),(12246550,12255286),(12493846,12499222),(12510646,12516022),(12505270,12509974),
  (12475702,12479734),(12484438,12487798),(12328534,12331222),(12481078,12483766),(12488470,12491158),
  (12272086,12274102),(12281494,12283510),(12284182,12286198),(12325846,12327862),(12502582,12504598),
  (12524086,12525430),(12126262,12126934),(12153814,12154486),(12239158,12239830),(12255958,12256630),
  (12274774,12275446),(12286870,12287542)]

def Valid14_3 : Prop := Band 14 5443200000 840 226 1080000 bands14_3

def bands14_4 : List (ℕ × ℕ) := [
  (2039976,12079016),(12079656,12130856),(12141096,12190376),(12248616,12256936),(12358696,12367016),
  (12131496,12139176),(12259496,12267176),(12318376,12326056),(12240936,12247976),(12309416,12316456),
  (12191016,12197416),(12267816,12274216),(12210856,12216616),(12303656,12308776),(12293416,12297896),
  (12369576,12373416),(12205096,12208296),(12411176,12414376),(12422056,12425256),(12226216,12228776),
  (12300456,12303016),(12326696,12329256),(12352296,12354856),(12355496,12358056),(12233256,12235176),
  (12236456,12238376),(12274856,12276776),(12277416,12279336),(12280616,12282536),(12287016,12288936),
  (12390696,12392616),(12200616,12201896),(12203176,12204456),(12208936,12210216),(12224296,12225576),
  (12298536,12299816),(12344616,12345896),(12406056,12407336),(12415016,12416296),(12139816,12140456),
  (12217256,12217896),(12219816,12220456),(12258216,12258856),(12333096,12333736),(12346536,12347176),
  (12379816,12380456),(12381736,12382376),(12387496,12388136),(12388776,12389416),(12404776,12405416)]

def Valid14_4 : Prop := Band 14 5443200000 840 106 1080000 bands14_4

def bands14_5 : List (ℕ × ℕ) := [
  (3365681,10857101),(3175061,3230681),(3269561,3313841),(3326261,3365141),(3242561,3268481)]

def Valid14_5 : Prop := Band 14 5443200000 840 25 1080000 bands14_5

def bands14_6 : List (ℕ × ℕ) := [
  (3458562,10822542)]

def Valid14_6 : Prop := Band 14 5443200000 840 130 1080000 bands14_6

def bands14_7 : List (ℕ × ℕ) := [
  (2419053,9933153)]

def Valid14_7 : Prop := Band 14 5443200000 840 265 1080000 bands14_7

def bands14_8 : List (ℕ × ℕ) := [
  (2195494,9886174),(2062654,2093434),(2026474,2056714),(1908214,1937914),(2133934,2163094),
  (2101534,2120974),(2179294,2193874),(1992454,2005414),(1698154,1708414),(1866094,1876354),
  (1879594,1889854),(1947094,1957354),(1968154,1978414),(2008654,2018914)]

def Valid14_8 : Prop := Band 14 5443200000 840 370 1080000 bands14_8

def bands14_9 : List (ℕ × ℕ) := [
  (2983161,10397901),(11388261,11443341),(10410321,10441101),(11369901,11384481)]

def Valid14_9 : Prop := Band 14 5443200000 840 322 1080000 bands14_9

def bands14_10 : List (ℕ × ℕ) := [
  (1947819,12118539),(1562091,1713291),(1721355,1733451),(1939083,1947147),(1713963,1720011),
  (1928331,1934379),(1741515,1746891),(1924299,1927659),(1935051,1937739),(1734123,1735467),
  (1748907,1750251),(1888683,1890027),(1890699,1892043),(1896747,1898091),(1922283,1923627),
  (1747563,1748235),(1751595,1752267),(1898763,1899435)]

def Valid14_10 : Prop := Band 14 5443200000 840 241 1080000 bands14_10

def bands14_11 : List (ℕ × ℕ) := [
  (1968652,12142732),(12376588,12523756),(1561420,1668268),(1670284,1711276),(1936396,1957900),
  (1543276,1560748),(12352396,12367180),(1717996,1728076),(12151468,12160204),(12367852,12374572),
  (1736140,1741516),(12335596,12340972),(1535212,1539916),(12143404,12145420),(1743532,1744876),
  (12146092,12147436),(12162220,12163564),(12188428,12189772),(12190444,12191788),(12198508,12199852),
  (12200524,12201868),(12342988,12344332),(1668940,1669612),(1728748,1729420),(12148108,12148780),
  (12150124,12150796),(12160876,12161548),(12164908,12165580),(12195820,12196492),(12341644,12342316),
  (12375244,12375916)]

def Valid14_11 : Prop := Band 14 5443200000 840 346 1080000 bands14_11

def bands14_12 : List (ℕ × ℕ) := [
  (1753568,12216608)]

def Valid14_12 : Prop := Band 14 5443200000 840 217 1080000 bands14_12

def bands14_13 : List (ℕ × ℕ) := [
  (2092696,9557116)]

def Valid14_13 : Prop := Band 14 5443200000 840 97 1080000 bands14_13

def bands14_14 : List (ℕ × ℕ) := [
  (2058137,9619757),(9668357,9773657),(9776897,9843317),(9631637,9654317)]

def Valid14_14 : Prop := Band 14 5443200000 840 202 1080000 bands14_14

def bands14_15 : List (ℕ × ℕ) := [
  (4056061,12420121)]

def Valid14_15 : Prop := Band 14 5443200000 840 82 1080000 bands14_15

def bands14_16 : List (ℕ × ℕ) := [
  (6391757,12523457),(6375557,6391217),(6356657,6367997)]

def Valid14_16 : Prop := Band 14 5443200000 840 145 1080000 bands14_16

def bands14_17 : List (ℕ × ℕ) := [
  (6153078,12485658)]

def Valid14_17 : Prop := Band 14 5443200000 840 250 1080000 bands14_17

def bands14_19 : List (ℕ × ℕ) := [
  (2682334,12672874)]

def Valid14_19 : Prop := Band 14 5443200000 840 76 1080000 bands14_19

def bands14_20 : List (ℕ × ℕ) := [
  (2166502,10040782)]

def Valid14_20 : Prop := Band 14 5443200000 840 247 1080000 bands14_20

def bands14_21 : List (ℕ × ℕ) := [
  (4635541,9992981)]

def Valid14_21 : Prop := Band 14 5443200000 840 196 1080000 bands14_21

def bands14_22 : List (ℕ × ℕ) := [
  (4605096,9961896)]

def Valid14_22 : Prop := Band 14 5443200000 840 316 1080000 bands14_22

def bands14_23 : List (ℕ × ℕ) := [
  (1229591,5727791),(5728331,6649031),(6939551,7207391),(6759191,6937391),(7747391,7904531),
  (7290011,7415291),(7415831,7504931),(7207931,7289471),(6649571,6727331),(7679351,7746851),
  (7561631,7625891),(7996871,8054111),(7506011,7561091),(7626431,7678811),(8116211,8155091),
  (6727871,6757031),(8235551,8262551),(7962851,7986071),(8468291,8491511),(8613551,8634611),
  (7906151,7926671),(8341391,8361911),(8381351,8400791),(8087591,8106491),(8730731,8747471),
  (8519051,8535251),(8188031,8203151),(8698871,8713991),(8071931,8086511),(7948271,7960691),
  (8641091,8653511),(8168591,8180471),(7928291,7939631),(8755571,8766371),(8949431,8960231),
  (8548751,8559011),(8673491,8683751),(8661071,8670791),(8058431,8067611),(8217191,8226371),
  (7988231,7996331),(8459651,8467751),(8688611,8696711),(8865191,8873291),(8273351,8280911),
  (8363531,8371091),(8714531,8722091),(8836571,8844131),(8263091,8270111),(8302511,8309531),
  (8511491,8518511),(8780411,8787431),(8787971,8794991),(8844671,8851691),(8452631,8459111),
  (9043931,9050411),(8208011,8213951),(8438051,8443991),(8894891,8900831),(8372711,8378111),
  (8830631,8836031),(8905151,8910551),(8976431,8981831),(9192431,9197831),(8110811,8115671),
  (8501771,8506631),(8401331,8405651),(9072551,9076871),(8203691,8207471),(8563871,8567651),
  (8684291,8688071),(8160491,8163191),(8314391,8317091),(8333291,8335991),(8995871,8998571),
  (7940171,7941791),(8155631,8157251),(8163731,8165351),(8226911,8228531),(8287931,8289551),
  (8317631,8319251),(8336531,8338151),(8424551,8426171),(8589791,8591411),(8594651,8596271),
  (8856551,8858171),(8873831,8875451),(9050951,9052571),(9065531,9067151),(9096851,9098471),
  (9169211,9170831),(6757571,6758651),(8070311,8071391),(8158871,8159951),(8271731,8272811),
  (8286311,8287391),(8312771,8313851),(8331671,8332751),(8339771,8340851),(8406191,8407271),
  (8422931,8424011),(8509871,8510951),(8608691,8609771),(8697251,8698331),(8854931,8856011),
  (8863571,8864651),(8947811,8948891),(8969411,8970491),(8994251,8995331),(9063911,9064991),
  (9070931,9072011),(9095231,9096311),(7927211,7927751),(7947191,7947731),(7987151,7987691),
  (8057351,8057891),(8069231,8069771),(8157791,8158331),(8167511,8168051),(8186951,8187491),
  (8270651,8271191),(8285231,8285771),(8311691,8312231),(8330591,8331131),(8338691,8339231),
  (8362451,8362991),(8378651,8379191),(8427791,8428331),(8500691,8501231),(8508791,8509331),
  (8607611,8608151),(8640011,8640551),(8772851,8773391),(8779331,8779871),(8862491,8863031),
  (8878151,8878691),(8946731,8947271),(8968331,8968871),(8993171,8993711),(9062831,9063371),
  (9094151,9094691)]

def Valid14_23 : Prop := Band 14 5443200000 840 412 1080000 bands14_23

def bands14_24 : List (ℕ × ℕ) := [
  (1812397,12096697)]

def Valid14_24 : Prop := Band 14 5443200000 840 31 1080000 bands14_24

def bands14_25 : List (ℕ × ℕ) := [
  (2603449,10097569),(10105129,10203409),(10257409,10278469),(10213669,10228789),(10332469,10347589)]

def Valid14_25 : Prop := Band 14 5443200000 840 289 1080000 bands14_25

def bands14_26 : List (ℕ × ℕ) := [
  (3040951,9905971),(9907051,9995071),(10047451,10109551),(9996151,10043671),(10110091,10144111),
  (10167331,10181911),(10153291,10164631),(10186231,10197571),(10198651,10209991),(10267771,10279111)]

def Valid14_26 : Prop := Band 14 5443200000 840 169 1080000 bands14_26

def bands14_27 : List (ℕ × ℕ) := [
  (2268145,9849745),(1978705,2267605)]

def Valid14_27 : Prop := Band 14 5443200000 840 58 1080000 bands14_27

def bands14_28 : List (ℕ × ℕ) := [
  (2285129,11927369),(11966789,11992169)]

def Valid14_28 : Prop := Band 14 5443200000 840 49 1080000 bands14_28

def bands14_29 : List (ℕ × ℕ) := [
  (3217731,10547151)]

def Valid14_29 : Prop := Band 14 5443200000 840 337 1080000 bands14_29

def bands14_30 : List (ℕ × ℕ) := [
  (2694878,11146078)]

def Valid14_30 : Prop := Band 14 5443200000 840 178 1080000 bands14_30

def bands14_31 : List (ℕ × ℕ) := [
  (1591225,12185485)]

def Valid14_31 : Prop := Band 14 5443200000 840 385 1080000 bands14_31

def bands14_32 : List (ℕ × ℕ) := [
  (3029669,11416869)]

def Valid14_32 : Prop := Band 14 5443200000 840 193 1080000 bands14_32

def bands14_33 : List (ℕ × ℕ) := [
  (7550913,11647893)]

def Valid14_33 : Prop := Band 14 5443200000 840 394 1080000 bands14_33

def bands14_34 : List (ℕ × ℕ) := [
  (2394145,11896525)]

def Valid14_34 : Prop := Band 14 5443200000 840 154 1080000 bands14_34

def bands14_36 : List (ℕ × ℕ) := [
  (2829635,12438935)]

def Valid14_36 : Prop := Band 14 5443200000 840 73 1080000 bands14_36

def bands14_37 : List (ℕ × ℕ) := [
  (5093263,5186683),(5188303,5236363),(5029543,5059783),(5061403,5089483),(4947463,4967443),
  (4967983,4984183),(4775743,4790323),(4898863,4912903),(4995523,5006863),(4984723,4991203),
  (4740103,4744963),(4735783,4739563),(5007943,5011723),(4760623,4763323),(4764943,4767643),
  (5026303,5029003),(4747123,4749283),(4991743,4993903),(5021983,5024143),(4369663,4371283),
  (4408543,4410163),(4425823,4427443),(4448503,4450123),(4467943,4469563),(4514383,4516003),
  (4546243,4547863),(4553263,4554883),(4579183,4580803),(4581343,4582963),(4585123,4586743),
  (4598083,4599703),(4605103,4606723),(4632103,4633723),(4652623,4654243),(4664503,4666123),
  (4672063,4673683),(4692043,4693663),(4708783,4710403),(4716343,4717963),(5013343,5014963),
  (5017663,5019283),(5091103,5092723),(4557043,4558123),(4583503,4584583),(4608883,4609963),
  (4373983,4374523),(4412863,4413403),(4430143,4430683),(4452823,4453363),(4472263,4472803),
  (4518703,4519243),(4550563,4551103),(4587823,4588363),(4602403,4602943),(4636423,4636963),
  (4656943,4657483),(4668823,4669363),(4676383,4676923),(4696363,4696903),(4713103,4713643),
  (4720663,4721203),(4745503,4746043),(4751983,4752523),(4768183,4768723),(5020363,5020903),
  (5090023,5090563)]

def Valid14_37 : Prop := Band 14 5443200000 840 343 1080000 bands14_37

def bands14_38 : List (ℕ × ℕ) := [
  (3907652,11847812),(3877952,3907112),(3820712,3846092),(3853652,3877412),(3809912,3820172),
  (3846632,3853112),(3782372,3785612),(3746192,3748892),(3776972,3779672),(3802892,3805592),
  (3741872,3744032),(3753752,3755912),(3739712,3741332),(3751052,3752672),(3768332,3769952),
  (3780212,3781832),(3786152,3787772),(3800192,3801812),(3749432,3750512),(3770492,3771572),
  (3775352,3776432),(3808292,3809372),(3702452,3702992),(3705152,3705692),(3731612,3732152),
  (3734312,3734852),(3735932,3736472),(3737012,3737552),(3744572,3745112),(3757532,3758072),
  (3758612,3759152),(3760772,3761312),(3762932,3763472),(3764012,3764552),(3765632,3766172),
  (3766712,3767252),(3772112,3772652),(3773732,3774272),(3806672,3807212)]

def Valid14_38 : Prop := Band 14 5443200000 840 175 1080000 bands14_38

def bands14_40 : List (ℕ × ℕ) := [
  (6122418,9429938)]

def Valid14_40 : Prop := Band 14 5443200000 840 124 1080000 bands14_40

def bands14_42 : List (ℕ × ℕ) := [
  (3763659,9359139)]

def Valid14_42 : Prop := Band 14 5443200000 840 129 1080000 bands14_42

def bands14_44 : List (ℕ × ℕ) := [
  (2465824,12411004)]

def Valid14_44 : Prop := Band 14 5443200000 840 271 1080000 bands14_44

def bands14_45 : List (ℕ × ℕ) := [
  (7977391,9139471),(6891991,7975231),(9141091,9734011),(6297451,6575551),(5746111,5997211),
  (6091171,6296371),(6577171,6749971),(6751051,6890371),(6000451,6087391),(5706691,5745031),
  (3079591,3086611),(3108751,3115771),(3558571,3565591),(3646051,3653071),(3762691,3769711),
  (3879331,3886351),(3905251,3912271),(3940351,3947371)]

def Valid14_45 : Prop := Band 14 5443200000 840 9 1080000 bands14_45

def bands14_46 : List (ℕ × ℕ) := [
  (3047151,10835841)]

def Valid14_46 : Prop := Band 14 5443200000 840 401 1080000 bands14_46

def bands14_47 : List (ℕ × ℕ) := [
  (3440082,11977842)]

def Valid14_47 : Prop := Band 14 5443200000 840 66 1080000 bands14_47

def bands14_48 : List (ℕ × ℕ) := [
  (3440082,11977842)]

def Valid14_48 : Prop := Band 14 5443200000 840 306 1080000 bands14_48

def bands14_50 : List (ℕ × ℕ) := [
  (6265044,11769300)]

def Valid14_50 : Prop := Band 14 5443200000 840 41 1080000 bands14_50

def bands14_51 : List (ℕ × ℕ) := [
  (3734314,12527134)]

def Valid14_51 : Prop := Band 14 5443200000 840 391 1080000 bands14_51

def bands14_52 : List (ℕ × ℕ) := [
  (4376597,12570017)]

def Valid14_52 : Prop := Band 14 5443200000 840 100 1080000 bands14_52

def bands14_56 : List (ℕ × ℕ) := [
  (2955408,8490948)]

def Valid14_56 : Prop := Band 14 5443200000 840 409 1080000 bands14_56

def bands14_57 : List (ℕ × ℕ) := [
  (3751653,11945073)]

def Valid14_57 : Prop := Band 14 5443200000 840 313 1080000 bands14_57

def bands14_58 : List (ℕ × ℕ) := [
  (2423699,9790379)]

def Valid14_58 : Prop := Band 14 5443200000 840 256 1080000 bands14_58

def bands14_59 : List (ℕ × ℕ) := [
  (1975369,10752529),(1887889,1973749)]

def Valid14_59 : Prop := Band 14 5443200000 840 16 1080000 bands14_59

def bands14_60 : List (ℕ × ℕ) := [
  (4501046,12648566)]

def Valid14_60 : Prop := Band 14 5443200000 840 91 1080000 bands14_60

def bands14_61 : List (ℕ × ℕ) := [
  (2315897,11482937)]

def Valid14_61 : Prop := Band 14 5443200000 840 136 1080000 bands14_61

def bands14_62 : List (ℕ × ℕ) := [
  (2485484,11639024)]

def Valid14_62 : Prop := Band 14 5443200000 840 376 1080000 bands14_62

def bands14_63 : List (ℕ × ℕ) := [
  (2926903,11377903)]

def Valid14_63 : Prop := Band 14 5443200000 840 161 1080000 bands14_63

def bands14_64 : List (ℕ × ℕ) := [
  (3064512,9078528)]

def Valid14_64 : Prop := Band 14 5443200000 840 88 1080000 bands14_64

def bands14_65 : List (ℕ × ℕ) := [
  (7030077,10328829)]

def Valid14_65 : Prop := Band 14 5443200000 840 403 1080000 bands14_65

def bands14_66 : List (ℕ × ℕ) := [
  (4281262,11700862)]

def Valid14_66 : Prop := Band 14 5443200000 840 259 1080000 bands14_66

def bands14_67 : List (ℕ × ℕ) := [
  (3444430,10337854),(11323678,11335774),(11456734,11464942),(11315038,11322814),(11267518,11274862),
  (11440750,11446366),(11275294,11279614),(11356078,11358670),(11255422,11257582),(11281774,11283934),
  (11287822,11289982),(11561278,11563438),(11252830,11254558),(11350894,11352622),(11224318,11225614),
  (11265790,11267086),(11297758,11299054),(11399710,11401006),(11229934,11230798),(11285230,11286094),
  (11286526,11287390),(11296462,11297326),(11302942,11303806),(11338366,11339230),(11349598,11350462),
  (11447230,11448094),(11502526,11503390),(11503822,11504686),(11507710,11508574),(11780302,11781166),
  (11226046,11226478),(11234686,11235118),(11240734,11241166),(11280046,11280478),(11291710,11292142),
  (11301646,11302078),(11304670,11305102),(11305534,11305966),(11306830,11307262),(11312014,11312446),
  (11344414,11344846),(11353054,11353486),(11355214,11355646),(11360398,11360830),(11374654,11375086),
  (11375950,11376382),(11396254,11396686),(11401438,11401870),(11407054,11407486),(11409646,11410078),
  (11410942,11411374),(11438158,11438590),(11467966,11468398),(11470558,11470990),(11471854,11472286),
  (11481790,11482222),(11483086,11483518),(11499934,11500366),(11501230,11501662),(11540542,11540974),
  (11541838,11542270),(11546590,11547022),(11558686,11559118),(11559982,11560414),(11567758,11568190),
  (11672302,11672734),(11675326,11675758),(11698654,11699086),(11704702,11705134),(11786350,11786782),
  (11807518,11807950)]

def Valid14_67 : Prop := Band 14 5443200000 840 139 1080000 bands14_67

def bands14_68 : List (ℕ × ℕ) := [
  (3682108,9177580),(9178012,9488620),(9495964,9661420),(9843292,9962092),(9661852,9727084),
  (9763804,9814348),(9727516,9754300),(9489052,9495532)]

def Valid14_68 : Prop := Band 14 5443200000 840 19 1080000 bands14_68

def bands14_69 : List (ℕ × ℕ) := [
  (3720102,9569814)]

def Valid14_69 : Prop := Band 14 5443200000 840 283 1080000 bands14_69

def bands14_72 : List (ℕ × ℕ) := [
  (3399221,9709013),(3336581,3398357),(3156005,3185813),(3187109,3216053),(3128789,3146933)]

def Valid14_72 : Prop := Band 14 5443200000 840 208 1080000 bands14_72

def bands14_74 : List (ℕ × ℕ) := [
  (5311269,11462085),(5217957,5304789)]

def Valid14_74 : Prop := Band 14 5443200000 840 331 1080000 bands14_74

def bands14_75 : List (ℕ × ℕ) := [
  (8504600,8569616),(7057238,7079540),(6428246,6449414),(6785078,6805868),(7190672,7209950),
  (6652778,6671678),(6757862,6775628),(6923048,6940058),(6984662,7000916),(6038528,6052136),
  (5704754,5717228),(6244538,6256256),(6308798,6320516),(6810026,6821744),(5516888,5528228),
  (5583416,5594756),(5721008,5732348),(5913788,5925128),(6478520,6489860),(6537488,6548828),
  (6966140,6977480),(7018304,7029644),(7152116,7163456),(6453194,6463778),(6853496,6864080),
  (6346598,6356048),(6515186,6523880),(4437698,4444880),(4475498,4482680),(4494398,4501580),
  (4662230,4669412),(4770338,4777520),(4968410,4975592),(5217890,5225072),(5298782,5305964),
  (5313146,5320328),(5335070,5342252),(5394038,5401220),(5455274,5462456),(5620838,5628020),
  (5745578,5752760),(5779598,5786780),(5795474,5802656),(5966330,5973512),(6153818,6161000),
  (6209006,6216188),(6224504,6231686),(6233954,6241136),(6265706,6272888),(6333746,6340928),
  (6356804,6363986),(6365498,6372680),(6560546,6567728),(6603260,6610442),(6683018,6690200),
  (6732914,6740096),(6743498,6750680),(6902258,6909440),(6952154,6959336),(7002050,7009232),
  (7036448,7043630),(7098062,7105244),(7106378,7113560)]

def Valid14_75 : Prop := Band 14 5443200000 840 328 1080000 bands14_75

def bands14_76 : List (ℕ × ℕ) := [
  (3396457,9622873)]

def Valid14_76 : Prop := Band 14 5443200000 840 163 1080000 bands14_76

def bands14_77 : List (ℕ × ℕ) := [
  (7005771,7020747),(7325259,7337547)]

def Valid14_77 : Prop := Band 14 5443200000 840 21 1080000 bands14_77

def bands14_78 : List (ℕ × ℕ) := [
  (6430119,11974839),(12091479,12139863),(12056487,12089319),(11977431,11995575),(11999895,12010263),
  (12013287,12019335),(12026679,12032727),(12037479,12043527),(12089751,12091047),(11976567,11976999),
  (12012423,12012855),(12019767,12020199),(12033159,12033591),(12043959,12044391)]

def Valid14_78 : Prop := Band 14 5443200000 840 181 1080000 bands14_78

def bands14_79 : List (ℕ × ℕ) := [
  (6340371,10294899)]

def Valid14_79 : Prop := Band 14 5443200000 840 301 1080000 bands14_79

def bands14_80 : List (ℕ × ℕ) := [
  (1759065,7157220)]

def Valid14_80 : Prop := Band 14 5443200000 840 142 1080000 bands14_80

def bands14_81 : List (ℕ × ℕ) := [
  (6106592,11837792)]

def Valid14_81 : Prop := Band 14 5443200000 840 61 1080000 bands14_81

def bands14_82 : List (ℕ × ℕ) := [
  (5382356,10920812)]

def Valid14_82 : Prop := Band 14 5443200000 840 37 1080000 bands14_82

def bands14_83 : List (ℕ × ℕ) := [
  (2561532,7731708),(2540796,2561100),(2491980,2507964),(2452668,2468220),(2524812,2537772),
  (2415948,2427612),(2441868,2451804),(2516172,2524380),(2436684,2441436),(2474700,2478588),
  (2508396,2512284),(2429772,2433228),(2484204,2486796),(2488524,2491116),(2433660,2435820),
  (2479020,2481180),(2538204,2540364),(2336460,2338188),(2513148,2514876),(2313132,2314428),
  (2325660,2326956),(2369292,2370588),(2428044,2429340),(2469516,2470812),(2471244,2472540),
  (2481612,2482908),(2256540,2257404),(2277708,2278572),(2300604,2301468),(2314860,2315724),
  (2316588,2317452),(2327820,2328684),(2371020,2371884),(2306652,2307084),(2331708,2332140)]

def Valid14_83 : Prop := Band 14 5443200000 840 190 1080000 bands14_83

def bands14_84 : List (ℕ × ℕ) := [
  (1963891,7566796)]

def Valid14_84 : Prop := Band 14 5443200000 840 214 1080000 bands14_84

def bands14_85 : List (ℕ × ℕ) := [
  (2060550,2122290),(2192850,2238525),(2300580,2339640)]

def Valid14_85 : Prop := Band 14 5443200000 840 209 1080000 bands14_85

def bands14_86 : List (ℕ × ℕ) := [
  (5519173,10913233)]

def Valid14_86 : Prop := Band 14 5443200000 840 277 1080000 bands14_86

def bands14_87 : List (ℕ × ℕ) := [
  (7535546,7553906),(6689636,6706916),(6870806,6882686),(6621326,6631046),(9187406,9197126),
  (6644546,6653996),(6325136,6334046),(6277886,6286526),(6392636,6401276),(6520616,6529256),
  (6574886,6583526),(6669116,6677756),(6779546,6788186),(6827066,6835706),(6918326,6926966),
  (6941546,6950186),(7167806,7176446),(7201286,7209926),(9016226,9024866),(9031076,9039716),
  (9120176,9128816),(9164726,9173366),(9234926,9243566),(9244916,9253556),(9268676,9277316),
  (9393416,9402056),(9417176,9425816)]

def Valid14_87 : Prop := Band 14 5443200000 840 354 1080000 bands14_87

def bands14_88 : List (ℕ × ℕ) := [
  (8351158,8429188),(8431348,8488588),(7816558,7864888),(7604068,7649158),(7316518,7359988),
  (7867048,7906468),(7212568,7248208),(7509568,7545208),(8103568,8137588),(7362148,7392118),
  (7411288,7441258),(7568968,7597588),(7480948,7505518),(7659148,7683718),(8074948,8099518),
  (7757158,7781188),(8252068,8272858),(7262788,7282768),(7703698,7723408),(8054158,8072788),
  (8321458,8340088),(7926448,7944538),(7970998,7989088),(7732318,7748518),(8192668,8208868),
  (7782268,7797658),(7465018,7478788),(8177818,8191588),(8002588,8015818),(7200688,7211488),
  (7302748,7313548),(7445308,7456108),(7555198,7565998),(7913488,7924288),(7990168,8000968),
  (8029318,8040118),(8138668,8149468)]

def Valid14_88 : Prop := Band 14 5443200000 840 353 1080000 bands14_88

def bands14_89 : List (ℕ × ℕ) := [
  (7505096,7564856),(7188656,7237256),(7313216,7339496),(7286216,7310336),(5049176,5068616),
  (4986896,5002736),(7631456,7647296),(7439216,7452176),(5026496,5038376),(5072216,5084096),
  (7597976,7608776),(7767896,7775816),(4810856,4817696),(4747496,4753976),(4959176,4964216),
  (4954136,4958816),(4947296,4951616),(5017496,5021816),(4925696,4928936),(4929296,4932536),
  (5022176,5025416),(4941176,4943336),(4945136,4946936),(5005616,5007056),(5012456,5013896),
  (7594376,7595816),(4605656,4606736),(4617536,4618616),(4646696,4647776),(4699616,4700696),
  (4719416,4720496),(4762976,4764056),(4915616,4916696),(4920656,4921736),(4964576,4965656),
  (4978976,4980056),(5011016,5012096),(5068976,5070056),(4746416,4747136),(5007776,5008496),
  (5071136,5071856),(7596896,7597616),(7629296,7630016),(4604576,4604936),(4608176,4608536),
  (4616456,4616816),(4620056,4620416),(4645616,4645976),(4649216,4649576),(4698536,4698896),
  (4702136,4702496),(4718336,4718696),(4765496,4765856),(4919576,4919936),(4940096,4940456),
  (4981496,4981856),(5004536,5004896),(5009936,5010296),(5016416,5016776),(5039816,5040176),
  (5048096,5048456),(7311776,7312136),(7452896,7453256)]

def Valid14_89 : Prop := Band 14 5443200000 840 233 1080000 bands14_89

def bands14_90 : List (ℕ × ℕ) := [
  (6693737,8031317),(6552797,6674567),(6244997,6338417),(6372977,6444527),(6447497,6514187),
  (6167237,6214487),(6338957,6367577),(6526877,6549017),(6219887,6231497),(9344057,9355667),
  (6677537,6688337),(6232847,6242837),(6155897,6164267),(9358637,9367007),(9468797,9477167),
  (9483377,9491747)]

def Valid14_90 : Prop := Band 14 5443200000 840 234 1080000 bands14_90

def bands14_91 : List (ℕ × ℕ) := [
  (5596786,5789566),(5791726,5965066),(5357026,5447746),(5495806,5568436),(5218786,5249566),
  (5286826,5314906),(5465026,5492026),(5155606,5180986),(5569246,5594626),(4996306,5020606),
  (8966116,8989876),(5125906,5148316),(5334886,5356216),(5091076,5109706),(4947706,4963366),
  (4854286,4869406),(5270086,5284666),(4888306,4901806),(5021956,5035456),(5257126,5269546),
  (5316526,5328676),(9082756,9094906),(5185306,5197186),(5053276,5064616),(5448286,5459626),
  (5112406,5122936),(9276616,9286876),(5204476,5214466),(5078926,5088646),(4921786,4930966),
  (4981726,4990366),(4805146,4812706),(5042746,5049766),(4542436,4548376),(4646386,4652326),
  (4676086,4682026),(4685266,4691206),(4717666,4723606),(4746826,4752766),(4774366,4780306),
  (4814056,4819996),(4835926,4841866),(4913686,4919626),(4936906,4942846),(4966606,4972546),
  (5070826,5076766),(9115426,9121366),(9263926,9269866),(9331966,9337906),(9368416,9374356),
  (9397576,9403516)]

def Valid14_91 : Prop := Band 14 5443200000 840 114 1080000 bands14_91

def bands14_92 : List (ℕ × ℕ) := [
  (7042616,9574784),(7006976,7036568)]

def Valid14_92 : Prop := Band 14 5443200000 840 113 1080000 bands14_92

def bands14_93 : List (ℕ × ℕ) := [
  (5827168,8091253)]

def Valid14_93 : Prop := Band 14 5443200000 840 235 1080000 bands14_93

def bands14_94 : List (ℕ × ℕ) := [
  (6098561,8243306),(8245466,8277461),(6042131,6069401),(6074126,6097751),(8303786,8311481),
  (8284076,8290961)]

def Valid14_94 : Prop := Band 14 5443200000 840 352 1080000 bands14_94

def bands14_95 : List (ℕ × ℕ) := [
  (6154638,7889166),(7889422,7984398),(7988878,8011022),(8037390,8045838),(8025614,8029710),
  (8030990,8034702),(8020238,8022414),(8017934,8018574),(8018702,8018830),(8019214,8019342),
  (8019982,8020110)]

def Valid14_95 : Prop := Band 14 5443200000 840 115 1080000 bands14_95

def bands14_96 : List (ℕ × ℕ) := [
  (6459799,7892375),(6288023,6459287),(6126615,6179735),(6037143,6087447),(6228887,6274711),
  (7893399,7937687),(5952407,5982615),(7952279,7980695),(8006167,8033303),(6099863,6126487),
  (5915927,5932183),(6190487,6204823),(7938455,7952151),(5996567,6009623),(6024215,6037015),
  (5881111,5893655),(5941911,5951895),(7990679,8000407),(7980951,7989911),(5897623,5905175),
  (8034071,8039319),(5798935,5803415),(5909655,5914135),(5774359,5777815),(5866519,5869975),
  (5988119,5991575),(6091799,6095255),(8000919,8004375),(8082071,8085527),(6088599,6091287),
  (5805207,5807511),(6010903,6013207),(6181527,6183831),(8041239,8043415),(5994391,5996055),
  (5872791,5874071),(5984407,5985687),(8088343,8089623),(5803543,5803927),(5870103,5870487),
  (5914263,5914647),(5991703,5992087),(6179863,6180247),(7937815,7938199),(7990039,7990423),
  (8004503,8004887),(8033431,8033815),(8039447,8039831),(8085655,8086039),(5880343,5880599),
  (5941143,5941399),(6189719,6189975),(7892631,7892887),(8081303,8081559),(5880855,5880983),
  (5941655,5941783),(5996311,5996439),(6190231,6190359),(7893143,7893271),(8000663,8000791),
  (8081815,8081943)]

def Valid14_96 : Prop := Band 14 5443200000 840 355 1080000 bands14_96

def bands14_97 : List (ℕ × ℕ) := [
  (6159962,8304977),(8318882,8335487),(8351552,8363027),(8363432,8370317)]

def Valid14_97 : Prop := Band 14 5443200000 840 232 1080000 bands14_97

def bands14_98 : List (ℕ × ℕ) := [
  (11624475,13302255),(11545743,11607411),(11609895,11621991),(13351395,13363491),(11507835,11517015)]

def Valid14_98 : Prop := Band 14 5443200000 840 2 1080000 bands14_98

def bands14_99 : List (ℕ × ℕ) := [
  (1332922,2077114),(2081338,2100442),(2104666,2119834),(2151322,2166490),(2130682,2143162),
  (2171866,2182810),(2195194,2206138),(2220634,2229466),(2188666,2194330),(2235322,2240986),
  (2253466,2258554),(2144314,2146234),(2119930,2120218),(2143258,2143546),(2166586,2166874),
  (2077306,2077498),(2100634,2100826),(2120602,2120698),(2143930,2144026),(2167258,2167354),
  (2206330,2206426)]

def Valid14_99 : Prop := Band 14 5443200000 840 345 1080000 bands14_99

def bands14_100 : List (ℕ × ℕ) := [
  (11806482,13349667),(13350927,13363947),(13368042,13370352),(13376337,13378647),(13365732,13366677),
  (13366782,13367727),(13378752,13379592),(13349772,13350507),(13374342,13374867),(13375707,13376232),
  (13380117,13380642),(13370772,13371192),(13371612,13372032),(13364367,13364682),(13372137,13372452),
  (13379697,13380012),(13350612,13350822),(13364052,13364262),(13370457,13370667),(13371297,13371507),
  (13372557,13372767),(13373397,13373607),(13375077,13375287),(13364787,13364892),(13364997,13365102),
  (13365207,13365312),(13365522,13365627),(13373082,13373187),(13373922,13374027),(13375392,13375497),
  (13382952,13383057)]

def Valid14_100 : Prop := Band 14 5443200000 840 137 1080000 bands14_100

def bands14_101 : List (ℕ × ℕ) := [
  (9386628,10667292),(10708656,10720104),(9374316,9384684),(10703472,10706712),(9358764,9360708),
  (9370428,9372372),(9354120,9354768),(9354876,9355524),(9358008,9358656),(9369672,9370320),
  (9373560,9374208),(9385872,9386520),(9336624,9337056),(9337380,9337596),(9338676,9338892),
  (9372696,9372912),(9373020,9373236),(9385008,9385224),(9385332,9385548),(9328308,9328416),
  (9335112,9335220),(9335868,9335976),(9336084,9336192),(9337164,9337272),(9337812,9337920),
  (9338028,9338136),(9338244,9338352),(9338460,9338568),(9339108,9339216),(9339324,9339432),
  (9342888,9342996),(9343536,9343644),(9343860,9343968),(9344076,9344184),(9344724,9344832),
  (9345048,9345156),(9345264,9345372),(9345912,9346020),(9346452,9346560),(9346776,9346884),
  (9347856,9347964),(9348180,9348288),(9348720,9348828),(9349368,9349476),(9372480,9372588),
  (9373344,9373452),(9384792,9384900),(9385656,9385764)]

def Valid14_101 : Prop := Band 14 5443200000 840 326 1080000 bands14_101

def bands14_102 : List (ℕ × ℕ) := [
  (4399821,18966051)]

def Valid14_102 : Prop := Band 14 5443200000 840 121 1620000 bands14_102

def bands14_103 : List (ℕ × ℕ) := [
  (4399566,18964851)]

def Valid14_103 : Prop := Band 14 5443200000 840 226 1620000 bands14_103

def bands14_104 : List (ℕ × ℕ) := [
  (4048023,18375735)]

def Valid14_104 : Prop := Band 14 5443200000 840 25 1620000 bands14_104

def bands14_105 : List (ℕ × ℕ) := [
  (3862592,18478880)]

def Valid14_105 : Prop := Band 14 5443200000 840 241 1620000 bands14_105

def bands14_106 : List (ℕ × ℕ) := [
  (3830625,18456417)]

def Valid14_106 : Prop := Band 14 5443200000 840 346 1620000 bands14_106

def bands14_107 : List (ℕ × ℕ) := [
  (3181328,17606888)]

def Valid14_107 : Prop := Band 14 5443200000 840 217 1620000 bands14_107

def bands14_108 : List (ℕ × ℕ) := [
  (882863,9837683)]

def Valid14_108 : Prop := Band 14 5443200000 840 97 1620000 bands14_108

def bands14_110 : List (ℕ × ℕ) := [
  (3974286,15378222)]

def Valid14_110 : Prop := Band 14 5443200000 840 172 1620000 bands14_110

def bands14_111 : List (ℕ × ℕ) := [
  (3223261,14416381)]

def Valid14_111 : Prop := Band 14 5443200000 840 76 1620000 bands14_111

def bands14_112 : List (ℕ × ℕ) := [
  (2996071,15714151)]

def Valid14_112 : Prop := Band 14 5443200000 840 196 1620000 bands14_112

def bands14_113 : List (ℕ × ℕ) := [
  (2722963,15757267)]

def Valid14_113 : Prop := Band 14 5443200000 840 316 1620000 bands14_113

def bands14_114 : List (ℕ × ℕ) := [
  (6356368,16625872)]

def Valid14_114 : Prop := Band 14 5443200000 840 7 1620000 bands14_114

def bands14_115 : List (ℕ × ℕ) := [
  (7677913,19143193)]

def Valid14_115 : Prop := Band 14 5443200000 840 31 1620000 bands14_115

def bands14_116 : List (ℕ × ℕ) := [
  (6361582,19649902)]

def Valid14_116 : Prop := Band 14 5443200000 840 49 1620000 bands14_116

def bands14_117 : List (ℕ × ℕ) := [
  (10443828,17507703)]

def Valid14_117 : Prop := Band 14 5443200000 840 394 1620000 bands14_117

def bands14_118 : List (ℕ × ℕ) := [
  (7868273,18654833),(7044593,7867313),(6759473,7043633),(6605873,6742193),(6743153,6758513)]

def Valid14_118 : Prop := Band 14 5443200000 840 154 1620000 bands14_118

def bands14_119 : List (ℕ × ℕ) := [
  (7193185,19152865)]

def Valid14_119 : Prop := Band 14 5443200000 840 73 1620000 bands14_119

def bands14_120 : List (ℕ × ℕ) := [
  (4806299,15632219)]

def Valid14_120 : Prop := Band 14 5443200000 840 321 1620000 bands14_120

def bands14_121 : List (ℕ × ℕ) := [
  (5450136,17054520)]

def Valid14_121 : Prop := Band 14 5443200000 840 266 1620000 bands14_121

def bands14_122 : List (ℕ × ℕ) := [
  (3466228,18707188)]

def Valid14_122 : Prop := Band 14 5443200000 840 271 1620000 bands14_122

def bands14_123 : List (ℕ × ℕ) := [
  (7733599,18409399)]

def Valid14_123 : Prop := Band 14 5443200000 840 146 1620000 bands14_123

def bands14_125 : List (ℕ × ℕ) := [
  (10092651,11029611),(9631083,10091883),(11142507,11552619)]

def Valid14_125 : Prop := Band 14 5443200000 840 306 1620000 bands14_125

def bands14_126 : List (ℕ × ℕ) := [
  (9496168,16268200)]

def Valid14_126 : Prop := Band 14 5443200000 840 402 1620000 bands14_126

def bands14_127 : List (ℕ × ℕ) := [
  (10082484,18318564)]

def Valid14_127 : Prop := Band 14 5443200000 840 41 1620000 bands14_127

def bands14_128 : List (ℕ × ℕ) := [
  (5283741,17271741)]

def Valid14_128 : Prop := Band 14 5443200000 840 391 1620000 bands14_128

def bands14_129 : List (ℕ × ℕ) := [
  (11276136,11734920),(12516840,12785544)]

def Valid14_129 : Prop := Band 14 5443200000 840 305 1620000 bands14_129

def bands14_130 : List (ℕ × ℕ) := [
  (2637801,17156025)]

def Valid14_130 : Prop := Band 14 5443200000 840 313 1620000 bands14_130

def bands14_131 : List (ℕ × ℕ) := [
  (3712279,16609207)]

def Valid14_131 : Prop := Band 14 5443200000 840 376 1620000 bands14_131

def bands14_134 : List (ℕ × ℕ) := [
  (6988974,17204046),(17209230,17349198)]

def Valid14_134 : Prop := Band 14 5443200000 840 281 1620000 bands14_134

def bands14_135 : List (ℕ × ℕ) := [
  (6884937,17546049)]

def Valid14_135 : Prop := Band 14 5443200000 840 331 1620000 bands14_135

def bands14_136 : List (ℕ × ℕ) := [
  (5598923,13504523)]

def Valid14_136 : Prop := Band 14 5443200000 840 262 1620000 bands14_136

def bands14_137 : List (ℕ × ℕ) := [
  (4293497,13551257)]

def Valid14_137 : Prop := Band 14 5443200000 840 70 1620000 bands14_137

def bands14_138 : List (ℕ × ℕ) := [
  (5766493,16495753)]

def Valid14_138 : Prop := Band 14 5443200000 840 277 1620000 bands14_138

def bands14_142 : List (ℕ × ℕ) := [
  (13464527,13626527),(12584867,12714467),(13333307,13446707),(12907247,13012547),(12419627,12523307),
  (12823007,12905627),(13786907,13859807),(14012087,14081747),(12212267,12275447),(14264807,14321507),
  (12366167,12418007),(14162747,14214587),(13155107,13198847),(14219447,14263187),(13963487,14005607),
  (12307847,12348347),(13114607,13153487),(13200467,13239347),(13863047,13901927),(14362007,14400887),
  (14125487,14161127),(13675127,13709147),(12719327,12751727),(13080587,13112987),(13739927,13772327),
  (13931087,13961867),(12554087,12583247),(13038467,13067627),(12524927,12552467),(14436527,14464067),
  (12793847,12819767),(14499707,14525627),(14336087,14360387),(14084987,14107667),(14405747,14428427),
  (13629767,13650827),(12753347,12772787),(12285167,12302987),(13714007,13731827),(12774407,12790607),
  (13283087,13299287),(13300907,13317107),(14527247,14543447),(13245827,13260407),(13449947,13462907),
  (13660547,13673507),(13914887,13927847),(13320347,13331687),(13775567,13785287),(14475407,14485127),
  (14486747,14496467),(12349967,12358067),(13017407,13025507),(13070867,13078967),(13263647,13271747),
  (14115767,14123867),(14323127,14331227)]

def Valid14_142 : Prop := Band 14 5443200000 840 234 1620000 bands14_142

def bands14_143 : List (ℕ × ℕ) := [
  (6712156,6722956),(6823936,6833116),(6853636,6862276),(6806656,6814756),(6925456,6933556),
  (6876316,6883876),(6698116,6703516),(6749956,6755356),(6765616,6771016),(6788836,6794236),
  (6836356,6841756),(6887116,6892516),(6895756,6901156),(6916276,6921676)]

def Valid14_143 : Prop := Band 14 5443200000 840 114 1620000 bands14_143

def bands14_144 : List (ℕ × ℕ) := [
  (8417377,8417797),(8483317,8483737)]

def Valid14_144 : Prop := Band 14 5443200000 840 113 1620000 bands14_144

def bands14_145 : List (ℕ × ℕ) := [
  (7817759,12771071)]

def Valid14_145 : Prop := Band 14 5443200000 840 352 1620000 bands14_145

def bands14_146 : List (ℕ × ℕ) := [
  (6635013,14332983)]

def Valid14_146 : Prop := Band 14 5443200000 840 115 1620000 bands14_146

def bands14_147 : List (ℕ × ℕ) := [
  (6882598,14347342)]

def Valid14_147 : Prop := Band 14 5443200000 840 355 1620000 bands14_147

def bands14_148 : List (ℕ × ℕ) := [
  (6999247,14456647)]

def Valid14_148 : Prop := Band 14 5443200000 840 232 1620000 bands14_148

def bands14_149 : List (ℕ × ℕ) := [
  (13324644,18833076)]

def Valid14_149 : Prop := Band 14 5443200000 840 2 1620000 bands14_149

def bands14_150 : List (ℕ × ℕ) := [
  (12464928,14610348)]

def Valid14_150 : Prop := Band 14 5443200000 840 111 1620000 bands14_150

def bands14_151 : List (ℕ × ℕ) := [
  (2962216,14578984)]

def Valid14_151 : Prop := Band 14 5443200000 840 106 1296000 bands14_151

def bands14_152 : List (ℕ × ℕ) := [
  (2429441,14138936)]

def Valid14_152 : Prop := Band 14 5443200000 840 202 1296000 bands14_152

def bands14_153 : List (ℕ × ℕ) := [
  (951337,12506797)]

def Valid14_153 : Prop := Band 14 5443200000 840 196 1296000 bands14_153

def bands14_154 : List (ℕ × ℕ) := [
  (5643015,12578343)]

def Valid14_154 : Prop := Band 14 5443200000 840 295 1296000 bands14_154

def bands14_156 : List (ℕ × ℕ) := [
  (4190789,10500869)]

def Valid14_156 : Prop := Band 14 5443200000 840 58 1296000 bands14_156

def bands14_159 : List (ℕ × ℕ) := [
  (5154863,13700687),(14350091,14412839),(13701443,13721855),(13741511,13757387),(13775531,13789139),
  (13758143,13770995),(13727903,13739243)]

def Valid14_159 : Prop := Band 14 5443200000 840 409 1296000 bands14_159

def bands14_160 : List (ℕ × ℕ) := [
  (5207237,9003977)]

def Valid14_160 : Prop := Band 14 5443200000 840 218 1296000 bands14_160

def bands14_162 : List (ℕ × ℕ) := [
  (6756281,10471211)]

def Valid14_162 : Prop := Band 14 5443200000 840 352 1296000 bands14_162

def bands14_164 : List (ℕ × ℕ) := [
  (16745635,16876315),(17337475,17373115),(17225155,17255395),(17264035,17292115),(17299675,17326675)]

def Valid14_164 : Prop := Band 14 5443200000 840 412 2160000 bands14_164

def bands14_165 : List (ℕ × ℕ) := [
  (23325395,23638739),(23643347,23683667),(23180243,23212499),(23687123,23713619),(23778131,23791955),
  (23224019,23232083),(23756243,23758547),(23793107,23795411)]

def Valid14_165 : Prop := Band 14 5443200000 840 409 2160000 bands14_165

def bands14_167 : List (ℕ × ℕ) := [
  (7896778,20019238)]

def Valid14_167 : Prop := Band 14 5443200000 840 235 2160000 bands14_167

def bands14_168 : List (ℕ × ℕ) := [
  (7955879,19888583)]

def Valid14_168 : Prop := Band 14 5443200000 840 232 2160000 bands14_168

def bands14_169 : List (ℕ × ℕ) := [
  (3717260,9399020),(3603500,3629900),(3669740,3692300),(3514220,3533900),(3551660,3571340),
  (3482060,3497420),(3649580,3664940),(3535820,3549740),(3697100,3709580),(3499340,3510860),
  (3579020,3589580),(3591500,3601580),(3631820,3636140),(3573260,3577100),(3711500,3715340),
  (3463820,3466220),(3475340,3477740),(3639500,3641900),(3645260,3647660),(3456140,3458060),
  (3461900,3463340),(3470540,3471500),(3451340,3451820),(3452300,3452780),(3455180,3455660),
  (3460940,3461420),(3467180,3467660),(3469580,3470060),(3472940,3473420),(3474380,3474860),
  (3478220,3478700),(3481100,3481580),(3498380,3498860),(3511820,3512300),(3513260,3513740),
  (3534860,3535340),(3550700,3551180),(3572300,3572780),(3578060,3578540),(3590540,3591020),
  (3602540,3603020),(3630860,3631340),(3637100,3637580),(3638540,3639020),(3642860,3643340),
  (3644300,3644780),(3648620,3649100),(3665900,3666380),(3666860,3667340),(3668780,3669260),
  (3693260,3693740),(3694220,3694700),(3696140,3696620),(3710540,3711020),(3716300,3716780)]

def Valid14_169 : Prop := Band 14 5443200000 840 1 810000 bands14_169

def bands14_170 : List (ℕ × ℕ) := [
  (2068107,8268747),(8269227,8437707)]

def Valid14_170 : Prop := Band 14 5443200000 840 10 810000 bands14_170

def bands14_171 : List (ℕ × ℕ) := [
  (51768787,51872467)]

def Valid14_171 : Prop := Band 14 5443200000 840 412 6480000 bands14_171

def bands14_172 : List (ℕ × ℕ) := [
  (42655669,53522917)]

def Valid14_172 : Prop := Band 14 5443200000 840 832 6480000 bands14_172

def needed14_1 : List (ℕ × ℕ) := [(3736471,10382551)]

def Needed14_1 : Prop := Band 14 5443200000 840 361 1080000 needed14_1

def needed14_2 : List (ℕ × ℕ) := [(1914549,12135669)]

def Needed14_2 : Prop := Band 14 5443200000 840 121 1080000 needed14_2

def needed14_3 : List (ℕ × ℕ) := [(1904470,12125590)]

def Needed14_3 : Prop := Band 14 5443200000 840 226 1080000 needed14_3

def needed14_4 : List (ℕ × ℕ) := [(2039976,12079016)]

def Needed14_4 : Prop := Band 14 5443200000 840 106 1080000 needed14_4

def needed14_5 : List (ℕ × ℕ) := [(3365681,10857101), (3175061,3230681), (3269561,3313841), (3326261,3365141), (3242561,3268481)]

def Needed14_5 : Prop := Band 14 5443200000 840 25 1080000 needed14_5

def needed14_6 : List (ℕ × ℕ) := [(3458562,10822542)]

def Needed14_6 : Prop := Band 14 5443200000 840 130 1080000 needed14_6

def needed14_7 : List (ℕ × ℕ) := [(2419053,9933153)]

def Needed14_7 : Prop := Band 14 5443200000 840 265 1080000 needed14_7

def needed14_8 : List (ℕ × ℕ) := [(2195494,9886174)]

def Needed14_8 : Prop := Band 14 5443200000 840 370 1080000 needed14_8

def needed14_9 : List (ℕ × ℕ) := [(2983161,10397901)]

def Needed14_9 : Prop := Band 14 5443200000 840 322 1080000 needed14_9

def needed14_10 : List (ℕ × ℕ) := [(1947819,12118539)]

def Needed14_10 : Prop := Band 14 5443200000 840 241 1080000 needed14_10

def needed14_11 : List (ℕ × ℕ) := [(1968652,12142732)]

def Needed14_11 : Prop := Band 14 5443200000 840 346 1080000 needed14_11

def needed14_12 : List (ℕ × ℕ) := [(1753568,12216608)]

def Needed14_12 : Prop := Band 14 5443200000 840 217 1080000 needed14_12

def needed14_13 : List (ℕ × ℕ) := [(2092696,9557116)]

def Needed14_13 : Prop := Band 14 5443200000 840 97 1080000 needed14_13

def needed14_14 : List (ℕ × ℕ) := [(2058137,9619757), (9668357,9773657), (9776897,9843317)]

def Needed14_14 : Prop := Band 14 5443200000 840 202 1080000 needed14_14

def needed14_15 : List (ℕ × ℕ) := [(4056061,12420121)]

def Needed14_15 : Prop := Band 14 5443200000 840 82 1080000 needed14_15

def needed14_16 : List (ℕ × ℕ) := [(6391757,12523457)]

def Needed14_16 : Prop := Band 14 5443200000 840 145 1080000 needed14_16

def needed14_17 : List (ℕ × ℕ) := [(6153078,12485658)]

def Needed14_17 : Prop := Band 14 5443200000 840 250 1080000 needed14_17

def needed14_19 : List (ℕ × ℕ) := [(2682334,12672874)]

def Needed14_19 : Prop := Band 14 5443200000 840 76 1080000 needed14_19

def needed14_20 : List (ℕ × ℕ) := [(2166502,10040782)]

def Needed14_20 : Prop := Band 14 5443200000 840 247 1080000 needed14_20

def needed14_21 : List (ℕ × ℕ) := [(4635541,9992981)]

def Needed14_21 : Prop := Band 14 5443200000 840 196 1080000 needed14_21

def needed14_22 : List (ℕ × ℕ) := [(4605096,9961896)]

def Needed14_22 : Prop := Band 14 5443200000 840 316 1080000 needed14_22

def needed14_23 : List (ℕ × ℕ) := [(1229591,5727791)]

def Needed14_23 : Prop := Band 14 5443200000 840 412 1080000 needed14_23

def needed14_24 : List (ℕ × ℕ) := [(1812397,12096697)]

def Needed14_24 : Prop := Band 14 5443200000 840 31 1080000 needed14_24

def needed14_25 : List (ℕ × ℕ) := [(2603449,10097569)]

def Needed14_25 : Prop := Band 14 5443200000 840 289 1080000 needed14_25

def needed14_26 : List (ℕ × ℕ) := [(3040951,9905971)]

def Needed14_26 : Prop := Band 14 5443200000 840 169 1080000 needed14_26

def needed14_27 : List (ℕ × ℕ) := [(2268145,9849745)]

def Needed14_27 : Prop := Band 14 5443200000 840 58 1080000 needed14_27

def needed14_28 : List (ℕ × ℕ) := [(2285129,11927369)]

def Needed14_28 : Prop := Band 14 5443200000 840 49 1080000 needed14_28

def needed14_29 : List (ℕ × ℕ) := [(3217731,10547151)]

def Needed14_29 : Prop := Band 14 5443200000 840 337 1080000 needed14_29

def needed14_30 : List (ℕ × ℕ) := [(2694878,11146078)]

def Needed14_30 : Prop := Band 14 5443200000 840 178 1080000 needed14_30

def needed14_31 : List (ℕ × ℕ) := [(1591225,12185485)]

def Needed14_31 : Prop := Band 14 5443200000 840 385 1080000 needed14_31

def needed14_32 : List (ℕ × ℕ) := [(3029669,11416869)]

def Needed14_32 : Prop := Band 14 5443200000 840 193 1080000 needed14_32

def needed14_33 : List (ℕ × ℕ) := [(7550913,11647893)]

def Needed14_33 : Prop := Band 14 5443200000 840 394 1080000 needed14_33

def needed14_34 : List (ℕ × ℕ) := [(2394145,11896525)]

def Needed14_34 : Prop := Band 14 5443200000 840 154 1080000 needed14_34

def needed14_36 : List (ℕ × ℕ) := [(2829635,12438935)]

def Needed14_36 : Prop := Band 14 5443200000 840 73 1080000 needed14_36

def needed14_38 : List (ℕ × ℕ) := [(3907652,11847812)]

def Needed14_38 : Prop := Band 14 5443200000 840 175 1080000 needed14_38

def needed14_40 : List (ℕ × ℕ) := [(6122418,9429938)]

def Needed14_40 : Prop := Band 14 5443200000 840 124 1080000 needed14_40

def needed14_42 : List (ℕ × ℕ) := [(3763659,9359139)]

def Needed14_42 : Prop := Band 14 5443200000 840 129 1080000 needed14_42

def needed14_44 : List (ℕ × ℕ) := [(2465824,12411004)]

def Needed14_44 : Prop := Band 14 5443200000 840 271 1080000 needed14_44

def needed14_45 : List (ℕ × ℕ) := [(7977391,9139471), (9141091,9734011), (6577171,6749971), (6751051,6890371)]

def Needed14_45 : Prop := Band 14 5443200000 840 9 1080000 needed14_45

def needed14_46 : List (ℕ × ℕ) := [(3047151,10835841)]

def Needed14_46 : Prop := Band 14 5443200000 840 401 1080000 needed14_46

def needed14_47 : List (ℕ × ℕ) := [(3440082,11977842)]

def Needed14_47 : Prop := Band 14 5443200000 840 66 1080000 needed14_47

def needed14_48 : List (ℕ × ℕ) := [(3440082,11977842)]

def Needed14_48 : Prop := Band 14 5443200000 840 306 1080000 needed14_48

def needed14_50 : List (ℕ × ℕ) := [(6265044,11769300)]

def Needed14_50 : Prop := Band 14 5443200000 840 41 1080000 needed14_50

def needed14_51 : List (ℕ × ℕ) := [(3734314,12527134)]

def Needed14_51 : Prop := Band 14 5443200000 840 391 1080000 needed14_51

def needed14_52 : List (ℕ × ℕ) := [(4376597,12570017)]

def Needed14_52 : Prop := Band 14 5443200000 840 100 1080000 needed14_52

def needed14_56 : List (ℕ × ℕ) := [(2955408,8490948)]

def Needed14_56 : Prop := Band 14 5443200000 840 409 1080000 needed14_56

def needed14_57 : List (ℕ × ℕ) := [(3751653,11945073)]

def Needed14_57 : Prop := Band 14 5443200000 840 313 1080000 needed14_57

def needed14_58 : List (ℕ × ℕ) := [(2423699,9790379)]

def Needed14_58 : Prop := Band 14 5443200000 840 256 1080000 needed14_58

def needed14_59 : List (ℕ × ℕ) := [(1975369,10752529)]

def Needed14_59 : Prop := Band 14 5443200000 840 16 1080000 needed14_59

def needed14_60 : List (ℕ × ℕ) := [(4501046,12648566)]

def Needed14_60 : Prop := Band 14 5443200000 840 91 1080000 needed14_60

def needed14_61 : List (ℕ × ℕ) := [(2315897,11482937)]

def Needed14_61 : Prop := Band 14 5443200000 840 136 1080000 needed14_61

def needed14_62 : List (ℕ × ℕ) := [(2485484,11639024)]

def Needed14_62 : Prop := Band 14 5443200000 840 376 1080000 needed14_62

def needed14_63 : List (ℕ × ℕ) := [(2926903,11377903)]

def Needed14_63 : Prop := Band 14 5443200000 840 161 1080000 needed14_63

def needed14_64 : List (ℕ × ℕ) := [(3064512,9078528)]

def Needed14_64 : Prop := Band 14 5443200000 840 88 1080000 needed14_64

def needed14_65 : List (ℕ × ℕ) := [(7030077,10328829)]

def Needed14_65 : Prop := Band 14 5443200000 840 403 1080000 needed14_65

def needed14_66 : List (ℕ × ℕ) := [(4281262,11700862)]

def Needed14_66 : Prop := Band 14 5443200000 840 259 1080000 needed14_66

def needed14_67 : List (ℕ × ℕ) := [(3444430,10337854)]

def Needed14_67 : Prop := Band 14 5443200000 840 139 1080000 needed14_67

def needed14_68 : List (ℕ × ℕ) := [(3682108,9177580), (9178012,9488620), (9495964,9661420), (9843292,9962092), (9661852,9727084), (9763804,9814348), (9727516,9754300)]

def Needed14_68 : Prop := Band 14 5443200000 840 19 1080000 needed14_68

def needed14_69 : List (ℕ × ℕ) := [(3720102,9569814)]

def Needed14_69 : Prop := Band 14 5443200000 840 283 1080000 needed14_69

def needed14_72 : List (ℕ × ℕ) := [(3399221,9709013), (3336581,3398357), (3128789,3146933)]

def Needed14_72 : Prop := Band 14 5443200000 840 208 1080000 needed14_72

def needed14_74 : List (ℕ × ℕ) := [(5311269,11462085)]

def Needed14_74 : Prop := Band 14 5443200000 840 331 1080000 needed14_74

def needed14_76 : List (ℕ × ℕ) := [(3396457,9622873)]

def Needed14_76 : Prop := Band 14 5443200000 840 163 1080000 needed14_76

def needed14_77 : List (ℕ × ℕ) := [(7005771,7020747), (7325259,7337547)]

def Needed14_77 : Prop := Band 14 5443200000 840 21 1080000 needed14_77

def needed14_78 : List (ℕ × ℕ) := [(6430119,11974839)]

def Needed14_78 : Prop := Band 14 5443200000 840 181 1080000 needed14_78

def needed14_79 : List (ℕ × ℕ) := [(6340371,10294899)]

def Needed14_79 : Prop := Band 14 5443200000 840 301 1080000 needed14_79

def needed14_80 : List (ℕ × ℕ) := [(1759065,7157220)]

def Needed14_80 : Prop := Band 14 5443200000 840 142 1080000 needed14_80

def needed14_81 : List (ℕ × ℕ) := [(6106592,11837792)]

def Needed14_81 : Prop := Band 14 5443200000 840 61 1080000 needed14_81

def needed14_82 : List (ℕ × ℕ) := [(5382356,10920812)]

def Needed14_82 : Prop := Band 14 5443200000 840 37 1080000 needed14_82

def needed14_83 : List (ℕ × ℕ) := [(2561532,7731708)]

def Needed14_83 : Prop := Band 14 5443200000 840 190 1080000 needed14_83

def needed14_84 : List (ℕ × ℕ) := [(1963891,7566796)]

def Needed14_84 : Prop := Band 14 5443200000 840 214 1080000 needed14_84

def needed14_85 : List (ℕ × ℕ) := [(2060550,2122290), (2192850,2238525), (2300580,2339640)]

def Needed14_85 : Prop := Band 14 5443200000 840 209 1080000 needed14_85

def needed14_86 : List (ℕ × ℕ) := [(5519173,10913233)]

def Needed14_86 : Prop := Band 14 5443200000 840 277 1080000 needed14_86

def needed14_93 : List (ℕ × ℕ) := [(5827168,8091253)]

def Needed14_93 : Prop := Band 14 5443200000 840 235 1080000 needed14_93

def needed14_97 : List (ℕ × ℕ) := [(6159962,8304977)]

def Needed14_97 : Prop := Band 14 5443200000 840 232 1080000 needed14_97

def needed14_102 : List (ℕ × ℕ) := [(4399821,18966051)]

def Needed14_102 : Prop := Band 14 5443200000 840 121 1620000 needed14_102

def needed14_103 : List (ℕ × ℕ) := [(4399566,18964851)]

def Needed14_103 : Prop := Band 14 5443200000 840 226 1620000 needed14_103

def needed14_104 : List (ℕ × ℕ) := [(4048023,18375735)]

def Needed14_104 : Prop := Band 14 5443200000 840 25 1620000 needed14_104

def needed14_105 : List (ℕ × ℕ) := [(3862592,18478880)]

def Needed14_105 : Prop := Band 14 5443200000 840 241 1620000 needed14_105

def needed14_106 : List (ℕ × ℕ) := [(3830625,18456417)]

def Needed14_106 : Prop := Band 14 5443200000 840 346 1620000 needed14_106

def needed14_107 : List (ℕ × ℕ) := [(3181328,17606888)]

def Needed14_107 : Prop := Band 14 5443200000 840 217 1620000 needed14_107

def needed14_108 : List (ℕ × ℕ) := [(882863,9837683)]

def Needed14_108 : Prop := Band 14 5443200000 840 97 1620000 needed14_108

def needed14_110 : List (ℕ × ℕ) := [(3974286,15378222)]

def Needed14_110 : Prop := Band 14 5443200000 840 172 1620000 needed14_110

def needed14_111 : List (ℕ × ℕ) := [(3223261,14416381)]

def Needed14_111 : Prop := Band 14 5443200000 840 76 1620000 needed14_111

def needed14_112 : List (ℕ × ℕ) := [(2996071,15714151)]

def Needed14_112 : Prop := Band 14 5443200000 840 196 1620000 needed14_112

def needed14_113 : List (ℕ × ℕ) := [(2722963,15757267)]

def Needed14_113 : Prop := Band 14 5443200000 840 316 1620000 needed14_113

def needed14_114 : List (ℕ × ℕ) := [(6356368,16625872)]

def Needed14_114 : Prop := Band 14 5443200000 840 7 1620000 needed14_114

def needed14_115 : List (ℕ × ℕ) := [(7677913,19143193)]

def Needed14_115 : Prop := Band 14 5443200000 840 31 1620000 needed14_115

def needed14_116 : List (ℕ × ℕ) := [(6361582,19649902)]

def Needed14_116 : Prop := Band 14 5443200000 840 49 1620000 needed14_116

def needed14_117 : List (ℕ × ℕ) := [(10443828,17507703)]

def Needed14_117 : Prop := Band 14 5443200000 840 394 1620000 needed14_117

def needed14_118 : List (ℕ × ℕ) := [(7868273,18654833), (7044593,7867313)]

def Needed14_118 : Prop := Band 14 5443200000 840 154 1620000 needed14_118

def needed14_119 : List (ℕ × ℕ) := [(7193185,19152865)]

def Needed14_119 : Prop := Band 14 5443200000 840 73 1620000 needed14_119

def needed14_120 : List (ℕ × ℕ) := [(4806299,15632219)]

def Needed14_120 : Prop := Band 14 5443200000 840 321 1620000 needed14_120

def needed14_121 : List (ℕ × ℕ) := [(5450136,17054520)]

def Needed14_121 : Prop := Band 14 5443200000 840 266 1620000 needed14_121

def needed14_122 : List (ℕ × ℕ) := [(3466228,18707188)]

def Needed14_122 : Prop := Band 14 5443200000 840 271 1620000 needed14_122

def needed14_123 : List (ℕ × ℕ) := [(7733599,18409399)]

def Needed14_123 : Prop := Band 14 5443200000 840 146 1620000 needed14_123

def needed14_125 : List (ℕ × ℕ) := [(10092651,11029611), (11142507,11552619)]

def Needed14_125 : Prop := Band 14 5443200000 840 306 1620000 needed14_125

def needed14_126 : List (ℕ × ℕ) := [(9496168,16268200)]

def Needed14_126 : Prop := Band 14 5443200000 840 402 1620000 needed14_126

def needed14_127 : List (ℕ × ℕ) := [(10082484,18318564)]

def Needed14_127 : Prop := Band 14 5443200000 840 41 1620000 needed14_127

def needed14_128 : List (ℕ × ℕ) := [(5283741,17271741)]

def Needed14_128 : Prop := Band 14 5443200000 840 391 1620000 needed14_128

def needed14_129 : List (ℕ × ℕ) := [(11276136,11734920), (12516840,12785544)]

def Needed14_129 : Prop := Band 14 5443200000 840 305 1620000 needed14_129

def needed14_130 : List (ℕ × ℕ) := [(2637801,17156025)]

def Needed14_130 : Prop := Band 14 5443200000 840 313 1620000 needed14_130

def needed14_131 : List (ℕ × ℕ) := [(3712279,16609207)]

def Needed14_131 : Prop := Band 14 5443200000 840 376 1620000 needed14_131

def needed14_134 : List (ℕ × ℕ) := [(6988974,17204046), (17209230,17349198)]

def Needed14_134 : Prop := Band 14 5443200000 840 281 1620000 needed14_134

def needed14_135 : List (ℕ × ℕ) := [(6884937,17546049)]

def Needed14_135 : Prop := Band 14 5443200000 840 331 1620000 needed14_135

def needed14_136 : List (ℕ × ℕ) := [(5598923,13504523)]

def Needed14_136 : Prop := Band 14 5443200000 840 262 1620000 needed14_136

def needed14_137 : List (ℕ × ℕ) := [(4293497,13551257)]

def Needed14_137 : Prop := Band 14 5443200000 840 70 1620000 needed14_137

def needed14_138 : List (ℕ × ℕ) := [(5766493,16495753)]

def Needed14_138 : Prop := Band 14 5443200000 840 277 1620000 needed14_138

def needed14_145 : List (ℕ × ℕ) := [(7817759,12771071)]

def Needed14_145 : Prop := Band 14 5443200000 840 352 1620000 needed14_145

def needed14_146 : List (ℕ × ℕ) := [(6635013,14332983)]

def Needed14_146 : Prop := Band 14 5443200000 840 115 1620000 needed14_146

def needed14_147 : List (ℕ × ℕ) := [(6882598,14347342)]

def Needed14_147 : Prop := Band 14 5443200000 840 355 1620000 needed14_147

def needed14_148 : List (ℕ × ℕ) := [(6999247,14456647)]

def Needed14_148 : Prop := Band 14 5443200000 840 232 1620000 needed14_148

def needed14_149 : List (ℕ × ℕ) := [(13324644,18833076)]

def Needed14_149 : Prop := Band 14 5443200000 840 2 1620000 needed14_149

def needed14_150 : List (ℕ × ℕ) := [(12464928,14610348)]

def Needed14_150 : Prop := Band 14 5443200000 840 111 1620000 needed14_150

def needed14_151 : List (ℕ × ℕ) := [(2962216,14578984)]

def Needed14_151 : Prop := Band 14 5443200000 840 106 1296000 needed14_151

def needed14_152 : List (ℕ × ℕ) := [(2429441,14138936)]

def Needed14_152 : Prop := Band 14 5443200000 840 202 1296000 needed14_152

def needed14_153 : List (ℕ × ℕ) := [(951337,12506797)]

def Needed14_153 : Prop := Band 14 5443200000 840 196 1296000 needed14_153

def needed14_154 : List (ℕ × ℕ) := [(5643015,12578343)]

def Needed14_154 : Prop := Band 14 5443200000 840 295 1296000 needed14_154

def needed14_156 : List (ℕ × ℕ) := [(4190789,10500869)]

def Needed14_156 : Prop := Band 14 5443200000 840 58 1296000 needed14_156

def needed14_159 : List (ℕ × ℕ) := [(5154863,13700687), (14350091,14412839), (13701443,13721855)]

def Needed14_159 : Prop := Band 14 5443200000 840 409 1296000 needed14_159

def needed14_160 : List (ℕ × ℕ) := [(5207237,9003977)]

def Needed14_160 : Prop := Band 14 5443200000 840 218 1296000 needed14_160

def needed14_162 : List (ℕ × ℕ) := [(6756281,10471211)]

def Needed14_162 : Prop := Band 14 5443200000 840 352 1296000 needed14_162

def needed14_164 : List (ℕ × ℕ) := [(16745635,16876315), (17337475,17373115)]

def Needed14_164 : Prop := Band 14 5443200000 840 412 2160000 needed14_164

def needed14_165 : List (ℕ × ℕ) := [(23325395,23638739), (23643347,23683667), (23180243,23212499)]

def Needed14_165 : Prop := Band 14 5443200000 840 409 2160000 needed14_165

def needed14_167 : List (ℕ × ℕ) := [(7896778,20019238)]

def Needed14_167 : Prop := Band 14 5443200000 840 235 2160000 needed14_167

def needed14_168 : List (ℕ × ℕ) := [(7955879,19888583)]

def Needed14_168 : Prop := Band 14 5443200000 840 232 2160000 needed14_168

def needed14_169 : List (ℕ × ℕ) := [(3717260,9399020)]

def Needed14_169 : Prop := Band 14 5443200000 840 1 810000 needed14_169

def needed14_170 : List (ℕ × ℕ) := [(2068107,8268747), (8269227,8437707)]

def Needed14_170 : Prop := Band 14 5443200000 840 10 810000 needed14_170

def needed14_171 : List (ℕ × ℕ) := [(51768787,51872467)]

def Needed14_171 : Prop := Band 14 5443200000 840 412 6480000 needed14_171

def needed14_172 : List (ℕ × ℕ) := [(42655669,53522917)]

def Needed14_172 : Prop := Band 14 5443200000 840 832 6480000 needed14_172

end SunBands
end

-- SunRasterBands
section
namespace SunRaster
open SunRows SunSupports SunBands Finset

def circle (lo hi : ℕ) := ((1 <<< (hi-lo))-1 : ℕ) <<< lo

theorem bit_circle {lo hi i : ℕ} (hl : lo ≤ i) (hu : i < hi) :
    (circle lo hi).testBit i = true := by
  rw [circle, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

def window (w : ℕ) (p : Panels) (b : ℕ × ℕ) : Bool :=
  let lo := (b.1-w)/p.q
  let hi := (b.2-w)/p.q
  let c := circle lo hi
  w + p.q*lo == b.1 && w + p.q*hi == b.2 && c &&& p.goal == c

theorem represent {w L H Z : ℕ} {p : Panels} {b : ℕ × ℕ}
    (ok : p.ok L H = true)
    (test : window w p b = true)
    (low : b.1 ≤ Z) (high : Z < b.2) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧
      Z = w + p.off + p.d*x + p.q*y := by
  have hq := ok
  simp only [Panels.ok,Bool.and_eq_true,decide_eq_true_eq] at hq
  have pos := hq.1.1
  simp only [window,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨a,c⟩,mask⟩ := test
  have lw : w ≤ Z := (Nat.le_add_right _ _).trans (a.le.trans low)
  rw [← a] at low
  rw [← c] at high
  have bot : (b.1-w)/p.q ≤ (Z-w)/p.q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    omega
  have top : (Z-w)/p.q < (b.2-w)/p.q := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm]
    omega
  have goal := inside mask (bit_circle bot top)
  obtain ⟨x,y,u,v,e⟩ := Panels.apply ok (Nat.mod_lt (Z-w) pos) goal
  have eq := Nat.mod_add_div (Z-w) p.q
  exact ⟨x,y,u,v,by omega⟩

def guardTest {k : ℕ} (P R : ℕ) (need : Fin k → ℕ) : Prop :=
  ∀ p : Fin k, p.val.Prime → ∀ i : Fin k,
    Nat.gcd P (p.val ^ Nat.log p.val k) ∣ R + i.val →
    p.val ^ (Cap i).factorization p.val ∣ need i

instance {k : ℕ} (P R : ℕ) (need : Fin k → ℕ) :
    Decidable (guardTest P R need) := by unfold guardTest; infer_instance

def Inputs {k : ℕ} (T P R S w l r : ℕ) (need a : Fin k → ℕ)
    (L H : Grid) (p : Panels) : Prop :=
  (0 < P ∧ R < P ∧ guardTest P R need ∧ S ≤ (k-1).factorial ∧ S*P ∣ T) ∧
  (∀ i : Fin k, Legal need i (a i)) ∧
  L.sites.all (menu need a l p.d) = true ∧
  H.sites.all (menu need a r p.q) = true ∧
  (ids l L.sites ++ ids r H.sites).Nodup ∧
  (∑ i, a i) + p.d*L.t + p.q*H.t = S ∧
  (∑ i, a i * i.val) + p.d*(l*L.t) + p.q*(r*H.t) = w + p.off

instance {k : ℕ} (T P R S w l r : ℕ) (need a : Fin k → ℕ)
    (L H : Grid) (p : Panels) : Decidable (Inputs T P R S w l r need a L H p) := by
  unfold Inputs; infer_instance

theorem bands {k T P R S w l r : ℕ} {need a : Fin k → ℕ}
    {L H : Grid} {p : Panels} {xs : List (ℕ × ℕ)}
    (gl : L.ok = true) (gh : H.ok = true)
    (valid : Inputs T P R S w l r need a L H p)
    (ok : p.ok L.out H.out = true) (all : xs.all (window w p) = true) :
    Band k T P R S xs := by
  obtain ⟨⟨hp,hr,guard,sm,dv⟩,base,ls,hs,nd,sum,mom⟩ := valid
  have cond : Conditions T P R S need :=
    ⟨hp,hr,fun p pr hi => guard ⟨p,hi⟩ pr,sm,dv⟩
  intro b hb
  apply run_of_span cond
  intro Z lo hi
  obtain ⟨x,y,u,v,e⟩ := represent ok (List.all_eq_true.mp all b hb) lo hi
  have good := two gl gh base ls hs nd u v
  rw [sum] at good
  rw [e,← mom]
  convert good using 1
  ring

end SunRaster
end

-- Raster14R001
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL1 : Grid := ⟨13, 124, (12, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 39, 41, 44, 49, 53, 59, 74, 79, 83]), [(2, [0, 81]), (11, [0, 81]), (0, [0, 13, 26, 39, 52, 65, 78, 91]), (13, [0, 13, 26, 39, 52, 65, 78, 91, 104]), (6, [0, 2, 3, 8, 10, 17, 18, 26, 38, 58]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17, 19, 20, 23, 24, 27, 29, 34, 41, 44, 47, 55, 59])], 0x800400000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000800400000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL1 : gridL1.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH1 : Grid := ⟨7, 1564, (0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 24, 26, 35, 47, 79, 80, 89, 99, 134, 161, 199, 215, 224, 239, 323, 399, 647, 674, 719, 899, 1079, 1199, 1295, 1349]), [(2, [0, 9, 27, 36, 63, 81, 135, 171, 216, 891]), (4, [0, 16, 32, 64, 112, 192, 208, 352, 592, 1072]), (5, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441, 711, 891, 1431]), (6, [0, 5, 10, 15, 25, 35, 75, 85, 115, 130, 155, 175, 235, 1075, 1435]), (1, [0, 5, 10, 15, 25, 35, 55, 75, 85, 115, 130, 155, 175, 235, 400, 475, 1075]), (7, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 26, 35, 39, 47, 1079, 1295, 1349])], subDigits 0x721fbea7fb6f5e140883ffddfff88 10472 0x40000001000000001001a208020000482018a20ba5a34b4617380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH1 : gridH1.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R001
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need1 : Fin 14 → ℕ := ![143, 11, 891, 7, 5, 27, 1, 256, 27, 5, 7, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base1 : Fin 14 → ℕ := ![143, 11, 891, 672, 3360, 6048, 2, 5376, 6048, 3360, 672, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels1 : Panels := ⟨11, 672, 3153030, [166, 179, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1323, 1324, 1325, 1326, 1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343, 1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351, 1352, 1353, 1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364, 1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386, 1387, 1388, 1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403, 1404, 1510, 1523], subDigits 0x8 15176 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [4694, 4716]), (0x4008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004, [4696, 4707]), (0x2004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002, [4697, 4708]), (0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801, [4698, 4709]), (0x400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400, [4699, 4710]), (0x200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200, [4700, 4711]), (0x100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100, [4701, 4712]), (0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080, [4702, 4713]), (0x40080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040, [4703, 4714]), (0x20040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020, [4704]), (0x10020040000100200400801002004008010020040080000200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010, [4705]), (0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008, [4706])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs1 :
    Inputs 5443200000 840 361 1080000 182263 0 3 need1 base1 gridL1 gridH1 panels1 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows1 : panels1.ok gridL1.out gridH1.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected1 : Needed14_1 :=
  bands doneL1 doneH1 inputs1 rows1
    (xs := needed14_1) (by decide +kernel)

end SunCheck14
end

-- Raster14R002
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL2 : Grid := ⟨13, 1385, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 674, 699, 799, 809, 839, 863, 899, 944, 971, 1007, 1079, 1119]), [(2, [0, 891]), (11, [0, 891]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 524, 566, 575, 599, 629, 639, 674, 719, 767, 799, 809, 839, 863, 899, 959, 1007, 1049, 1079, 1199, 1279]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 485, 503, 511, 524, 539, 566, 575, 629, 639, 647, 671, 674, 699, 719, 755, 839, 863, 899, 944, 959, 1007, 1049, 1079])], subDigits 0x80000000000000000000000000000000000000000001000000081000000000000000000000001000001000000000040000000000000000000000000000000000000000000000200008000000008208000201000000000000000000000000020000000001000000008000000000000000000000000000000000000000000000000000000000000000001000008000800000000000000000ebaafb9bbee36baca2f93893ebbdbebbebaf7b3ffffb7ff6bf77bfedff7f3efbfe7ffffbff7ffffef7fffffffeffffffeffabffffbfffffffffbfffebfffabfffffffedebf9fafbffb7dfd3fbfff3ffefffdffff040000000000100000000000000240004080008000000000000040000000010000000000008000000000080080000004000400000400000000000000400040040080000000000000000000000000000000000000ffffffdffff7ffffffff7df7fffdfefffffffffffffffffffffffffdfffffffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff7fff7fffffffffffffffff001000000000000009000000000200040080008000000009100040004000010000000000000000000000080000000000000404000000001000000000000040040080000000200000000000000000000001000000fbfffffffffffffffffffffffffdbfffffffff7fffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbfffffbffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffff14550464411d94535d06c76c1452414414d084d000048009408840160080c1844184400704800001180008104104004010254c0004000000000400414002540400c0012140645240048202c04400c00109020000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7ffffffffffffff7ffffffff7fffff7ffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffbfffffbffbfdffffffffffffffffffffffeffffffffefffffeffffffffeffffbffffffeffffffffeffffbffbfffffe7fbffbbffcfbffffffefffffefbffbffbfffdff7ffffffffffffffffbffffdbfffffbffffffffbfdfffffffffffbfffffff7fffffffbfffffffffffffff7fffffffffdbfffff7f7f7ffffffff7eff7ffffbfff7fffff7fefffff7ffffff7fff7ffffeffffffffbfbfffbffffefffffffffbfffffffffffffffffdffffffffffffffffffffffefdffff14550464411c94535d06c76c1442414414d084c000048009508840124080c1844184500604800001080008004110004010254c000400001000040041400254040040012140645240048202c04400c00109020000ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffc 6880 0x400000000000000000000000000000000000000000000400000000100000000000000000000000000000000000000000000000000100000000000000000010000000000000000000400000000000000000004000000000000000000000000100000000108000000400000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000020000000000800000000800000000000000804004400204000000000000004000004000200800000000000000004000020004004000000024020000000000040000000800000000000000000000020000000000020020200800a00000000210100000c0000000080000000004020000400000000000410004040000000000004400100400004400884000100000400010400000401000080000c0fbfffffffffffffdefffffdffffdbfdfdf777b5ffffffffdefe7bfff3fff7ffff77fefffff7bfdfff7bff7fffeefffbefffbbbfffbffffffffbbffefbbffbfbbff77bfffefffffbfffedbfffffbfeffff7fdff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL2 : gridL2.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH2 : Grid := ⟨11, 1544, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 165, 187, 209, 253, 264, 319, 341, 429, 484, 517, 539, 649, 781, 814, 869, 880, 979, 1045, 1089, 1177, 1309, 1474]), [(6, [0, 16, 32, 64, 112, 192, 208, 352, 592]), (4, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441, 891]), (7, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441, 711, 891, 1431]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 781, 814, 869, 1045, 1089, 1177, 1309]), (3, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 235, 265, 355, 400]), (8, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 265, 355, 400, 475, 805, 1075])], subDigits 0x4004801120c00c20d30828820c2c9073028808841b412496c8608f49719f1da4ba5b75b75e1dfacdbcfacdadbadbadbef565fef9ead6bf74f6ef7df3dbfe7a6b7fb2fbefbdfbecffddfda75fbdbbdbbffeffffdfffaffeffeffffdfffefbefffff6ff7af7bbffffffffb7ffafbffbffbffbbffffbffbfdffdfffffffffffffffffdfbffaffbffeffffbffbefd6fb7ff7ff7ff7fffff7ffffffffffbffffffffbffbffbffbffbfdfffffdffffffffffffffffffbefffffffffffeff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffe 14384 0x400000000000000000000000004000000000000000000000000040008000000400000000000000000002000000000001000000000000000000400000040000004004000200800000000000000008004040200002300000800000818541c00000100280081080114cc041408004108034cd3c0e8518010a1106aa4b10a3a57008e6444d6344ac70fd75943e9faa45db7e5d5fbfdb73e7d5b7ff8d9e7ff9dfeff2fffcffffffffffefffffffffffffffffffffffffffffffdffffdeffffff7ffeffbfff6fffffb7ff7ffbffb7fef7fbfbfbfefd39fbe9bffd3d2fff9bcfbdfdd7dfd7cbefff7dffeffefff5fffffefdc0000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH2 : gridH2.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R002
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need2 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 189, 1, 256, 27, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base2 : Fin 14 → ℕ := ![143, 7392, 891, 1, 3360, 6048, 1, 5376, 6048, 3360, 1, 891, 7392, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels2 : Panels := ⟨1, 672, 1037568, [], subDigits 0x4 17656 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000, [1545, 1547, 1548, 1549, 1552, 1553, 1554, 1555, 1557, 1559, 1561, 1562, 1563]), (0x40000000000000000000000000000000000000000000, [1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562]), (0x1000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561]), (0x40000000000000000000000000040000000000000000000000000000000000000000000008000000000000000000000000000000400000000000000400000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562]), (0x40000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562]), (0x10000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1559, 1560, 1561, 1562]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562, 1563]), (0x400000000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562, 1564]), (0x40000000000000000000000000040000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1559, 1560, 1561, 1562, 1563]), (0x800000000000000800000000800000800000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000020000, [1547, 1549, 1552, 1553, 1554, 1555, 1557, 1559, 1561, 1562, 1563, 1565]), (0x40000000000000000000000000000000000000000000000000000000000000000008000000, [1547, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1563, 1567]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1563]), (0x80000000000000000000000000000000000000, [1547, 1550, 1552, 1553, 1554, 1556, 1557, 1558, 1560, 1562, 1563, 1564, 1567]), (0x200000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562, 1564]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1552, 1553, 1554, 1555, 1556, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1566]), (0x80000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000040000000000000000000000000000000000000000, [1547, 1552, 1553, 1555, 1557, 1558, 1559, 1560, 1562, 1563, 1564, 1567, 1569]), (0x1000000000000001000000000000040000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1558, 1560, 1562, 1564]), (0xebaafb9bbee26baca2f93893ebadbe9b8b277b0ffffb7ff4af67bfe93f7f3e7bb67baff8fb7bfcfee7bff7ef3eebffbaefdab3fffbffffefffbbefaebbfdabbbff37bedeaf9badbffb6dbd3fbbbf2ffef6fdff3f, [1548, 1549, 1550, 1551, 1552, 1553, 1554, 1556, 1557, 1558, 1559, 1561, 1563, 1567]), (0x1000000000000001000000000001000000000000000040000000000000001000000001000000000040000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1552, 1554, 1556, 1558, 1559, 1560, 1561, 1562, 1565, 1567]), (0x4000000000000000000000000000000000000000000001000000000080000004000000000000000000001000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1552, 1553, 1554, 1556, 1557, 1558, 1559, 1560, 1561, 1563, 1567]), (0x200008000000008208000001000000000000000000000000020000000001000000000000000000000000000000000000000000000000000000000000000000000000001000008000800000000000000000, [1548, 1549, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1560, 1562, 1563, 1568]), (0x104504444114945144064544144000401450004000048000408000100080400400000004000000010000000000000000100100000000000000000001000014000000012100404000000002404000c00100000000, [1548, 1549, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562, 1563, 1565]), (0x1000000000000000000000000000000000000000000000000001000000, [1548, 1550, 1551, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1563, 1564, 1565]), (0x8040044002040000000000000040000000002008000000000000000040000200000040000000040200000000000400000000000000, [1548, 1550, 1552, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1563, 1565]), (0x8000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000, [1548, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1565]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1549, 1550, 1552, 1553, 1554, 1556, 1558, 1559, 1560, 1561, 1562, 1563, 1567, 1569]), (0x2020080020000000020010000080000000080000000004020000400000000000010000000000000000004000100400004000084000100000000010400000401000000000c0, [1549, 1551, 1552, 1553, 1554, 1556, 1557, 1558, 1559, 1560, 1561, 1563, 1565, 1567]), (0x40000000040000000000000000000000, [1549, 1552, 1553, 1554, 1555, 1557, 1559, 1560, 1561, 1562, 1563, 1565]), (0x4000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000, [1550, 1551, 1553, 1554, 1555, 1557, 1558, 1559, 1561, 1563, 1564, 1565])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs2 :
    Inputs 5443200000 840 121 1080000 269493 0 1 need2 base2 gridL2 gridH2 panels2 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows2 : panels2.ok gridL2.out gridH2.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected2 : Needed14_2 :=
  bands doneL2 doneH2 inputs2 rows2
    (xs := needed14_2) (by decide +kernel)

end SunCheck14
end

-- Raster14R003
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL3 : Grid := ⟨13, 1385, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 674, 699, 799, 809, 839, 863, 899, 944, 959, 971, 1007, 1049, 1079, 1119]), [(2, [0, 891]), (11, [0, 891]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 485, 503, 511, 524, 575, 629, 639, 647, 671, 674, 699, 719, 755, 839, 863, 899, 959, 1007, 1049, 1079]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 524, 566, 575, 599, 629, 639, 671, 674, 719, 767, 799, 809, 839, 863, 899, 944, 959, 1007, 1049, 1079, 1199, 1279])], subDigits 0x100000000004000000000000000000001000000000000000000000000000000000000000800000000000000000000000800000000800020000060000000820000040000040000800840020000000020840000000100000000004000002000002000000001000000000000040004000020100000000000000000000020000000000000000800008000000420000040020000000000060002040001000840004000000000840fefeffffffffffffffeffffffffffffffffffffffbfffffff7ffffffffffeff6ffffffff7ff7ffefffff7ffffffffffffffffbfeffff7fffff7ffffffffffffff7efff77ff7fbffffffffffffffbffffffffbfffffffffeffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7ffffffffeffffffffffbfffffdfffffdffffffffffffffffffffffbfffbffffffffffffffffffffffffffffdffffffffffffffff7ffff7ffffffbdffffffffdfffffffffffdfffffffffefff7ffffffffffffff7ffff7ffffffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffffffffffffffffffffffffffffffffffffffff8 12180 0x800000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000de66ffedffffdf7edbcffdddfffffdfd7fffffefdbdfff3ff77f2fefb7ff6d767f5edfff7ff7f56fff5f7ff7fffdfffff7fff356fdff7ff5df7dfbfff9dfffffb7c7fd779f779f3fbf65ff7bbd5bffb7fffd37bd2098000200002081202002200000000280000010202000c0008090100800808180a1200000000a0000a00008000200000800082802000002200000000420000040080200400800c040820004428400480000c042000000100000000004000000000000000000000000000000000000000000000000000000000000800000000000000000000000800000000800020000020000000820000000000000000800800020000000020800000800020000000020000020000000020000000000000000000000100800800000800000000000000000000800000000000000000000000020000400000000000000000000000000000000000000000000000000000000000001000002000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000040000040000000040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000040004000000020040000000008000040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800080000000000000080000080000000000000000000000004000000000000000000000000000000000004000df67fffdfffedf7edddffdddfffffdfd7fffffffdfdfff3fff7f2fefb7ff7d7e7f5edfffbff7f57fff5ffff7fffdfffff7fff7d7fdfffffddffffbffffdfffffbff7fdffdff7df7fbf6dffffbd5bffb7ffff37bd000000000000000000000002000002000000000000000000000040004000020000000000000800000080000000000000080000080000000000000000000000004000000020000000001000000000000000004000fffffffffffffffffbfffffdfffffdffffffffffffffffffffffbfffffffffffffffffffbff7ff7fff7ffffffffffffff7fffff7ffffffffffbffbffffffffffbfffffffffffdfffffffffffffdfffffffffb7ff2018000200002081202000220000020280000000002000c00080d0104800828180a1200000000a8000a00008000000000800002802000000200000000020000040080000200800804012000040a400480000c842ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffeffffefffffdffffffffffffffffffffefffffffffffffffffbffffffffffffffffff7fffffffffdfffffdffffffffff7ffff7fffffffdfbfffbffdbfffffffdff9fffffffff6fff7bfe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL3 : gridL3.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH3 : Grid := ⟨11, 1544, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 154, 165, 187, 209, 264, 341, 385, 429, 484, 517, 539, 583, 781, 814, 869, 979, 1045, 1089, 1177, 1309]), [(5, [0, 16, 32, 64, 112, 192, 208, 352, 592]), (4, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441, 711]), (7, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441, 711]), (3, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 265, 355, 400, 475, 715]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 484, 649, 814, 869, 1045, 1089, 1177, 1309, 1474]), (8, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 235, 265, 355, 400, 475, 715, 1075])], subDigits 0x481000000a001001000820010582808288084184c0016868004d040c681004040402100240040020024000012000401000200000108000080000000000000000000000000000001000000000018001601008c0030c9c0024a8306248040a8b0248bb540d07aca281e395ba729bbb31dfe2b475ee5b553eef5effcebd1f8699a7fdefbffdfafbf99aeffdefdffd7feffffff8fabcfdfffffdffffe77ffff7fbfbffdffffffffffffffffdff7fffbffbffffffbffffffbfffffffffffffffffeffffffffffff7fffffffffffffffffffbffffffdfffbfffffffffffffffffffffffffbfffffffffffffffffffffffffc 14792 0x800000000000000000000000000000000000000000000000000000020100000000000104000000000000000000800000804004004004004000000004000000000020000020020020024128104004000100040140040800000000000000000800804004000044004004004140024000000004421420120000104100008000100100140008000100044844840a34808801904084104164025343004860821121a2052950c100b2a1049449449499418499408f0a24a24b45b48e0ce2da1df3d92db6fa4fbddfdd7e63ed979f7dd7de69f79ff9f6effdbffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH3 : gridH3.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R003
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need3 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 189, 256, 1, 27, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base3 : Fin 14 → ℕ := ![143, 7392, 891, 1, 3360, 6048, 5376, 1, 6048, 3360, 1, 891, 7392, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels3 : Panels := ⟨1, 672, 1037568, [], subDigits 0x8 17648 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1547, 1549, 1550, 1551, 1552, 1554, 1556, 1558, 1560, 1561, 1562, 1563, 1565]), (0x400000000000000000000000000000000000000000000000000, [1545, 1547, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1559, 1561, 1562]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000020000000000000000000000000000000000800000000000000000, [1545, 1547, 1549, 1551, 1552, 1553, 1554, 1556, 1558, 1559, 1560, 1561, 1562]), (0x4000000000000000000000000000000000000000000, [1545, 1547, 1549, 1551, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1563]), (0x20000000000000000000008000000000000000020000000000000000000000000000000000000000000, [1545, 1547, 1549, 1551, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1564]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000040000000000000040000000000000000, [1545, 1547, 1549, 1551, 1553, 1555, 1557, 1559, 1560, 1562, 1564, 1565]), (0x20000000000000000000200000000000000, [1545, 1549, 1551, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562, 1563]), (0x2000000000000000000000000000, [1546, 1548, 1549, 1550, 1551, 1552, 1554, 1556, 1557, 1558, 1559, 1560, 1562]), (0x4000, [1546, 1548, 1550, 1552, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562]), (0x400000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1551, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1564]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1550, 1552, 1553, 1554, 1556, 1558, 1560, 1561, 1563, 1564, 1565]), (0x200000000000000000000000000000000000000000000000000000000, [1547, 1549, 1550, 1551, 1552, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562]), (0x10100000000000000100000000000000000000004000000080000000000100800000000800000100000800000000000000004010000800000800000000000000010008800804000000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562]), (0x8000000000000000000200000000000000000020000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1563, 1564]), (0x800000000020000000820000000000000000800000000000000020000, [1547, 1549, 1551, 1552, 1553, 1554, 1556, 1558, 1559, 1560, 1561, 1562, 1564]), (0x20000000000000000000000000000000000000000000000000000008000000000000000000000, [1547, 1549, 1551, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1563, 1564]), (0xde66ffedfffedf7ed9cffdddfffffdfd7fffffefdbdfff3ff77f2fefb7ff6d767f5edfff3ff7f56fff5f7df7fffdfffff7fff356fdf77ff5df3dfbfff9dfdbffb7c7fd779f779f3fbf65ff7bbd5bffb7fffd37bd, [1547, 1549, 1551, 1553, 1555, 1556, 1557, 1558, 1560, 1561, 1562, 1563]), (0x40000000000000000000000000, [1547, 1549, 1551, 1553, 1555, 1557, 1559, 1560, 1562, 1563, 1564, 1565]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1552, 1554, 1556, 1558, 1559, 1560, 1562, 1563, 1564]), (0x20000000000000, [1548, 1549, 1551, 1553, 1554, 1555, 1556, 1558, 1559, 1560, 1561, 1562]), (0x2000002000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1550, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562]), (0x80000000000000080000080000000000000000000000004000000000000000000000000000000000000000, [1548, 1550, 1552, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562, 1565]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1550, 1552, 1554, 1556, 1557, 1558, 1559, 1561, 1562, 1563, 1564]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000, [1549, 1550, 1551, 1552, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562, 1563]), (0x800020000000020000020000000020000000000000000000000100800800000800000000000000000000800000000000000000000000020000000000000000000000000000000000000000000000000000000, [1549, 1551, 1552, 1553, 1554, 1555, 1557, 1559, 1560, 1561, 1562, 1565]), (0x2010000000002081002000000000000080000000002000c000809000000000808021200000000a000020000000000000000000200200000000000000002000000008000000080080400200004080004800008002, [1549, 1551, 1552, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562, 1565]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800, [1549, 1551, 1553, 1554, 1555, 1556, 1558, 1559, 1560, 1561, 1562, 1566]), (0x40, [1549, 1551, 1553, 1555, 1557, 1559, 1560, 1561, 1562, 1563, 1564, 1565]), (0x4000020000000000000000000000000000000000000000000000000000000000000000000000000020000000001000000000000000000000, [1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1562, 1564, 1565])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs3 :
    Inputs 5443200000 840 226 1080000 264118 0 1 need3 base3 gridL3 gridH3 panels3 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows3 : panels3.ok gridL3.out gridH3.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected3 : Needed14_3 :=
  bands doneL3 doneH3 inputs3 rows3
    (xs := needed14_3) (by decide +kernel)

end SunCheck14
end

-- Raster14R004
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL4 : Grid := ⟨13, 1231, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1133, 1199, 1214]), [(2, [0, 891]), (11, [0, 891]), (13, [0, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 971, 1007, 1049, 1079, 1133, 1151, 1199, 1214])], addDigits 0x100001100044010000000000000000000000000000000004000000000008080000000000000000100004000000000000000000000000008000000000000001000004000040518500454000806420080118c038489000901808a1404208853000828823428402038810008400018204002000b1a09000402040203000200000280c011022086840008800022080402c000000018900f100805048248205b0106180c30920d10130d0082530c908944a08ccc4c9fbf13b9b8838189820a2aa2e7ed9e8bba9020a8c224ea8b3a9382a8f0bee7f38cbbe3c6f8098beaeb3da4ebe9d2c12432c2000021020040000820000021000008000000200000000000000000000000000040000000000400000000000000000000000000000000000000000000000000000400000400000000000000000000080400804000000000000004002004000000804000000800000800000040000000080800000000000000000002000000000800020100004000c00004000000000080000008004800000000001088024000040208080000c200000800000880000400808008800200000000109008040000844000000000008000000000000000000000000000008001120104020000404080000000200002048a0200208460a42008a1eeb67ae7beb6e76efbfb8e332e66fae7a2eb6fb6acefed63f3aeb56b36eee6e5ee7fbeff632bffffbf3b7eea7ae7a7ffe3bebfef2feeacbef3af6a33ee292e7abca7e32e36dbedb0ef6e329e2fa3e2008024008020000020100000a2080280208000000000a020422012082a82020e0200804020008a0030000000100080000000000000900100000400000200000000000024000224140a480aec60602090a0083508502220aea034c8a000087002905a0080832ca01d828000c4140803200000000000000100000000020000000000040000000000000002000000000000040000000200000200000000040200040000000400002000000000000000000000000080000000000001000400000000000000000000000000000000000000000000000000000012002000000000000000000000800000000000000000000008000001058020000180100000420401040100100000020040010344a00404001000204040040000020021000000000000000000000000000001001000020001020000000000000120000000000000002020000000002001000000020000020000000800000000000000000102000000000008000001000008000000000000000802000100004008008000008000000000800000000000000080001200020000002020040100000000810a040008150200a40004200801000001220480880c00120041400000080004080105041000001000004200003000010008001424008101010050020148a01000020148010200a0090010801040000761000400040900800101058000572c00000100208000182110100800050800081040c4c109893210002a40000000100100004094051144106142502b8140000006008910810200100010040000400181800a40002010800601080020080000840908410a40200804004000010480080008500040050000000024a00000000000000000000040408064000804000840000002000800a04800010000000c83002840000040a80004000080030000200c44411882844000a20041410800001440000000004280080205000010004080004002000002002000010000002240010502010008012a004008deffebfb233dffd895fbbdd713f9e177ce2fd67f74dad32b3e8e691381fbd059aed6877fdaf33df7c74efeb96ff5ddf6ffdb7cfbfd3cf6bf7dfbff6dde9ffe5e997bf7d9bdfd986175b5a703df19d743a081152ecac121128a604acc4486692c18dc3818c12f9af516caf522568f058090297480a010d70260e1204221062049241680a5928b29408108a22801c2cb2b02c502224a2b4789292b603f168e202ad47f8ad5ed1fdff8178f7772d9641a7f7eb7e6fff5f3595ebd6cddf7ff7fd7dab7df77ff5af7fef5ef5fdd3df7f77df7dfdd7fdf7ff7df6dffdf5df7fc3ff7759ffff7fc77dd3f56dffcf7ed7f9ddfedf86fd7f6eb7dd75a34e47be6d5c77af4fe74e25f7dce5b7ff42c4f5317f96143be56c73c7af675f5d55c18d165f44567df5d3ddb1534d46c7c575d41180c36543c7b07d6769f70465b542c257c5bed257f77fff97f5ddfd757dff5577ff9957b5b77f77f75f577923e557953b371fd79ffbfbfffffffbefff7feffbfffffffffffffffffff7fffffffffffffffbffeffffffffdffdf59af9fdbdd7fb99dbdf57528102801820005d88940029e2d98c80290c189069a0f0a2d4b92a687285208038008002e48474901115920b0e94c14861938870980831d05924834108c079c08029289150a0d0866a530026a0d4641bd4080008009348201800827808600901042008408a00000280a4801000420884024102580930c0490010000010400ca29868044a2544c62c64d97c19d94c965d58128550369f6df5d1d434d54675b75d0ac6c872738cf6001c61398e13926850c248e8071e4883096086122141d060410c96812432430120868a28b0402 276 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL4 : gridL4.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH4 : Grid := ⟨11, 1589, (3, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 17, 20, 23, 26, 27, 35, 41, 53, 55, 62, 71, 80, 83, 107, 125, 167, 242, 377, 485, 503, 971, 1133]), [(5, [0, 28, 56, 112, 196, 364, 616]), (4, [0, 27, 81, 108, 162, 189, 243, 351, 729]), (7, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 583, 759, 781, 913, 979, 1144, 1177, 1309, 1375, 1474]), (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 17, 20, 23, 26, 27, 35, 41, 53, 55, 62, 71, 80, 83, 107, 125, 167, 188, 215]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 187, 220, 253, 374, 583, 759, 781, 880, 913, 979, 1144, 1177, 1309, 1375, 1474, 1529])], subDigits 0x5204781a90204a424610180b78b7409c6101020c6d65e15bd0f602833184533f908d6c7a19b0251126181edc079173ea747f3ff5b426ef90dcc5fe15eaebb5916bff5f0ecc69a7d3fff5c9eebcf3fdfcf7ebfefb7886d3fbd7ff7de3fb7cfe7fc9f7aecda7fbedb75bfff7dfeffffafff7ffeffff6fffefbffbfdf7fdfffffdffffbffffffffffffffffffffffdffff8 16040 0x40000000000000040120000000000000200200040000000000000200000000200000000000000000000008000000200000000000000040000001000800000000000200000000000000040000000000004000000000000100000000000000000000000000000008000004008008000800820000020028200800040000001100020000901809300040a4494090812d84c02514d201844a2816120006486184112d06430116d72fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH4 : gridH4.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R004
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need4 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 27, 1792, 1, 27, 5, 1, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base4 : Fin 14 → ℕ := ![143, 7040, 891, 1, 640, 17280, 8960, 1, 17280, 640, 1, 891, 7040, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels4 : Panels := ⟨1, 640, 1016960, [], subDigits 0x1 18244 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000080000000000000800000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1590, 1591, 1595, 1606]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1590, 1595, 1597, 1606]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1590, 1606, 1611]), (0x80000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1592, 1593, 1595]), (0x210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1592, 1596]), (0x4000020000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1593, 1606]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1593, 1610]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1594, 1595, 1598]), (0x80000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1595, 1596, 1606]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1595, 1599, 1606]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1595, 1611]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1596, 1607]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1599, 1611]), (0x800000000000000000000000000000000000000000000000000000000000001000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1593, 1596, 1599, 1610]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1594, 1595, 1605]), (0x468850210cd60014013102110000504200c0071440010020040001015040400496012412430020860a0830402000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1594, 1596]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1595, 1606, 1610]), (0x2002000000004000040000000000000000000002000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1596, 1606]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1596, 1608]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1608, 1612]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1594, 1604, 1608]), (0x2008800000600000000000000800010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1595, 1596, 1606]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1595, 1609]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1596, 1600, 1604]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1606, 1611]), (0x2000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1595, 1596, 1606]), (0x5000000000000000000000000040000000000000000000020000000000000000000000000000000000000000000000000000004000000000400000010800104000000010108000004010000000100401, [1590, 1591, 1592, 1593, 1594]), (0x10, [1590, 1591, 1592, 1599, 1605]), (0x400000, [1590, 1591, 1592, 1608]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1594, 1606]), (0x400000000, [1590, 1591, 1593, 1595, 1607]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1598]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1604, 1610]), (0x8, [1590, 1591, 1595, 1597, 1607]), (0x40000000000000000000000000000000000000, [1590, 1591, 1595, 1598, 1606]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000040000, [1590, 1591, 1595, 1606, 1607]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1598, 1608]), (0x110000000000400000000000200040000000000000001000000000000002180830004100000000004004229840040a0504c42c24510c00100c000418100540241500401104040100018100, [1590, 1592, 1593, 1594, 1596]), (0x100000000000000000000000000000000000000000, [1590, 1592, 1594, 1599]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1594, 1607]), (0x8000000000, [1590, 1592, 1594, 1608]), (0x800000000000000000000000000000000000000000100000000000000000000100000000000000000000000000000000000000100000000000000108000004000000000, [1590, 1592, 1594, 1610]), (0x100000000000000000000000000001000000000, [1590, 1592, 1595, 1599, 1606]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1596, 1604, 1606]), (0x20080000000800000000000000210000000000000000, [1590, 1592, 1596, 1606, 1610]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1596, 1606, 1611]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1596, 1612]), (0x800000000000000000000000000000000000020000000000000000000000000000040000000000000000000000000000000, [1590, 1592, 1598, 1606]), (0x100000800000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1599, 1601, 1606]), (0x400000000000000000000000000000000000000000100000000004, [1590, 1592, 1608, 1612]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000, [1590, 1593, 1594, 1595, 1596, 1606]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1593, 1594, 1596, 1606]), (0x4000000000000000000, [1590, 1594, 1595, 1597, 1605, 1607]), (0x2000000, [1590, 1594, 1595, 1597, 1608]), (0x2000000000000000000800000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000020801000000200000000000, [1590, 1594, 1595, 1610]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1594, 1595, 1611]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1594, 1596, 1598]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1594, 1596, 1604, 1607]), (0x40000000, [1590, 1594, 1596, 1610]), (0x20000000000000000000, [1590, 1594, 1600, 1610]), (0x20020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1594, 1606, 1610]), (0x200000000000000000000, [1590, 1595, 1606, 1610]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000, [1590, 1598, 1606, 1610]), (0x1000008000010000000004000000008040010410010001400000012010000000000000000140000000000000400400010000010000000000000000000000000010000000000000800002000000000, [1591, 1592, 1593, 1594, 1595]), (0x28000000040008000000000000000000000208040000000080000000000200000004000209001041001009041004101081000001000180001400000200000280080000010000000000000000000, [1591, 1592, 1593, 1594, 1596]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1596, 1600]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1605, 1606]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1608]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1609]), (0x10000000000000000000000000000000000000000000000, [1591, 1592, 1594, 1595, 1596, 1607]), (0x800000, [1591, 1592, 1594, 1595, 1607]), (0x20000000000000008020000000080000008000000000000000000000000002000000000000000000000000000, [1591, 1592, 1594, 1596, 1610]), (0x80000000000000000000000000000000, [1591, 1592, 1594, 1596, 1611]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1594, 1599]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1594, 1605, 1611]), (0x2000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1595, 1596, 1599]), (0x200000000000000000008000000000000000000000002000002080082000000080000080080000000000002000002001000200000002, [1591, 1592, 1595, 1596, 1610]), (0x100000000000000000000000000000000000000000000000000, [1591, 1592, 1595, 1605, 1607]), (0x800000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1595, 1606, 1610]), (0x80000000000000000000, [1591, 1592, 1596, 1600, 1610]), (0x2000000000000000000000000000000000000000000000, [1591, 1592, 1596, 1603, 1610]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1597, 1598, 1605]), (0x1000000000000000001000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1598, 1602, 1606]), (0x800000000000000000000000000, [1591, 1592, 1598, 1608]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1599, 1603]), (0x80000000000000000000000000000000000000000000001000000000000000080000000, [1591, 1592, 1599, 1606]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1604, 1605, 1606]), (0x400000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1604, 1608]), (0x80000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1605, 1610]), (0x400000000008000000000000000000000000000000000, [1591, 1592, 1607, 1608]), (0x40000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1607, 1611]), (0x200000000000000000000000080000000000000000000000000000000000000000000000000, [1591, 1592, 1608, 1610]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1609, 1611]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1594, 1595, 1597]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1594, 1597, 1604]), (0x20000000000000000, [1591, 1593, 1594, 1597, 1607]), (0x80000000000000040000000000000000000000000000000000000000000000000000000000000000004000, [1591, 1593, 1594, 1598]), (0x40000000000000000000000000400000000000000000000000, [1591, 1593, 1595, 1608]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1595, 1609]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000002000, [1591, 1593, 1595, 1610]), (0x200000000000800000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1595, 1611]), (0x20000000, [1591, 1593, 1597, 1605, 1607]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1597, 1607, 1611]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1599, 1605, 1606]), (0x200000000000000, [1591, 1593, 1599, 1607]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1600, 1605, 1606]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1601, 1605]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1604, 1608]), (0x40040000000000000, [1591, 1593, 1605, 1606, 1610]), (0x400000000000000000000000000000000000, [1591, 1594, 1595, 1596, 1598]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1594, 1595, 1597, 1604]), (0x40000000000000000000000010000000000000000000000000000000000000000010000000000000000000000000000000000, [1591, 1594, 1595, 1600, 1602]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1595, 1596, 1598, 1600]), (0x2000000000000000000000000000000000000000000, [1591, 1595, 1596, 1611]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1595, 1596, 1612]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1595, 1597, 1611]), (0x80000000000000000000000000000000000000000000000000000000000000000, [1591, 1595, 1601, 1611]), (0x2000000000000, [1591, 1595, 1610, 1611]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1596, 1599, 1604, 1606]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1596, 1602, 1604, 1606]), (0x10000000000000000000000000000000000000000000000000, [1591, 1596, 1603, 1607]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1598, 1607, 1611]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1598, 1610, 1611]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1599, 1604, 1606, 1611]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1599, 1607, 1611]), (0x2000000008000000000000400000000000800004000000000040400000210000000400008100000000000000000000000000000200000000000000000010080000, [1592, 1593, 1594, 1595, 1596]), (0x10000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1595, 1597]), (0x40000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1595, 1606]), (0x4000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1595, 1611]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000300000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1596, 1600]), (0x200000000000000000000200000000000000000000000000000000000040000300000000000000000000000000000000000000000000000000008000000, [1592, 1593, 1594, 1596, 1606]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1609]), (0x4000000000000000000000000000800, [1592, 1593, 1594, 1609, 1611]), (0x100010100000000000100000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1610]), (0x100000000002000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000020000, [1592, 1593, 1595, 1599]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1595, 1600, 1606]), (0x20000000000000000000000000000000, [1592, 1593, 1598, 1599, 1606]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1599, 1609]), (0x10000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1608, 1612]), (0x100000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1595, 1599]), (0x20020000000000000000000000000000000000000000000000000000000000000000008000000000000, [1592, 1594, 1595, 1605, 1610]), (0xa00000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1596, 1598, 1600]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1596, 1598, 1606]), (0x100000000000000000000000000000000000000010200000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000020000000000, [1592, 1594, 1596, 1601]), (0x80000000000000000200020000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000, [1592, 1594, 1596, 1604]), (0x41000010000080001000410002000010001040000100000080000008000901802000001000000000000440000011890000840006000020100885024c41384100142d0080140080004a0810001001240, [1592, 1594, 1596, 1610]), (0x20000000000000000000000000000000000, [1592, 1594, 1596, 1611]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1596, 1612]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1597, 1606, 1611]), (0x800000000000000000000000000000000000000000, [1592, 1594, 1599, 1610]), (0x800000000, [1592, 1594, 1600, 1608]), (0x4000000000000000000000000, [1592, 1594, 1605, 1609]), (0x10800000000000000000104800000000000000000000800820000022020000000000000000000000000000000000000, [1592, 1594, 1606, 1610]), (0x20000000000000800000000000000000040000000000400000030800000000000000000000200000000020402030000000000000000002002840000000002000000400000000000, [1592, 1594, 1606, 1610, 1611]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1595, 1596, 1604, 1609]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1595, 1599, 1608]), (0x80000000000000000, [1592, 1595, 1606, 1610, 1611]), (0x200000000000000000000000000000000000000, [1592, 1596, 1602, 1605, 1606]), (0x200000000000000000000000000000000000000000000000200000000000000000000000000000000, [1592, 1596, 1602, 1606, 1610]), (0x2000000000000000000000000800000000000000000000000, [1592, 1596, 1603, 1611]), (0x200000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1596, 1604, 1605, 1606]), (0x80000000000000000000000, [1592, 1596, 1606, 1608, 1610]), (0x100000000000000400000000000000000000100000004000000000000000000000008000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000, [1592, 1597, 1599, 1606, 1611]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1598, 1605, 1606]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1599, 1600, 1610, 1611]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1599, 1606, 1610, 1611]), (0x2000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1602, 1606, 1610, 1611]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1606, 1609, 1611]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1594, 1595, 1597, 1604]), (0x4000000000000000000000000040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020, [1593, 1594, 1595, 1600, 1602]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1594, 1595, 1602, 1606]), (0x400000000000000000000000400000000000200000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1594, 1595, 1610]), (0x20000000000000000000000000000080002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1594, 1600, 1610]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1595, 1597, 1602]), (0x8000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1595, 1597, 1610]), (0x80000000000, [1593, 1597, 1605, 1606, 1610]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1599, 1604, 1609]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1595, 1597, 1605, 1607]), (0x800000000000000000000000000000000000000000000000000000, [1594, 1595, 1605, 1610]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1597, 1604, 1606, 1610]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1598, 1600, 1602, 1606]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1598, 1606, 1610, 1611]), (0x20000000000000000000000000, [1594, 1599, 1606, 1607]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1600, 1602, 1606, 1610]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080, [1594, 1600, 1605, 1610]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1605, 1606, 1610])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs4 :
    Inputs 5443200000 840 106 1080000 402856 0 1 need4 base4 gridL4 gridH4 panels4 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows4 : panels4.ok gridL4.out gridH4.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected4 : Needed14_4 :=
  bands doneL4 doneH4 inputs4 rows4
    (xs := needed14_4) (by decide +kernel)

end SunCheck14
end

-- Raster14R005
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL5 : Grid := ⟨12, 1117, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 251, 255, 269, 299, 319, 323, 335, 349, 383, 404, 419, 447, 449, 479, 503, 524, 566, 599, 639, 755, 767, 895]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001]), (0, [0, 22, 143, 319, 484, 583, 682, 759, 781, 869, 880, 913, 979, 1045]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 19, 23, 31, 55, 63, 79, 83, 127, 159, 161]), (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 31, 34, 35, 41, 44, 53, 62]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 253, 286, 319, 341, 385, 429, 451, 484, 517, 583, 605, 649, 682])], subDigits 0x8 12920 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL5 : gridL5.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH5 : Grid := ⟨9, 1813, (1, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 889, 1001, 1113, 1253, 1337, 1673]), [(5, [0, 128, 256, 384, 896, 1280]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (8, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1085, 1225, 1645]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (3, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115, 1275]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 1119, 1279])], subDigits 0x200002009080200210800421020200a0204a4010010908821020292100002ca400420630880702f43021421290cc304ac0d817380a1b5084ab61544681282a4212648c2aca1eb5950008f21c39b62ad76c662edff9ce15ceffab70bf6b6b3d7feaefabdd7dfe8de30bb3879d43affee5c43ecfde78a749fb5f70ff3f79eeffbdaffde2fef5f50bfedcfef7bfebffb7a3b776f7c6f4effeff7eeffbf775efffff72ffefff7dffdfeffefbffffb5ffbeeeffffffcf7ff5ffebe77ffbfffff7fefdfebf9fef7fdfeffff7fefbf7f6ffffedffffafaffff7f7ffffdffffeffffffffbffbffef7effef7defffffbffefffffffff7f7fffeffffffefffffffbfffffffffbff7ffffffeffbfffbfffffffbfff6fffffffffffffffffffffffffeffffffffffffffffffffffffefffffffffffeffffffffffffffffffffffffffffffffff7ffffffffffffffdfff7ffffffffffffefffffffffffffffffbfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffedfffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 9756 0x40000000000000000000000000000000000000000020000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000008000000040000000000001000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000040000000000000000000000000000000004000001000000000100000000000400000000400020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000400000000000008000000200400020000000001000000000000084000000001200000040010000040000000000000000004002000008004040000000140000000000000001000000014000004108a080044000000002200000000000000002400800200842000c0000041000020000000020800024001001260400081a0680400104020000420030000000084404084000001000008c3e0008160245a40020081020000210e0000188d00121200020008111020024562640100a2401800440e0a0881a06904406026e916c4814407812b80b20b9411b14e4c6094d844449fc00929cbf309a5a14b1ea666f2e536a561cc26754defa64657a7465b88b5ca4b61eecfcb45308f3b0fb779fadcbfafeeaff6ffedecbff39fefb6f379fef05bf1f6bbcf7ff75fdfed3fc8f767afdfdf7fa6efbffd9fe5e1ddb7fbeff7bfdeffffefff7e7feefb6ddff7ff7dfbefbf7fffff5fbfbffb6effbffffffffffeefebfefbffef7ddfffffeffbfff7ffffffffffbffffdfef7ffd7fffeffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH5 : gridH5.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R005
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need5 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 675, 1, 256, 27, 1, 175, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base5 : Fin 14 → ℕ := ![3575, 11, 17820, 3780, 1, 2700, 1, 34560, 540, 1, 18900, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels5 : Panels := ⟨1, 540, 1959157, [], subDigits 0x2 18820 0x8000000000000000007fffff000000000000000000003000000000000fffffc0000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3629, 3630, 3631, 3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643, 3644, 3645, 3646, 3647, 3648, 3649, 3650, 3651])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs5 :
    Inputs 5443200000 840 25 1080000 693761 1 2 need5 base5 gridL5 gridH5 panels5 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows5 : panels5.ok gridL5.out gridH5.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected5 : Needed14_5 :=
  bands doneL5 doneH5 inputs5 rows5
    (xs := needed14_5) (by decide +kernel)

end SunCheck14
end

-- Raster14R006
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL6 : Grid := ⟨12, 1106, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 71, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 199, 209, 223, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 431, 449, 503, 539, 559, 566, 629, 639, 671, 755, 799]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001]), (0, [0, 22, 209, 275, 286, 506, 638, 682, 748, 858, 869, 902, 968, 1034]), (3, [0, 1, 3, 4, 7, 8, 13, 19, 26, 34, 53, 59, 62, 69, 79, 83, 167, 179, 239]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 385, 429, 484, 539, 649, 759]), (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 20, 23, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 69, 95])], subDigits 0x8 12920 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL6 : gridL6.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH6 : Grid := ⟨9, 1813, (1, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 889, 1001, 1113, 1253, 1337, 1673]), [(4, [0, 128, 256, 384, 896]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (8, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1085, 1225, 1645]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (3, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115, 1275]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279])], subDigits 0x2000020080002002108004010200002000424010118808801020012100022ca4204a042008070ae230216a30904c344ac0481338821b5094a3011446818c2a8050f40712ca1f25952861d00e99b628d634462e8ff806b4c4fbab72bd6a0127f36aefab7d7dda81be0f0b331e01ee5a6ece1c2dde79ee19c21fb0d63d7b63ff17c27fea9a78f7c1ff0dfaac3e2bffdeefa1869ffefdb5affb3efcf59ffbeefbf1ff7a61dff5efbfffdeb6ffdf2bff9e6fff7fffdf7c6efe79eefdff7fb6ff7bfdfbbfe7ef7ff6dffffffffbdff7febfefffdfffaffffff7fdfffff3fffefe7fafdebfffef7f77fdffeefaffefffffffffffffdfff7ef7ff7bfffcfffffaffff7fffffbbbfffffedfffefef6feffffdffffffff7fffeffffffeffffffffffb7ffffffdfffffff7effff7dfffffffffffffffffffffffffefffff7ffffffffffff7fffffffffffffffebefffffffffffffbfffbffffff7fffffffffffffffffffffffffffffff7fffffffffffdfffffffffffefffffffffffffbfff5fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffefffffffffbffffffffffefffffffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 7028 0x200000000000000000000020000000000020000000000000000000000000000000000000800000000000000000240000002002000000004004000000000000000000000800080000800000200000400000000000000000000000800000000000000000000000000000000000000000000000000000000000100000440000000020000080000000000000000000400802000000000000002000000006000400800200000000000000000000080000004000000000000400000000200000002010000800002000000800004000100000000001000008600000000800000060080040000000000080000000000000000000804000020004001800840004002000806000000000050002008400402c1018000c00100004100280ac82a040100800000080094028408041240408008024800044d0004000a400058004208102860a0430440c022c900189840841528091888804da0029ce11cc2411c0721292c820b0580254a004a06c21425a5c94a807101aa6690e74f161698a024c963cd46eb552ead062bb6677ac9ff9aee3ceeedcd6c99c3bbcff6f076f8a84f71e6b3cf7fd7d7bfdd7fb9ff61aef7dbffe80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH6 : gridH6.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R006
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need6 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 675, 256, 1, 27, 1, 175, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base6 : Fin 14 → ℕ := ![3575, 22, 17820, 3780, 1, 2700, 34560, 1, 540, 1, 18900, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels6 : Panels := ⟨1, 540, 1959157, [], subDigits 0x2 18820 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3629, 3631, 3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643, 3644, 3645, 3646, 3647, 3648, 3649, 3650, 3651])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs6 :
    Inputs 5443200000 840 130 1080000 659202 1 2 need6 base6 gridL6 gridH6 panels6 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows6 : panels6.ok gridL6.out gridH6.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected6 : Needed14_6 :=
  bands doneL6 doneH6 inputs6 rows6
    (xs := needed14_6) (by decide +kernel)

end SunCheck14
end

-- Raster14R007
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL7 : Grid := ⟨10, 1121, (0, [0, 2, 3, 5, 23, 26, 31, 52, 60, 68, 92, 101, 108, 124, 136, 140, 156, 158, 164, 176, 221, 236, 239, 276, 284, 296, 311, 316, 320, 346, 356, 380, 396, 401, 416, 428, 444, 508, 521, 536, 563, 572, 596, 626, 636, 644, 668, 671, 696, 716, 752, 764, 796, 806, 836, 860, 892, 896, 941, 956, 968, 1004, 1046]), [(3, [0, 3, 10, 12, 16, 21, 60, 76]), (10, [0, 143, 286, 429, 572, 715, 858, 1001]), (9, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 264]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 53, 55, 59, 62, 69, 71, 80, 104, 188]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 15, 17, 19, 27, 31, 34, 55, 63, 69, 79, 83, 104, 107, 111, 119, 127, 139, 159, 188, 223, 251, 255, 279, 383, 447, 511, 639, 755, 895])], subDigits 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004 4708 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL7 : gridL7.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH7 : Grid := ⟨10, 1767, (9, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435, 1675]), [(6, [0, 128, 256, 384, 896, 1280]), (0, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309, 1463]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (7, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553, 889, 1113]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (4, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115, 1275])], addDigits 0x2240002180082018002082286a1014c400508a0216232605003600042208000a0333004160327064320409121468800c190e3020e020c980c130505a607648873b0833bce02202181404a9a0c2950c548a021088209b9543b7094e9820ce840227ca0961093a0773c8200c43751a7540ad562f3ad46ab76522564d3c233ebbb4dab1bb67faf27b8db242888cf196d253b2a6d97c5aaa26076705bf898f75c985335a7d18971d3b398f8069bd9bff90962aecf3a821114e7e06cfa4137b9646dffb835d1e133ffcbe792d9a3aed91e1fefe5b3c3861e6aa7b2dd2e32ee2da7fbfcb07dbcfebfb81f4c23fa20e8bfe54a9ff97bdfe9a7125be5f61f2d9bf634ba6fbfbabebccabd67b77b6bd25b7f7b6f6eb3fea4b64bfffb03beff79cbf75b6fdbf8ffbad96f8edd7d304bff367c05ff5f67b37da6bdfbffffdf7adbdb27e379f7be456e9adba4f7fd6bfa7bffbb9ff2f25bfdff7bdffbf9bfba4cbcfefb9d766aafb759effe03eca7dbe39efa6f934ffdb2df0fd3cfbefbfffdff0be752ffc79ebbf8f2f87fff6bf6f7eb6ddedf67bef96fbe5affffebfff3dfb7bffbfcff9fbaf4fdfff6fd6ddf6ffdbbef6df6ffff3afb7fbfedafdefd3fb2efedf7fdaeb76beff6fff7bfdbffe7fdfdf7ffb3fffeeffb7b3fbe5deff73969f77f69ffefbebffbb1ffeba7ff7fbfb7ff7bfff9f4effffebade4efbffecfeeffdffffffb7fcf6fffbfef7ff7df7fffffffdffffe757f9c7fffbfffffffffffeffffb7fbffffcfeffeffebdedbffbfffffffffff8b9f7e7eefffbfffb7fffdbffebffefbfbf5feeeaffffb5df7fbbdfffdeffffd6fbffdfdffffbffbffffbfdfbffed3ffbbeeffffffebfaffbeffd7beb77ffdb2fefbffbf7dfffffffffffbd3ffafe7dffbffbff7fbfff5bffbfdfe5bfff6efffffdfeffdfefffeffedfedfafbcffffbfffffbffffff7fff7fffbffbffffeffcfffffbffefff965ff6dffbffffef7ffbebfffefbeffffbaef7efffbfffffff7fffffffeebfdfbfbffbbfffdbffffffedffffffbeffbdfff97ffeff3fffffffffff77bffffffefffffffdffffffffbfffffffffffbbfbfdffffffffdbbfffeff7fbdfefbfffffffffbff77fffb7ff7efffffff77beffedffcf67dfffffffefe5fefffff7ffffffffffbfffffdbfbfefeff3fffffffdfff7fffffffffff7dfffbffbffffffefffffaff7dfffffffeffffffffffffefbffffffcbfdffdb7dffffefbfffbfffffefbffbfffff9fffffffbfffffff7dff7f2fffff75fbffeefcffffffffffbf4ff3fffbfffffffeffffffffffffffeffefbfffdf7fba7bfdffef7ffffbfffeffbfbfdffffefdefffebffffff3effffe5feff75dffbfffffbfff7fff7feff6ff7d3fff7fbffffeb6ffbfff7ffdfbffeef6dffffffffff7ffedfefbfff7dbedffffedffefffffffbffffbffbefffffbfbfff6ffffffffefdffbef9eff7ffffffaefffffffdffefffbffb6ff7fffffe4ffffffbfffffffffffdbfbbff7efffffefffffefffffefffbfffedffeffffffffbffffffffffebfedffffafffffffffef7ffeffffbfdfeeffdfbfbfebfef74ff9faefff9bffeeffffffbbfff7fffffeeffffcff6ffdbbdf2f67ffffffffffd7fffffffb3df6fdffd77b7fffeffebffbffbfffffffd7bffdffbfffdfaffbffbffffb7ff6dbafff7fb7fffffffffbefb6fb6ebfef3dffd7ffbfffb7daeffffefffffdfffffafffdfffbfffff7fcbffbbfbfebffbfeefffedbffffffefeffe389fffbe9feefffdfff79f7fabfffffccffbfcbfdfecffffefdbffeebfdfbf5e6f7df7fffef3e72ff3fffbbef97fff7b7fb7df7beb7ff4ffffffeffb7efafeeffbff6ffedfeffbdfbff7cfef93effffcffbfbffffdffefffbefd7ccfdf7ffffebff7efbff7ffdfffebfcfafff5fd7b7dbb9bffb7fffcff7f3cdffbedfffbffbbefbff8f86ebdfbf5ce7dfcbf7ffe9e1bafbafdbfe7dbffbf63eddfff7df6ffefdbfb2effed3e9ffdeff3cf7f967da7ffffed3bed7ff7ef5ff6ae7edf7efffbbdef9b7fffdedf7dff7f2d9bebdffef42eeefdf4dabfeff6ff18bf8dfffbdfede6dfb5bbcf2d577bf7bbebdd5effb7b76eeb6f9fad73fd7db5ad9f9f7dff83f37df7dfbbab5b3ebfd9fdbfffea9f9bbc3f77fdd22b359aff57f8bd63a2ef1cfffbfdd25f069ad908f82d2ddbebfc9fff7cf6edee9afbe3b3aeeba03d73bfbd04d419bc9b8bd97647d39bc8383563e49cd7b4a273e7ac4c3eb7a352ae3b6ee381b431fb75a2f82a820c3ca0e11eb8412c1618b6c60a0946cbac91de301a51421880ff841860d309293115ac81c7a69871ec90081bf0921501092da06446145eea520985aa071472c30ca449e620b088302064ae2a7004c9251051011e8120b20852000e4c752c0e50488c900de4441830821248142b24024c941c000382512c818208d04104284024a2301783602 1616 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH7 : gridH7.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R007
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need7 : Fin 14 → ℕ := ![3575, 77, 891, 1, 1, 675, 1, 256, 189, 1, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base7 : Fin 14 → ℕ := ![3575, 41580, 17820, 4, 1, 2700, 4, 34560, 3780, 1, 2700, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels7 : Panels := ⟨1, 540, 957570, [], subDigits 0x4 17304 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1783, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs7 :
    Inputs 5443200000 840 265 1080000 587913 3 1 need7 base7 gridL7 gridH7 panels7 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows7 : panels7.ok gridL7.out gridH7.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected7 : Needed14_7 :=
  bands doneL7 doneH7 inputs7 rows7
    (xs := needed14_7) (by decide +kernel)

end SunCheck14
end

-- Raster14R008
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL8 : Grid := ⟨10, 1121, (0, [0, 7, 28, 41, 83, 101, 119, 153, 193, 218, 245, 263, 281, 308, 313, 353, 371, 393, 413, 425, 441, 479, 497, 518, 533, 553, 560, 593, 633, 641, 665, 668, 693, 713, 749, 761, 793, 803, 833, 857, 889, 893, 938, 953, 965, 1001, 1043, 1073, 1113]), [(10, [0, 143, 286, 429, 572, 715, 858, 1001]), (9, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 297]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 27]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 26, 27, 29, 34, 39, 44, 47, 53, 55, 59, 62, 63]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 17, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 95, 104, 107, 111, 139, 161, 575])], subDigits 0x400440440044155554aafd6a000000097 10808 0x400440440044155554aafd6a00000009700⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL8 : gridL8.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH8 : Grid := ⟨10, 1767, (9, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435, 1675]), [(5, [0, 128, 256, 384, 896, 1280]), (0, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309, 1463]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (7, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553, 889, 1113]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (4, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115, 1275])], addDigits 0x608010001802026204231014602040820002002405002282284810101c0233024344132024003001162a08108e01420821702bc820c306090a7076800613183210a02003d014248962209548153a0c30ad003315802005715264228482820811a060ba4119e93908d8348cf5422a4219508448b2272651449587eacdd48fc6212b487a09c3b03ac63ad3965611f7b29f7bdb829e050264a389215f67e23affeb2d103a2f69ab01783c3e3488b6798c7f187f27563fc64c3f8ce30dc20b3aaa5d3a9135ba0d4d833808eb92f11f730be138134d697b26f3b317b47b44ff6fc55f898b32c2e0d79fe23a63dcedf2d383be2e697baeb6256ae22daeb343feb752abefe1f9f4f45ab7b173bbffdc6a3f9fadf34eba9bb077afde85af1656f5bbaff3ef767fc4fbf2c5f7ddf7e0fbb5fd7b3142aff7f5b9ffaf3eb5fbf63fdea2ecdf13bdbaedb9f75da7b763e9a7e7f9df7faf71fbff7ef3b529fdffdbdbf32f7357ebfd31ffdecfb28fb9d7f973fef37df0fcb77fbfdf9ffef2ffd6b8e637f39fb5bdebbb77ffe7eff8a8e9eeefebaaf7fdaf4dbaaee8ad3f7bfaf7cef93f9bfe7dffffffb53dffcbfefe9fefbffa5fbdb7efdbfedfbfff35faffff7ff85ebefff3ff1ffff7fb73dddeffff1bfbfff56fbbf2fcfffbf2db9ebffe3f47fbffffbfef7e9ed78b7bf37cd7f02f7bf2ef9fbf3babee3fd96f5fffd7fcd9bd6fbbffdb9ffeffcfff6fbfbb7ffefbdfffebfb4ecf6bfbbfe7ff7cfaffcbfa7e7faddbffeef6bbeef6d6ff9fefeff7fbbdf3c6ff7ffffdff5eefb9acff7efbbffbfffefeff8fa76bd73fdd6fbff7ff3ffbebbfd9effffb7fbffbfffffffffff6fdeffee7f7beffbfff8eefd7ffbffbfff6fffdfffffeffbfe4fbffef7ddfff7fbf7fdfdf9f7fbfffebfefbb7ebfffeefbfeefffffefb63fffffdfffcfbfefffff3bfffafffffffffbdf3fdfffffbffefffffffbbeff6fffffffff9ffcf7f7ffbfffeffffffffb76feffefffffffebffbffffffffffffff7bfd7ffe5ff7fffdfffffffad6ffffeffbfffeffffdedf7fffefff7ff7bf7bf7fffffefafffffffefdfffffffffbffffdffbffffffffffffffffffffffffffefffeefffffefbffffffffb7efffffdffffefffdbfbfffefbfffffbf7feffffffffffffffdffffefefffff7ffdffefffffff7eff6bfbbffffedfffffffdfffffffffffffffffffffeeffff6fff7effdfffffffffdffffbffffffb7fffff9fff7bffd7ffff7efffffffe7fbffbfffdeffefffffffff7fffffbfffffff7ffff7ffffffffbfdf7bfffffffffffffeffefffffffbaffffdffffffffffffff7ffeffffefffffdffffffffffffffffffffffff9fffffffffffffffdfffff6fffffff7ffbdffffbfffffbff7fbffffffffffff7ffffffeffffbffffbfffffffeffefffcf7bfdfffffffffffffffffffefff7effb7effffff7fffdffffdfffbffffffffffffffbf79fffbffffffffefdfe7fffffffffffffffbfbfff5fbfffff7ffffffbfdfffffffffffffffe7dffffbffffffbffffeff7bfffdfffffffffffffbffbf7bbffff9fe7ffff7f7ffffffdfdebeffeffffffffff7ffffffffff7fffffffffffffffffff7ffffffffffffffffbabffffefbf6bbffdfeffeffffdffffdefeffcf5ffeeffff6fdfa7ffffffebfffbffffffffffbfafffffaf7fffffffffffff7bffeffafffffffdefffffbfffefffffffeffffffff7f97fffbbeff7fbfbfffffbffdfffffffffffffffeffeffaeeefbffffffdfffffffdefffeffeddcbffffafeffefefffeafdfffffedab9fbef7fefffedffbfffbfffff7bfeffdf7bfbcffffeffffdfdffffff7a3ffebfffffffffff4ffffffffeafeffbe5afbfffffeffffadeffefe7aefffbeffeefff7ebffe7def6ffb7fefffff9cf6ff7fbfffffbffefefdebbfd756ffffffbffbfbfbfdefffffffffefbfb6f8fffffffefbffefffdebfdfffebdffff5fff3fdbffbbfe9fa7ff8ff77dfffffffefcef3ffffa7bfe6ffabd9bf7efdebffefffbbded9f7efbcfd739ffdf8dcfffdff5c5ffffbf757ed7efefff7ff6efdbdfbffeee3ffde6fffbdffab7beafbbfb7bbdf5fce99dfbeeaffe79fd9f7fdf5afdf7f38ee79ff9ed7d7f3ff9b7bc5fafff83ff7fd7fe9aa35ddcf7dff9aeffeecf89bf757bfe7d8d9f1b33793dbfd3ebff9fff79ecadf3027bdb3ffef92d1533eeb899fb752cc79e90f696cb3aec7b22b30d87f78af7bfa3ed7e72f7e9501e6f64ee9dbc36925f6dd8cf838ead80e9398e63398631fda6aa8964ef3691aa701e70669492ff865862f30aa9b886cea1d3b190798898881a908272010035b0c4d51e4cced4c985aa671667800d2c88c664941a3062a0ac2bf206d9e701c5413ec320b878604c860c740c0a50589c9105c5c49a2082100a586b240040dc1c000fe2302c119200d044002c460c8230068960410080062a42010e210124200113080022840100c0101040080c28042000820208010a023000010000500001800002920000000000010040800820000000000410120000000084000042020000000800800010400000002000001080000000000400000000080000000080420040280000000000004000002000000000000000000000000000000000000000000000000000000000000000000000000000004 344 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH8 : gridH8.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R008
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need8 : Fin 14 → ℕ := ![3575, 77, 891, 1, 1, 675, 256, 1, 189, 1, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base8 : Fin 14 → ℕ := ![3575, 41580, 17820, 7, 1, 2700, 34560, 1, 3780, 1, 2700, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels8 : Panels := ⟨1, 540, 957561, [], subDigits 0x8 17280 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff77f77ff77d55556aa052bffffffed20000000000000000000000000000000000000, [1773, 1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792]), (0x8008808800882aaaa955fad400000012dfffffffffffffffffffffffffffffffffffff, [1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs8 :
    Inputs 5443200000 840 370 1080000 553354 3 1 need8 base8 gridL8 gridH8 panels8 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows8 : panels8.ok gridL8.out gridH8.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected8 : Needed14_8 :=
  bands doneL8 doneH8 inputs8 rows8
    (xs := needed14_8) (by decide +kernel)

end SunCheck14
end

-- Raster14R009
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL9 : Grid := ⟨12, 1339, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 35, 39, 44, 47, 49, 53, 55, 59, 62, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 449, 479, 511, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 809, 895, 944, 971, 1007, 1079, 1151]), [(0, [0, 1001]), (4, [0, 1, 2, 3, 4, 9, 14, 15, 17, 19, 23, 26, 29, 34, 35, 39, 41, 44, 71, 215]), (1, [0, 11, 22, 33, 44, 88, 99, 121, 154, 187, 209, 220, 253, 264, 286, 297, 341, 374, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 26, 27, 29, 31, 34, 39, 41, 44, 55, 62, 63, 69, 79, 80, 104, 111, 134, 188, 191, 314, 359]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1177, 1221])], subDigits 0x1 15660 0x141000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL9 : gridL9.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH9 : Grid := ⟨9, 1841, (1, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435, 1675]), [(4, [0, 128, 256, 384, 896]), (0, [0, 33, 99, 132, 198, 231, 429, 495, 627, 891, 1023, 1122, 1287]), (6, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115, 1275]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287, 1815]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 203, 217, 273, 329, 413, 441, 553, 665]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639])], subDigits 0x14001012041884000806000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100400404000000000001014044000240041104004004040040100004024460040e874601416c64424624054c45160c4626c11677a23c896447c666c356ce5fcff6e6e56f6f5bb5ce776e5edc64ef7e3794f7a6ffe6d7e7f7eedf6f7f9f6b5fffff7fff7ffedff5ffffff7faeffefffedfffffffefffdffffffefeffffefffeffffffdfffffeff7ffffffffdffffffffffff7ffffefffffffffffdffffffffffffffeffffffffffffffffdffffffffffeffffffffffffffffffffdffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 10976 0x400000000000400000000000000000000000000000000000000000000000010001000000000000000000400000400400000000000000000000000000000004040204000000000400000000140000000014000000000400400b401494102000001021041040001000028401200002420500610044c464440410164146561074110f43061235090712500d0000413427484244051547061240084610605a96740471f545991e7455117d855692f3777c59845bd65fc53d5b7449c45f259ff66b6bc7fef48b77fff83f7f8dff9736bffefbbff79d5dfffb77bf7ffdf3ffef4fff56dedffffaffe77ffffdf7fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH9 : gridH9.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R009
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need9 : Fin 14 → ℕ := ![1001, 11, 891, 25, 1, 27, 256, 7, 675, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base9 : Fin 14 → ℕ := ![1001, 11, 17820, 2700, 1, 540, 34560, 3780, 2700, 1, 1, 17820, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels9 : Panels := ⟨1, 540, 1988280, [], subDigits 0x8 18244 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebf, [3683, 3684, 3685, 3686, 3687, 3688, 3689, 3690, 3691, 3692, 3693, 3694, 3695, 3696, 3697, 3698, 3699, 3700, 3701, 3702, 3703, 3704, 3705, 3706, 3707, 3708, 3709, 3710]), (0x140, [3684, 3685, 3686, 3687, 3688, 3689, 3690, 3691, 3692, 3693, 3694, 3695, 3696, 3697, 3698, 3699, 3700, 3701, 3702, 3703, 3704, 3705, 3706, 3707, 3708, 3709, 3710])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs9 :
    Inputs 5443200000 840 322 1080000 544521 0 2 need9 base9 gridL9 gridH9 panels9 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows9 : panels9.ok gridL9.out gridH9.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected9 : Needed14_9 :=
  bands doneL9 doneH9 inputs9 rows9
    (xs := needed14_9) (by decide +kernel)

end SunCheck14
end

-- Raster14R010
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL10 : Grid := ⟨13, 1415, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 647, 674, 699, 719, 767, 799, 839, 863, 895, 899, 944, 959, 971, 1049, 1119, 1199]), [(2, [0, 891]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 359, 377, 383, 399, 404, 431, 447, 449, 479, 524, 539, 566, 575, 599, 639, 647, 671, 674, 755, 767, 799, 809, 839, 959, 1079, 1119]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 629, 647, 671, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1079])], subDigits 0x10000000000000000400000000020000000000000200000000000400000000000000000000000000040000800000000000400000000000000000000000000000000000000000000000000000000400000000000000000000000102000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000008000000000000000000000000000010000000000000000000010000000000100000000200410000010000000800000000000000020000140000800000010100000000008510000000110000010500000000410100110000000002500151100539104500120401414424544910111564d15195500530000080001000000480000002014000000000000010001000001040000000400000000000010000800000000000420000040000000004000080000400000000000000000000000100000000080040020000050800000001000002002000002002004000000000001010001010001040000000400400000000010000800000000000020000440000806004000080008800000400000018400008000402000000080004420804050a0ffffffeffffffffdfffffdffdffbfffffffffffefefffefefffefffffffffbffbfffffffffffffffffffffffffffdffffbbffffffdffbffff7ffffffffffbfffffffffffffffffbfdfffffff7fffbbffffbfaf7fd9abdc9b6ba7c8aeb8f88b3ac89a93d189b89a9998bc989991889d8888888888c8222288004000001000000000000000040000000200000000801000000040000000000000000440200040000004440000400400f9abdc1b7aa7e8beb8fc8bbae89ed2d189b89ab999bc9b9990899d8c98988c88c8223ad9044000091000041050002080045010099600000009a518911112531184518d22409414426544d101d1574d15d95554f3ffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7fffffffffffffffffffffffffffffffff7fbfffffffffff77fffffffffffff7fffff7fffffffffffffffffffff7fffffdf2000009410012012400402800000410402090021010102010100040410100400400018550414000510000410500410810454188996000400012588d51112539584518d22409414524544910155574d15dd5510f3265423f4955837d1470776c517616d2e76476567664366666f7666777777777777dddd77fffffff7ffffffffffffdffffffffffffdfffffff77feffffffffffffffffffffffffbffdfffffff7fffffffffffbfffd9fffd4b6ee7ec6efdfd997fecde9ad1edbcbbbdd9fdfd99d89ddfc9ac88cdc8c92bae8841b05068a4140904a824a40860c0044c468c4804cc881cc020a000001202b08102a006193002201096000022842171a4ffffff6beffeffeffffbfd7ffffffefffff7fffffffefffffeffffffefeffbffffffffaefffffffeffffffefaffffffffbefeffeefffffffffdaffeaeeffac6efbaffedfbfebefbdbabb6efeeea9b6eae6aaffacffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffbfff7fffffffffffffffbfffffffffffffffffffffffefffffffffffffffdfffffef7fffffffffffffdfffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffeffffffffffeffffffffdfffffffffffffffffffffffffffffffffffffffbffff8 7192 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfffd7ebeeffdfedb7fb7d7fffefbffbfdfeffcefefebdfff7fffbfbefeffbffb7ffe7aafbabfff2fffffbefaffbef7efbabe7766bffbbfffeda772eeeedacea7bae76ddbf6befadbabb6efeaaa9b6ca22aaef0c0000080001000000080000000010000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000001000000000000000000000400400000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000010802000081010002012000482800010400000000030010002000000040410100000080010510450000110000410500000800410100994000000012508911112531184418d22409410424544910151564d15d9550073f92bf49f7a87e8acf0fc8bbac88a92d58bb99ab998b8d8989888998898988c88c8222add0014000510000410100410010454188910000400002588d11100531584408120409410524544d10155524d35dd5514f3f92bdc1b7a86e8acb8f88bbac89a92d189b09ab898b89898908899889898888888222ad90000000110000010100000000010100914000000012508911110131104418120409414424544d10155564d15d9550473fffffffffeffdfffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffff77fffffffffffff77fffffffffffff7fffff7fffffffffffffffffffffffffffdf51f475417461647e6d6513f56c44d941e49ca125d14d67915995df453490c940c10994d145a05061b4140914f820a4886490144dd68c4804cdad1cd131b253111653bda342b4165b7546f11187574d371d74617726d0236491781753070374c537256c2e76476547674767676e7766777777777777dddd78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL10 : gridL10.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH10 : Grid := ⟨11, 1536, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 253, 264, 286, 319, 385, 429, 484, 517, 539, 583, 649, 814, 869, 880, 1045, 1089, 1177, 1309, 1474]), [(6, [0, 16, 32, 64, 112, 192, 208, 352, 592]), (4, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441]), (7, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441, 891]), (3, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 235, 265, 355, 400]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 781, 814, 869, 979, 1045, 1089, 1177, 1309]), (8, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 235, 265, 355, 400, 535, 1075])], subDigits 0x8a4024c044a54a0d0490c50c58a08e3aad26d269ab96b868c4cd6cd5e934b37746b46b6fb7f837b6d9efbb5bb1bb99b5aadb7df7cf2d9afde7feffef9ffbafd7fd6ff7fb3ef7fffdf7db7fffebf6bbebffbf79ff9fcbfdfedffd9fdffdbbdb7ffbdfefffffffffffefbfffffdffdffffff7ff7ff7effff7ff7ffffbffbffbffbffbffbffbffbfdffdffdfffbffffdf7ffbfffffeffeffeffefffff7fffffffffff7fffffffffffffbfffffc 14620 0x4000000000000000000000000000000000000000000000000000400000000004004100004000004120001000020000204000000500080000000000000104040c0080088000080000400000020000018000000400000006420880008000002000100400040200040080090400100442814090805045c004f2720544422400192c861824d23e005fb90534ff849aa1315dc30d55d07016ddaf016cddb4eabdb8ed3b9fdbffb1fbdffb7dcffddff1ffddffbffdbffffffffeffefffdffffffffffffffffffffffffffffffffffffffffffffffffff9fffffcbffdff5ffc9f6fff4bfeff25df4ff2ef25ff65f2effadf76f97ffaffb7fd40000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH10 : gridH10.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R010
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need10 : Fin 14 → ℕ := ![143, 11, 891, 1, 35, 27, 1, 256, 27, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base10 : Fin 14 → ℕ := ![143, 7392, 891, 1, 3360, 6048, 1, 5376, 6048, 3360, 1, 6237, 7392, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels10 : Panels := ⟨1, 672, 1032192, [], subDigits 0x2 17544 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x800000000000000000000001000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1539, 1541, 1542, 1543, 1545, 1546, 1548, 1551, 1552, 1553, 1556]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1539, 1542, 1543, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1556]), (0x1000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1539, 1542, 1543, 1545, 1546, 1548, 1550, 1552, 1553, 1554, 1555, 1556]), (0x400000400000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1539, 1542, 1543, 1546, 1548, 1549, 1550, 1551, 1553, 1556]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1544, 1545, 1549, 1550, 1551, 1552, 1557]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1544, 1546, 1548, 1549, 1550, 1551, 1552, 1553, 1556]), (0xd92bd40b6a86c82cb0f8893ac88a92d189b09a9898b89898908899888888888888222288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1546, 1547, 1548, 1549, 1550, 1553, 1554, 1555, 1556]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1546, 1547, 1548, 1549, 1551, 1553, 1554, 1555, 1556]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1546, 1549, 1550, 1551, 1552, 1553, 1556, 1558]), (0x8000000000008000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1545, 1546, 1547, 1548, 1549, 1553, 1554, 1555, 1556]), (0x40201000000000000000000000000000000000004000400040000000000001001000408000000040000008000000000040000000000000000000000000000000000000000, [1537, 1539, 1541, 1542, 1543, 1544, 1546, 1548, 1549, 1551, 1553, 1556]), (0x600022080181301020264001321242a1042444226020066266220324367323736d44122ba0baf924bebf2eb07db4b769b2be3322973b3fb3252632ace4dac6a69ac425cbd4be9a48ab90eee28a8b2c8228a8a08, [1537, 1539, 1541, 1542, 1543, 1546, 1547, 1548, 1549, 1551, 1553, 1556]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000800000000000000000000000000000000000000000, [1537, 1539, 1541, 1542, 1543, 1546, 1548, 1551, 1552, 1553, 1556, 1559]), (0x40000000000000000000000000000000000000000008000000000000000000000000000000000000000, [1537, 1539, 1542, 1543, 1544, 1545, 1546, 1548, 1549, 1551, 1552, 1553, 1556]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1542, 1543, 1544, 1545, 1546, 1548, 1549, 1551, 1553, 1555, 1556]), (0x800000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1542, 1543, 1544, 1545, 1546, 1549, 1551, 1552, 1553, 1556]), (0x1000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1542, 1543, 1544, 1545, 1546, 1550, 1551, 1552, 1553, 1556]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000040000000, [1537, 1542, 1543, 1544, 1546, 1547, 1548, 1549, 1551, 1552, 1553, 1554, 1556]), (0x400, [1537, 1542, 1543, 1546, 1547, 1548, 1549, 1551, 1553, 1554, 1555, 1556]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1540, 1545, 1546, 1547, 1548, 1549, 1553, 1555, 1556, 1558]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1542, 1543, 1544, 1545, 1546, 1547, 1551, 1552, 1553, 1554]), (0x200400000000000000000100000100000000000000000000000000000000000000002000000000000000000008000000000000000000000000000000000000008000000000004000, [1539, 1540, 1541, 1542, 1543, 1545, 1547, 1548, 1549, 1550, 1553, 1557, 1558]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1540, 1542, 1543, 1544, 1545, 1547, 1548, 1549, 1550, 1552, 1553, 1557]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1540, 1542, 1547, 1548, 1549, 1550, 1552, 1556, 1557, 1558]), (0x10000000000000000000000000000000000000, [1539, 1541, 1542, 1543, 1544, 1545, 1546, 1548, 1551, 1552, 1553, 1554, 1556]), (0x2000000000, [1539, 1541, 1542, 1543, 1544, 1545, 1546, 1549, 1550, 1551, 1553, 1556, 1557, 1562]), (0x4000000, [1539, 1541, 1542, 1543, 1544, 1546, 1548, 1549, 1550, 1551, 1553, 1556]), (0x1000000000000, [1539, 1541, 1542, 1543, 1545, 1546, 1547, 1548, 1549, 1551, 1553, 1554, 1556]), (0x500140004004400501104504000800640421044040240040144241240041400109840041a05060a4140904a820840860800444408c0804c408040020a000001202308102200209100220100200000200202104, [1539, 1541, 1542, 1543, 1546, 1547, 1548, 1549, 1550, 1551, 1553, 1556]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1541, 1542, 1543, 1546, 1547, 1548, 1549, 1550, 1553, 1556, 1560]), (0x40000000000000000200000000040000000000001000040000000000000000000080000000008000000000000000000200000000080200000000000000000000000000000000, [1539, 1542, 1543, 1544, 1545, 1546, 1548, 1549, 1551, 1552, 1553, 1554, 1556]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1542, 1543, 1544, 1545, 1546, 1548, 1551, 1552, 1553, 1554, 1556]), (0x40000000000000000000000000000000000, [1539, 1542, 1543, 1545, 1546, 1547, 1548, 1549, 1551, 1552, 1553, 1554, 1556]), (0x400000000000000000000000000000000000000000000000000000000000, [1540, 1541, 1542, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1553, 1558]), (0x1000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000, [1540, 1541, 1542, 1543, 1545, 1546, 1547, 1548, 1549, 1550, 1552, 1553, 1555]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1540, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1555]), (0x200000000000000000000000, [1540, 1542, 1543, 1545, 1546, 1547, 1548, 1549, 1550, 1553, 1555, 1561]), (0x8000000020000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000801000000000000000000000000400000000000000000000000000, [1540, 1542, 1543, 1546, 1547, 1548, 1549, 1550, 1553, 1555, 1556]), (0x20000000000000000000000000000000000000004000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1541, 1542, 1543, 1544, 1547, 1548, 1549, 1550, 1551, 1553, 1556]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1541, 1542, 1543, 1544, 1547, 1548, 1549, 1550, 1551, 1556, 1559]), (0x1000000001000000000000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1551, 1552, 1553, 1554, 1556]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040000000000000000040000000000000400000400000, [1542, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554]), (0x1000000000000080000000000000000000000000000000001010000000000051000000010000001010000000001010011000000000250011110013110440012040141002454491010152091519140053, [1542, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554, 1556]), (0x40000000000000000000000010000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1547, 1550, 1551, 1552, 1553, 1556]), (0x1000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1548, 1549, 1551, 1552, 1553, 1554, 1556, 1562]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000010000, [1542, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1556]), (0x80400000000000880000000000000800000800000000000000000000080000020, [1542, 1543, 1544, 1545, 1548, 1549, 1550, 1551, 1552, 1557]), (0x400000000000000, [1542, 1543, 1544, 1546, 1548, 1549, 1550, 1551, 1552, 1553, 1556]), (0x1000000000000000000000000000000000000000000000000000000000000000000040000000000000000000, [1542, 1543, 1545, 1546, 1547, 1548, 1549, 1551, 1553, 1554, 1555, 1556]), (0x40000000000, [1542, 1543, 1545, 1546, 1547, 1549, 1551, 1552, 1553, 1554, 1555, 1559]), (0x4000000000000, [1542, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554, 1559]), (0x100000000000000000000040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1543, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554]), (0x4000000000000000000000000000000000000000000000000000000000000000001080, [1543, 1544, 1545, 1546, 1547, 1549, 1551, 1552, 1553, 1554])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs10 :
    Inputs 5443200000 840 241 1080000 328299 0 1 need10 base10 gridL10 gridH10 panels10 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows10 : panels10.ok gridL10.out gridH10.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected10 : Needed14_10 :=
  bands doneL10 doneH10 inputs10 rows10
    (xs := needed14_10) (by decide +kernel)

end SunCheck14
end

-- Raster14R011
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL11 : Grid := ⟨13, 1415, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 629, 671, 674, 699, 755, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1049, 1079, 1199, 1214]), [(2, [0, 891]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 359, 377, 383, 399, 404, 431, 447, 449, 479, 503, 524, 539, 566, 575, 647, 671, 674, 799, 809, 839, 899, 959, 1079, 1119]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 485, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 674, 699, 755, 767, 799, 809, 863, 899, 944, 959, 971, 1007, 1049, 1119, 1133, 1199, 1295])], subDigits 0x11444411111111111198118919191d191d591d918bc94b135cd13f1f3517e176d93bf49b557979d4b3df3f177779bfe76dbff3bc7ef31797ff7ff2fbded74f4cdfefced001000800000020000000100000000800000000000000000000000000000000000000000000001000000000000000000000040100000000000000000000000000000000000000000000000000010000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200800200000800000000000000a000200000010282000000200a0020200000008000800004000000000000000108080400000000100200030000200008800004000000000000000000000000000001000a0000a000800200000000000000000800200000000000000200000000000020200000808000000000000000000000000008000000000000000200000000000008020004000000000000800000000000200000000000000010000820000000000000000000000000000000000000000000000000800000000000000000800000000000000000000000000000000000000000000000040020000004000000200040000000000000000000000fff7ffdfffffffffffffffffeff5ffffffffffffdfddfffffdff7ffdfffffffff7ffffffffffffffffffffffffff7fffbffffffffeffdffffffffdffff7fffffffffffffffffffffffffffffffffffffff5ffff70101000208005400108001019308000000400002608200400240900109002c00206804000040410040000042082400c04000401203080c0030400a00a00844038080004050000a88840020802230800000a0000adfffffff7fdfbfffefffffff7fffffffffffffdffffffffffffddfff7dfffff7ffbff7fffdbfffffbfffdfffffffff7ffffffffeffffffffdfbdfffffff7ffffbf7ffffffffffffffffffffffddfbfffffffffffffffffffffffeffffffffffffeffffffffffffffff7fffffffffeffff7fffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffff7fffff6ffffffffffffffffffffffffffffffeffffdfffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffff7fffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffbbffeffffffffdfffffffffffffffffffffffdffffffffffffffdfbfffffffbfffffbfffffffffffff7fffffffffffffffffdfbff7fffff7ffffff7ffffffffffdffffffffffffdfffffffffffffffeffffffffffdffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffeffffffdffffffffffffffffeffffdffffa9ffcfffffffecffff7ffeebbb9eee6ceeeeece66ee76e6e46264e2a6a26e70b6b4e8a32ec0e0c3e8168906c00b60aa848629480040e88800400890400843810c606800820d042128b1b32010312dff7ff5fffff7ffffffffffffff5ffffffffffefd7dfffffffffdffdfdfffffff7fffffffff7ffffffffffffffef7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffeebbbbeeeeeeeeeeee6fee76e6e6e2e6e6a6e26e74b6b4eca32ec0e2cbe81e8d26c40b64ba86862b4c20e0e8888440189a400c43810ce86801820d042328b1b32a1031afffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffeffffffffffffdff 6712 0x800004000000000000000000080000000000000000020000000000800000000000000000000000000000000000000000000000000000000100000000000000000000000002000000000000010000000000800000400020000000000000000000000000000004000200000020000000000014020000000000000000020000200000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040020000004000000000040000000000000000000000fee7ffdd7fdfe9ffffffffff6ef5ff7fffffffffdf5dfffffdff4ffd77ffdffff7fff3fffdbfffffffffdfffdfff7f7fbfffbffffeffd7ffdffffdff7f77bffcffffffbffffff57ffbeffffffdffffffff5ffff7210900a20800d40010000101020a000200400012682200400240b00203002c00286804000040410040000042083480c0400040120308040020400a00208844038080004040000a08840000802030801000a00008dfeffffd7fdf39ffef7fffff7cffff7fffffffdfff7ffffffdfddffe7ffff7f7dfbff7fffdb7ffffbfffdfffffffff7fffffbffeffffd7ffdfbdf7ff7ff7bffdff5fffbfeffff7fffbffffffffdfbfffffffffffdfffffffffffafffef7ffffffef7ffffffffffcfff7ffffffffdeffefdfffff7ffbffbffffbfffffbfffffffffefff7ffffffffeffffffffdfbdfffffff7fffebf7fffffefffffffffffffffffdfbfefffffffffffffffffffffebffdf7fffff6fffffffffffffdffffdfffffdffeffeffffdffffffff3fffdffffffffffffffdf7ffffffdffbfffbffff7fffffdffff7fffdffebfdfffffeffff77fffeffffffdffffffffffffffdfffffff7ffffbffffffffffefffffffffffffffd7fdffffffffdffffdffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL11 : gridL11.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH11 : Grid := ⟨11, 1536, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 286, 319, 341, 429, 484, 539, 583, 649, 781, 814, 869, 880, 979, 1045, 1089, 1177, 1309, 1474]), [(5, [0, 16, 32, 64, 112, 192, 208, 352, 592]), (4, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351]), (7, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 711, 891]), (3, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 235, 265, 355, 400, 535]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 165, 429, 814, 979, 1045, 1089, 1177, 1309, 1474]), (8, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 235, 265, 355, 400, 535, 715, 805, 1075])], subDigits 0x68024014002c12209401160b200b611601a08b601005a00120d800a008005800000c00000000000000000000000000000000000000000000000000800100100004000048004008800e008801882400840e400480c4691c48551a48992fe14892fe3e8aa9e788ae6f54dbc01a6bec40bff0769b7cf3d96cfffb77bbabf6361bff8bbebfdedfafd7bbfefffbedffdffbfff7fbfffbfeffff7fffffdfffddf7b3fffffffbffffffcffffff7ffffffbffffdffffddffdff9fbfbeffffffffffffffdffebffffffbf7ffff7fffeffff6fbfffffbfffefbffbffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffc 14640 0x400000400000000000002000000000002000010010010010000004002080000400080080080400400400400400400400400002002000102002002000000800800000410000000000010084002484480080c80090080580c00c20400504520500002482080002106402012802814400c10010030814c961820824954a4cc44e44a4410c92427c0241253a53a2265a6d0a99299b9d3c52c54d3693695471df5cb9eb9edbe9f5ab5bbf9b7fb5dffffeff5dfddfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffcbfffff5dffdf6cbfcbff5ff5df2ef2eff75f65ff2ffaeff6f977dfffbaffbffd77ff7fc000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH11 : gridH11.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R011
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need11 : Fin 14 → ℕ := ![143, 11, 891, 1, 35, 27, 256, 1, 27, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base11 : Fin 14 → ℕ := ![143, 7392, 891, 1, 3360, 6048, 5376, 1, 6048, 3360, 1, 6237, 7392, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels11 : Panels := ⟨1, 672, 1032192, [], subDigits 0x2 17588 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1537, 1540, 1541, 1543, 1544, 1545, 1546, 1547, 1550, 1553, 1554]), (0x40000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1537, 1541, 1543, 1544, 1545, 1546, 1547, 1550, 1553, 1554]), (0x200000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1538, 1543, 1544, 1545, 1546, 1547, 1551, 1552, 1553]), (0x8000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1544, 1545, 1546, 1549, 1550, 1551, 1552, 1553]), (0x28020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1543, 1544, 1545, 1546, 1547, 1550, 1551, 1552, 1553, 1554]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000, [1537, 1538, 1539, 1540, 1542, 1544, 1545, 1546, 1547, 1548]), (0x4000000000000000000000000000000000000000, [1537, 1538, 1540, 1542, 1544, 1545, 1546, 1548, 1550, 1551, 1556, 1559]), (0x100000000000000000000000000000000000000010000000000000000400000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000, [1537, 1538, 1541, 1542, 1544, 1545, 1546, 1547, 1548, 1551, 1554, 1555]), (0x800000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000, [1537, 1538, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1551, 1554]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1540, 1541, 1542, 1544, 1545, 1546, 1547, 1548, 1549, 1550]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1540, 1541, 1543, 1545, 1546, 1547, 1548, 1549, 1551, 1553, 1556]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1554]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000, [1537, 1540, 1541, 1544, 1545, 1546, 1547, 1549, 1551, 1553, 1555]), (0x80000000000800000000000000000000800000000000000000000000000, [1537, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1551, 1553, 1554]), (0x80000000000000000000000000, [1537, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1553, 1554, 1555]), (0x20000000000000000000000000000000000000000000000000000000001000000000000000000000, [1537, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1553, 1554, 1562]), (0x40000000000000000000000000000000000000000000000000000000000000000000, [1537, 1541, 1543, 1544, 1546, 1548, 1550, 1551, 1553, 1554, 1561]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000800000020000000000000000000000000020000000000000000000000000000000000000000000, [1537, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1554]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1539, 1540, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553]), (0x10000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1539, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1554]), (0x400010000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000400000000000000000000000000000000000000000000000000000, [1538, 1539, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1555, 1556]), (0x4000000000000000000080000000000000000020000000000800000000000000000000000000000000000000000000, [1538, 1539, 1542, 1543, 1545, 1546, 1547, 1548, 1550, 1552, 1555, 1556]), (0x10000000000000000000000000000000000000000000000000000400000000000, [1538, 1542, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553]), (0x100000000000000000000000000000000000000000000000000000000000000000001000000000, [1538, 1542, 1543, 1544, 1545, 1549, 1550, 1551, 1552, 1554, 1562]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1543, 1544, 1545, 1546, 1547, 1550, 1551, 1552, 1553]), (0x1000000000020000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1540, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1553, 1554, 1561]), (0x20000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000, [1539, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1554, 1556]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1554]), (0x200000000000000000000020000000000000000000000000000000000000, [1539, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554]), (0x4000000000000000000000000000000000000000000000000000000000000000, [1540, 1544, 1545, 1546, 1547, 1548, 1550, 1551, 1552, 1553, 1554, 1556]), (0x200000000000000000000000000, [1541, 1542, 1543, 1544, 1546, 1547, 1548, 1549, 1550, 1552, 1554, 1556]), (0x10000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1541, 1542, 1543, 1544, 1546, 1548, 1549, 1550, 1551, 1552, 1554]), (0x20000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000100000000000200000040020000004000000000040000000000000000a00008, [1541, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1554]), (0x400000000000000000000000000000000000000000000000000000000000000080000000000000000000000020000000000000, [1542, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1555, 1556, 1562]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1562]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1549, 1550, 1551, 1552, 1553]), (0x10000000000000000000000000000000000000000000000000000002, [1542, 1543, 1544, 1545, 1548, 1549, 1550, 1551, 1552, 1553, 1554]), (0x100000000000000000000000000000000000000000000000000000001000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000, [1542, 1543, 1544, 1545, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1561]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1549, 1550, 1551, 1552, 1553, 1554, 1562]), (0x800a00000800000000000000a00000000001000200000000000020000000008000000000000000000000000008000000000000000000000000000008000000000000000000000000000000000000000000000, [1543, 1544, 1545, 1546, 1547, 1550, 1551, 1552, 1553, 1554]), (0xdee7ff5d7fdf29ffcf7ffeff6cf5ff7fffffffcfd75dfffffdfd4ffc75ffd7f7d7bff3fffdb7feffbfffdfffdf6f7f7fbdffbfeebeffd7ffcfbdf5ff7f779ffcbf5fffbfeffff57ffbefdffffdcfbfefff5ffff5, [1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1554]), (0x20000000000000000000, [1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554, 1555])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs11 :
    Inputs 5443200000 840 346 1080000 322924 0 1 need11 base11 gridL11 gridH11 panels11 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows11 : panels11.ok gridL11.out gridH11.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected11 : Needed14_11 :=
  bands doneL11 doneH11 inputs11 rows11
    (xs := needed14_11) (by decide +kernel)

end SunCheck14
end

-- Raster14R012
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL12 : Grid := ⟨10, 1188, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 39, 41, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 449, 485, 503, 511, 524, 539, 566, 575, 599, 639, 647, 671, 674, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1079, 1119, 1133, 1151]), [(0, [0, 1001]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 20, 23, 26, 29, 31, 34, 35, 39, 41, 44, 47, 53, 62, 80, 89, 104, 134, 139, 179, 188, 209, 215, 223, 242, 287, 314, 377, 404, 485, 511, 539, 566, 629, 944, 1079, 1133]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 29, 31, 34, 35, 39, 41, 49, 55, 62, 63, 71, 79, 80, 99, 104, 111, 119, 125, 127, 134, 139, 159, 161, 167, 174, 179, 188, 199, 209, 223, 224, 239, 255, 279, 314, 319, 323, 349, 377, 383, 404, 419, 431, 447, 503, 524, 539, 559, 566, 575, 599, 674, 699, 755, 767, 799, 839, 863, 895, 899, 959, 1007, 1133, 1151]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 19, 20, 26, 27, 29, 31, 34, 35, 39, 44, 47, 53, 55, 59, 62, 69, 71, 79, 80, 83, 104, 107, 111, 119, 127, 134, 139, 143, 159, 167, 179, 188, 191, 209, 223, 239, 242, 269, 279, 287, 314, 319, 323, 377, 404, 419, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151])], addDigits 0x2e52aaaefbfffffbeffefbfbbffbfbbeffebfffbffbffbfffeffebfffff9bffba4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000400000000000000000000000000000000000004000400400000000000400000010010400000000000004000000000400010004000006400000126ffffffbfbfeffeffeefffbfffeffefbffbfffeffffffffeffffbffbf400040040401000000040000001001040440000441000400000040040001001400000040001011000000000000000000000000000000040000000000000000000000000000040000000001000000000000000000000040040000000000000000000001000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000040001000000001000000000bfffbefbfbfeffeffffbfffffbeffefbfbbffbfbbefffbfffbffbffbfffeffebffffffbfffefeefbffbffbefffffffbefbfebffffffffffffffbfffefaffbffaffbefbebfffbffbfffffffffffbffffffeffefbfffffffffefffbfffffffffbfffefffbffffffbfffffeffbfffffbeffffffffefbfffffffffffffffffffffefeffbefbffbffbe0000000000010000010000000000000000000000000000000000000000000000000000000000000000000000010010000000000010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000026bffbfffeffeffefbffbfebfffeffffbffbffbeffefaffbffafffeffe0000b80bfbd1ad55510000000400000000000400010010000400000000000000000000000400000400400010010010400001400010000000000400010500410500010014000b90fffd0ad4550040000041001040440000401001400040040040001000400000040040011000000000000000001000040000000000000000000000000000040040000001000000001000000000040000000000040001000000040000000000000000000000000000000000040401001001100040001001040000001000000000000040040bfff07f 4832 0x4b6c940040041400000040140100000001040040041001050041050001001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff9fffffffd900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL12 : gridL12.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH12 : Grid := ⟨11, 1887, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 187, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573, 1749]), [(1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891]), (7, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 869, 913, 1144, 1221, 1309, 1375, 1397, 1529, 1573, 1749]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 275, 310, 315]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 223, 895])], subDigits 0xc718a45799cf779e6ef9d9f7f1f53fd5fe6fdf7f5bfffdffeffdd7ffddfff9df77fdde7fdfffffdecf7fdfefe7bffff779dffff7ffffff7fdfff7feffff7ffffffffffeffffffbff7fff7ff79fffffdfee3effffffddfffffd5effffffdfff7fffddffbdfdf8 19176 0x800200000020000000000000100000000000000000400000002004000008000000000000c00000000428800000200800300008031800000002008400080002938032280148084a409a024acd429aa109b19f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH12 : gridH12.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R012
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need12 : Fin 14 → ℕ := ![1001, 11, 891, 25, 1, 27, 1, 1792, 675, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base12 : Fin 14 → ℕ := ![1001, 5940, 17820, 2700, 1, 540, 1, 1792, 2700, 1, 1, 17820, 5940, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels12 : Panels := ⟨1, 540, 1018980, [], subDigits 0x4 21880 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4b6c900000000000000000000000000000000000000000000000000000000, [1888, 1889, 1890, 1901, 1902]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1895, 1896, 1897, 1901]), (0xbfff06f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1895, 1901, 1902]), (0x40000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1896, 1897, 1898, 1901]), (0x1000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1896, 1898, 1901, 1904]), (0xb80bfbd0ad4550000000000000000000000000001000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1897, 1898, 1901, 1902]), (0x400000000000000000000000440000400000000000040000000000000000000000001000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1897, 1901, 1905]), (0x400000040000000000040000001001040000000000000400000000040001000400000040000010000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1897, 1905, 1906]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1898, 1900, 1901, 1902]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1898, 1900, 1901, 1905]), (0x2e52aaaefbfffffbeffefbfbbffbfbbeffebfffbffbffbfffeffebfffff9bffba480000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1901, 1902, 1908]), (0x40000000000000000000001000000000001000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1901, 1904, 1905]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1904, 1905, 1906]), (0x400000000100000000001000000000000000000000000000, [1889, 1890, 1896, 1899, 1901, 1902]), (0x40000000000000000000000000000000000000000000000000, [1889, 1890, 1896, 1899, 1907]), (0x1000000000000000000, [1889, 1890, 1896, 1901, 1902, 1903]), (0x40000000000000000000000000, [1889, 1890, 1896, 1901, 1902, 1905]), (0x1000000000, [1889, 1890, 1898, 1899, 1902, 1903]), (0x40000000000040000100000000000000040000040000010001000, [1889, 1890, 1898, 1901, 1906]), (0x40000001000000000000000000000000000000001010040040000001, [1889, 1890, 1898, 1906]), (0x40000000000000000000000, [1889, 1890, 1900, 1901, 1902, 1903]), (0x40000000000000000000000000000000000000, [1889, 1890, 1903, 1906, 1907]), (0x40000000000000000000000000000000000, [1889, 1896, 1897, 1898, 1901]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1889, 1896, 1897, 1898, 1905]), (0x1000000000000000000000000000000000040040, [1889, 1896, 1897, 1899]), (0x1001000000000001000000000000000000000000000000, [1889, 1896, 1898, 1900, 1901, 1902]), (0x6000000026bffbffbebfeffefbeebfebfffeffefbffbffbeffefaffbefaffbefbe, [1889, 1899, 1901, 1902, 1906])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs12 :
    Inputs 5443200000 840 217 1080000 400328 0 1 need12 base12 gridL12 gridH12 panels12 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows12 : panels12.ok gridL12.out gridH12.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected12 : Needed14_12 :=
  bands doneL12 doneH12 inputs12 rows12
    (xs := needed14_12) (by decide +kernel)

end SunCheck14
end

-- Raster14R013
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL13 : Grid := ⟨12, 1127, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 188, 191, 199, 209, 223, 239, 242, 251, 255, 269, 287, 299, 319, 335, 359, 399, 404, 431, 447, 449, 479, 485, 559, 566, 599, 629, 639, 647, 671, 699, 719, 767, 799, 809, 899, 959]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11]), (4, [0, 1, 2, 4, 8, 34, 47, 69, 79, 95, 107, 111, 119, 125, 161, 188, 191, 209]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 17, 19, 20, 23, 26, 29, 34, 35, 41, 44, 59, 62, 63, 69, 104, 134, 167, 188]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 143, 165, 187, 209, 220, 253, 286, 319, 341, 385, 429, 451, 484, 539, 605, 682, 759, 781, 814, 869, 880, 913, 979, 1045, 1089])], subDigits 0x37fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00009bf9c 7524 0x80000009bf9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL13 : gridL13.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH13 : Grid := ⟨10, 1743, (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435]), [(6, [0, 128, 256, 384, 896, 1280]), (7, [0, 35, 105, 245, 525, 1085]), (0, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309, 1463]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279])], addDigits 0xa098080940843001129040000c01808004010a80c80401108081a4020200602000231001009b315809051018938a2401630044088b40008894325a001080110318a378474988e72d122180a1e303216a10385f771032010cc063da42c00011092e038950101d5a7874c006a10678180239e443190690000340048a22793c01b1c438966d13bda23314a8d146142c1a4c07519c6981c20ac01ea06d2a2f4909ed32287e5920ae1a86d3c17928d1b4eb7957719d49e3d5e090de2a1b1424ec6fedc0415aef4441e12a0e4b5c4c833971f0b073f21dd2a90d7d7bc5c1949d451a0fbc49c82451c190e991b0d4571db537c9beb689928180cd6f1599c3f98ccb58c97839d906f30b579d4b0dc51b4d8849c437d14b05f79b41af3497970b66d47a3e9da6a37c3fe70a95434fc70ca5e2bffdbc1d4298d93edd6c939f76d24f74578f4f69c2ddd2d35837bd4fc163bd2739f7ec1ed79e9536fc9b75fbf8fd1fee381ad5f6fdf0ae9edaea1c1fdd5b6bbe3e07ca59f1f85dcbea756b331fe9995dd805b1d93f8f654d76feafb669fbbf1db6fab1f7afbe2ce651757bce321ed8f7db53f5d566d7dd5edcdcd77ab14364d1db7b7c5fc3f7b2c77a3f15347bfeb23deff5f8faefd957fe35fc97ebe6f5ff79dffbbe5fefdfff7e3aebccf9ae7d7f15fb77ffef3deb7b6e7bfffff5fdbdf48fcdf6f84fdbf5f75dd7335cff3f1b7af1fecf76ffdb3dfdd3fed5ffff3f4f3a73f9efdde1fedf7fddf3fdbd73bbf7a9bf2fdff6cb7b7f1d1f7ff77632e7dedb2715f7ddb7fb6edf7e6f5cfd5ff9edfd7fffa79ffff1bb9f577ef95ffd1f7d72fbaffbf7bdecdfde6fdffefddbfdfe5d3cffdf6c7fbcffcbcbffffd7eef6ff7ef7efcedf9befdbffff57eff5f7ffedfffffffdffbfdefffb9f7f7f597bf5fff7edf7ffef7dffffddfffdde9dfffedf7ffffdf7fefd1f7fffffdeffffff5fdff7f9fe79ffdff737f77fdff5fd9d77f7f9ffffbff5d7bf7fdfdff7ffffffffdfbffffffd7ff5ddfb7ff3ffdffff7feefdfffddfbfd7ff7d77ddfdff7fffffffbdfffffffe7f775ffff4fffde7fddf6fff53bddfdfffffefff9fdfdfddfffffffdedf5fff7fedd35ffdffffffddf7fffdffff7efffffffbfdddef7df75fffbf7ff7fffffeffdff7ffff7ffbfffff75ffffffffdbdffffffffeffbfffffddf7ff7ffff7fffffff777ffffffff7fffffffbff77ffffff5fffffeffff7dffffeffffffffffffdfdfbffffedff3dfffff7ff7ffffbf7ffdfdfdfffffffdf7fffffffffdfffffff7ffffdffffffefffdffffefffdffff7defdfffffdfeffaffffffddfffff77ffffbdfffddffffffffff7bdf7fffffff5f7ffddfffffdffffcffffffffffffdfadfffffffffbdf9f7ef9ffff77bff67fffdbf7fffff7fffff5ffdffff7fffffffbfddf7fffffeff7fdffffffdbffffffeffdf9bfffdd7ff7dffffffffeffff17ffff7cfffff7ffffffd77dff7fffdfffffffdfefffffffff7fdffddfffff7fffffdfdfffff77fffffffffffffffffffff7ffffefdffff74bfefff7dfffcf7ff7ffdff7dffeffffffffdfffdbdfdfff6f7ffbfffff77fb7ffffefffdffff7ffffff7fffffffefff77ffff7ff7f7fdffdffff71fff55feffffffdfffedffdffffffdffffffffdfdffffdefffefffffdfffff5ffdfffdffffdbfffddffffffffebefdf7ffffffdfff7ffffffffffffff7ffdfffffffdfffff7eeffffffddfffeffffffdffdfff7dffff7fdff5fdff4fdffdfffff7dffffffffff74ffff5df7fd7d7ffdfffffdffffdff9fffdffff7f7ffbff7fffdf7ffff7fffffffdfffff7f7eff7f7dffffffdfdfffffffdfdfffdfffebffdffffffffffff3fffff7fffff7cfffffdfddffffbfffff7fffdf5d3f5dfff7df3ffdfffdf7ff7ff7fffdffeffffffffffffffffdffffdffdffff73fe7efff7dfdd1fd9f7fffbfffbbfdf7f7eff7effdffbff7ff7efbffdf6ffffffef57dffffdb7f3ffefffffbfffffff7f797bdbf7fbff79e9ff5f7fffffd77dffcffd7fcbfffdf7edff3be3efed5ffde5e777fffff7ffcffbfcddffbdafffb7dd7ff6ff5f7efffdf79f6df3fedbee677fe57f7edf36ed97fcfbdffffbb1fabfedfefeff9bee75ededcfef5bb8fb9cfff9e0efe6f6d5d7afbc5df1f1fdfd7ec318237a5ed15e7d94bc3f3fcebbdad81e3ffdb4cf2ff43c340bfdd53b5fcd35c8880e1fa5d17739cd7c5add3694d4d0fa0a4cbf61e2cadf0ce2417a4f1b21d8a8012cb541a4057e0b0300c21d6730996723c9b2e6be6d70b14c03ced3b6e193ac011c82c318187dd200c2569780c4c404067248e02601e202100527b074310655200ee1401c010a8273010c3880200006014004000067082d831006c2009a070761880800004042c0182500a648890221008400204a2001002224408084002080281004 788 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH13 : gridH13.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R013
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need13 : Fin 14 → ℕ := ![143, 77, 891, 25, 1, 27, 1, 256, 4725, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base13 : Fin 14 → ℕ := ![143, 41580, 17820, 2700, 1, 540, 1, 34560, 18900, 1, 1, 17820, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels13 : Panels := ⟨1, 540, 941220, [], subDigits 0x4 16356 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffff64064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766]), (0x9bf9bffffc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766]), (0x37fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff, [1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1760, 1761, 1762, 1763, 1764, 1766, 1767]), (0x800, [1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs13 :
    Inputs 5443200000 840 97 1080000 723796 0 1 need13 base13 gridL13 gridH13 panels13 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows13 : panels13.ok gridL13.out gridH13.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected13 : Needed14_13 :=
  bands doneL13 doneH13 inputs13 rows13
    (xs := needed14_13) (by decide +kernel)

end SunCheck14
end

-- Raster14R014
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL14 : Grid := ⟨12, 1127, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 119, 125, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 239, 242, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 671, 674, 719, 755, 767, 809, 863]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001]), (7, [0, 4, 5, 6, 9, 11, 13, 14, 15]), (4, [0, 4, 14, 31, 53, 69, 79, 83, 95, 104, 107, 111, 119, 159, 191, 209]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 121, 143, 165, 187, 209, 220, 286, 297, 341, 374, 385, 429, 484, 583, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 26, 27, 31, 34, 35, 39, 55, 59, 62, 63, 69, 71, 79, 83, 104, 111, 127, 134, 139, 159])], subDigits 0x10581 12960 0x10581000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL14 : gridL14.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH14 : Grid := ⟨10, 1743, (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435]), [(5, [0, 128, 256, 384, 896, 1280]), (7, [0, 35, 105, 245, 525, 1085]), (0, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309, 1463]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279])], addDigits 0x210000800200200080000110010000001000002000828000080180a04029c20008280200008080000000000080044800000000009008600002400040102011000410041080010000400a000020921000104040b3000002000028020381200a18c3001028080010601000080811889000b11181a056410088024a02003040940920008011010009202a1034e205847cbcc441894a3c8231302512810296b624880a16512038a88710b314903181a43003050d8d0205c0104b0000332a244191792030e4481c822c42411281d061334133fa82940e01b629a28191d3d59954190dc0263728cae823769188552a1945820c412c75c00c0280158a37983101b6d238eb812dc434b647aac5b892478fe4541dd29a217e07d14a5546de5f011567cd622b1fa6e0c11d4d3bd6afeda42ca2b32c1e06b5f79c35c1c683780b462b3a7c1e95d499d82ddb78db532e1aabdd910d108d7e7418cc01eddcf51487e59cb15529b44af103c975905d65a87fcb70986f183099d0d9dd50fed90f0bdbd2dc0bc1b31804a579f424287980cf9bb67c258ffd6136db74bc63367e67fbf0059d3ca95bc78fc9cbfc0375c6e3f97ad7634dee12f5c5b5b57f9d3dba43167d358f59d0d38facf193b9b4bb9fdfb0f85d5f4f85cc78df33a9efd79b9bb3ed7bcda2e3c7f4f5affad9226680f1714d7eed4bfde5d54dcb5ad6b86fb6ce5fa77657fe6579d4770bebfdc78dcf0ddd5e775fa2f5de2f61d3f5ffb17f1b578efdbd6788dfdd19e6c7c4799f17df77cc37bf8ece7df95ef237aff6af0ad7f1d55f1fef75bd9776379a3e8f9ee9f979dd87d7f6ffb58617f5f9df4ff7d3fd7f1f8669ed7c9effa1926f5b67f5f57b89777cf9783d3ffff9df7fddb383fb7fbf7bb8d65f1ed19575f63c5fdad75dffb195ff3becf3bdf1b5d3d195f3d9e5cbb97dedf7bfffd99df7f7efffe4f7ffbfb7f2e7bfffebdfd8f7dee7adf4fb7ec7df9dfc5dcbf6fef9ddff4ffef63ad75feffdf74d5bdfe57d3c9ff6ffd72fdeb3fffcfddffdffbd7f7bcffd7f6ed75de7fdffdefbf3f7e77ddef3ed7f5fdfedf57fdfdf3fbd7fd7dfddddeb6fdfb7f9ff79cef7fbfff7aef7d7ff3eefff5ffdfdfffffffff7df9ff5bffffdfffbe7febdf7ffff7ffbffdf7f3dedfdffdf5feffbbfffdfeff353ff7fcff77fffff9ff7fdfffffdfffdffdfeffffffffffffffffffebffd7fffff7fffff7fffe7ff7ffffffffffffffeffdfffffefdffdff7fffdffffdffffdfebfdffdfbf77fd7ffffdf77fbfffdff9df7fffffbffdfffff7dffdffff3fdfdfff7ffdfffffffdffffffffffffffffff5f7fffffffff7fffffffff7fffffffeff7fff9ffffdffbfdffdfffffffffffdfffffffcfffdfdfffbf7ffffff7fef7ffddff7f7dfffdffffdfffffffffffffdf7ffffffff7bfdffff7fffdfffdffeffffffff7dffffffefff9ffdffff7fffffbdff7f5fffffffdfffffffffffffffffffffeedfffffffdfdffdfffffffffff7fffffffffffdf7dfffdf7fffffffffdfffdfffffdfff7ffddfffffffffffffbf7fffffffffedffdffdfffff6ffbdfefdfffffffffffffffffffdff7ffff7dfffffffdffffffdfffff7dfffffd7fffff7ffffffffffffffffffffffffbf7fffdfdbfff7ffffdffffdbffdffffffffffdffffdffff5ffffdffffff7efdfff7fffffdfff5fffbfffffffefffcfffffefffb7fdfdfdfffffffffdffd6f6df7ffffdfffffffffff77fdfbfffffffd3ffffffefffff7fffffffffcdffeffffffffff7f7fffff7fffffffffff7fffffe5ff7ffdfffffffffdffdfffffffd77fffffddffbffff7f7ffffffffffffffdfdfffffff7ffffffd7ffffffdffffdfd7f7ffffdfffffffff7fd7fff7ffeff5fffdfffbfffffdf7ffdfffbdffffdf9df77ddfffffff7f3fdffdffffcb77fffff7fdfaffff7fdd7f7db7f7fbfffdfffbfcffe3ffffffcfffffeffffffffdfb7ffffffffffdffdffffdffff7f7ffffff7fdffff1f7ffdfffffffffffdfffffffaffbffffdfdfffffffffef7f7ffffffffffdfffffdffddeffedfffffff7ffff75fffffffbf7fff7f9ffbffff56f7dfff7ed7fff7df774ffb7ffffdffb59b7f5feb7fdff7fff7d7fff73f7bd7fffffddedfff59fdf7ffbdedff75febfffbfff7fffd7bf67dffdf7bbf97fdfd1fcff3fe57f7fff5ffdfeffff9fdffdfeebf1775ffdf77edf3eedfffcdddff77bfbfeafedfff4e7dfee7f9dfbfd6e5be8fdfeddffdcfffed3eff7f7fcbff2fbbdffcee779a3fa7e3fd67cfcbc1dbd4e3ddebe3e10e4dccfefdc6d248bef7779dfcb5908af5bb5cdc17538cd7d1bd1aab39ce4fa084eaee172621b1422513a779c2c58d80304bf4180cdfd0fc140ce1f7f6199e721e8b0e49c6d7a294e01ce5b369193ec029da2c33e1858f100c25a9780e4d40c037648623611f70210022790a4618650044ec9c01801228072050e28d030000521402000042508af83100650001a050761880400004242c0102500a608890221008408204a2001002a244080c4002080281004 788 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH14 : gridH14.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R014
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need14 : Fin 14 → ℕ := ![143, 77, 891, 25, 1, 27, 256, 1, 4725, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base14 : Fin 14 → ℕ := ![143, 41580, 17820, 2700, 1, 540, 34560, 1, 18900, 1, 1, 17820, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels14 : Panels := ⟨1, 540, 941220, [], subDigits 0xffffffffffffffffffffffffffffffe07ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000004 16536 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefa7f, [1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766]), (0x10580, [1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766, 1767])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs14 :
    Inputs 5443200000 840 202 1080000 689237 0 1 need14 base14 gridL14 gridH14 panels14 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows14 : panels14.ok gridL14.out gridH14.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected14 : Needed14_14 :=
  bands doneL14 doneH14 inputs14 rows14
    (xs := needed14_14) (by decide +kernel)

end SunCheck14
end

-- Raster14R015
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL15 : Grid := ⟨10, 1371, (10, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 19, 27, 31, 34, 53, 59, 74, 80, 83, 104, 107, 134, 167, 174, 179, 188, 191, 199, 223, 224, 239, 242, 251, 269, 287, 314, 323, 349, 359, 377, 383, 399, 404, 431, 449, 479, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 649]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 104, 111, 119, 125, 127, 134, 139, 161, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 314, 359, 404, 485]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 209, 223, 224, 239, 255, 279, 299, 319, 349, 377, 383, 399, 419, 447, 479, 524, 639, 647, 674, 699, 719, 799, 809, 839, 895, 959, 1049, 1119])], subDigits 0x400000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000010080400000000000000000000000000000000000000002492492492492492492492492492492492092492092492492492492492492492492492492492492492492492482412092492492492492492492492492492492492092490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000020800000000000000000000000000000000000000010080400000000000820000000000000800000001000006db6db6db6db6dbfdbefbedbedbefb6ff6ffffbfff6fbfddf7bfffefbfdbedbfffeffe5f7dbedfffbffbefbedbeffeffefffffefff79ffbfffefbffbf7fffbfffefff7f000000000000000000010492492492592492492492492490412492492492492492492492492d96db2db0cb2c92cb6cb6cb6db6cb6d30db2db6db2db2d36db0db6cb6d369249249249249240241040241201009009000000009040220840001040240240001001a0824120004004104124100100100000100086004000104004080004000100080db6db6db6db6db6db6da69249249248249649249649a49269a49249249249249249249a4924020004006104125108140100000100086004000104004080006000140080ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffff6db6db6db6db6dbfdbefbedbedbefb7ff6bfffbfbf67bfddf7bfffefbfdbedbfffeffedf7dbfdfffbffbefbedaef7ebfefffffefff79ffbfffffbffbf7fffbfffefff7f9249249249249240241040241201009009000000009040220840001040240240001001a08241200040041041241001001000001000860040001040040800040001000809249249249249240241041241241049009400040409840220840001040241240001001208241200040041041251081401000001000860040000040040800040001400806db6db6db6db6dbfdbefbfdbedfeff6ff6ffffffff6fbfddf7bfffefbfdbfdbfffeffe5f7dbedfffbffbefbedbeffeffefffffefff79ffbfffefbffbf7fffbfffefff7f6db6db6db6db6dbfdbefbedbedbefb6ff6bfffbfbf6fbfddf7bfffefbfdbedbfffeffedf7ffffffffffffffffeff7fbfffffffffff7dfffffffffffff7fffffffefffff9249249249249240241041241241049009000040009040220840001040241240001001a0824120004006104124100100100000100086004000104004080006000140081 4860 0x40000040000000000000000000000000000000000000000000000001008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000040080002080000000000000000000000000000000000000001008040000000000082000000000000080000000140000492492492492492d92ca28008008200240249209240209049209248209008009248248041000000000020000000000000000000000000000000000000000020000400002492492492492492492596db6db6db6db69b6db69b6db6db6db6db6db6db6db6db6db6db6ffffffffffffffffeff7fc0000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL15 : gridL15.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH15 : Grid := ⟨9, 1853, (9, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 341, 374, 385, 484, 682, 913, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573, 1749]), [(3, [0, 128, 256, 384, 896]), (5, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635]), (8, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (6, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 441]), (0, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 310, 315, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435, 1675]), (2, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279])], subDigits 0x28448341068031671859f5c869a7947d65d339f7453d36575dc71e5d77db79f78551b5d779f74779c5d25df39d4df7dd75355e59c7df79f7df5de7974df4d761dfdd79f5dd5df7977d7fdf7dd79f7fffd77df7df5ff7d77df7ff7df7bf7dffdffdf7ff7df7df7d77df7de7df7df7df7df7fefdf7df7fbfdf7df7df7ff7dffdffff7df7dffff7dffffffffdffdf7df7dffff7ffffffff7dfffffdffdffff7ffffffffffffff7ffffffdffffffffdf7ffffffdffdffff7fffffffffff7fffffffffdfffffffffffffffffff7fffffffffdfffffff7dfffffdffffffffffffffdfffffff7ffffffdfffffff7ffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffe 13848 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000020000000000000000000000000000000000000000000000000000800000000000100800000000200000000000000000000000000000000000000000000000000000800000001000000000000000000000000000000000000000000000000000000020000020020000100000000101000000008000101060000004200000120000004820001024810000020840000100000020820021044000008820000000001800820028001020000000100000821900000220000000000000328a0800110124000080800104406000002020004010100420880c0010040c080cb212003a402120412020c801c2420cb048010b096184cc803089330030150004e952952bd5732080892590905e021a2c1aa004031d24124138d4c1a4acd91110b3a9e00901905286178c4d511f4423c37fb64be4fdd541fede78adda2dea17efdbf94bfefbeda49fafb4d9ffd7fc7bb36bfce9df37ffba74aeffa7b00f7bb2cbc5fa575596fe22a783be2380bcb0c1cd827c0e3a216485816cfe17e5fee94feefff4e0f7abf64ddf9cf9e1ffdf2cbdff7fd7d376bfbeb9ff5fff57bfefbf7bdfffd7bfbefffbfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH15 : gridH15.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R015
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need15 : Fin 14 → ℕ := ![143, 11, 6237, 25, 1, 27, 256, 1, 675, 7, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base15 : Fin 14 → ℕ := ![143, 11, 6237, 2700, 1, 540, 34560, 1, 2700, 3780, 1, 17820, 5940, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels15 : Panels := ⟨1, 540, 3001860, [], subDigits 0x2 21888 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100004004000000004000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000, [5559, 5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5570, 5571, 5574, 5575]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5559, 5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5571, 5572, 5573, 5574, 5576, 5577]), (0x924924924924924024104024120100800900000000904020004000104024024000100120800000000000000000000000000000000000000000000000000000000000000, [5559, 5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5571, 5572, 5574, 5575, 5576]), (0x40000040000000000000000000000000000000000000000000000001008040000000000000000000000000000000000000000, [5559, 5560, 5562, 5563, 5565, 5566, 5567, 5570, 5571, 5574, 5575, 5578, 5579, 5583]), (0x492492492492492d92ca2800800820024024920924020904920924820900800924824804100000000000000000000000000000000000000000000000000000000000000, [5559, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5569, 5570, 5573, 5574, 5575, 5578]), (0x100000000000000000000000000000000000000000000000000000000000, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5571, 5572, 5573, 5574, 5576, 5577]), (0x24020004004104124100100100000100004004000004004000004000000080, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5571, 5572, 5574, 5575, 5576]), (0x80000000000000000000000000000000000000000000100000000000000000000, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5572, 5573, 5575, 5576, 5577]), (0x10492492492492492492492412490412492492492492492492412492c96db2db0cb2c92cb6cb6cb6db6cb6d30db2db6cb2db2d36db0db6cb6d36, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5569, 5570, 5573, 5574, 5577, 5578]), (0x249249249249249249249249249249249209249209249249249249249249249249249249249249249249249248241209249249249249249249249249249249249209249, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5569, 5570, 5573, 5574, 5578, 5582]), (0x2080000000000000000000000000000000000000000000000000000000082000000000000080000000100000, [5560, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5571, 5572, 5574, 5575, 5576, 5579]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5560, 5562, 5563, 5564, 5565, 5566, 5567, 5569, 5570, 5571, 5574, 5575, 5577, 5578]), (0x2000000000000000000000000000000000000000002000000000, [5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5570, 5573, 5574, 5575, 5578]), (0x40000, [5563, 5564, 5565, 5566, 5567, 5568, 5569, 5570, 5571, 5573, 5574, 5575, 5578, 5584])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs15 :
    Inputs 5443200000 840 82 1080000 600061 0 3 need15 base15 gridL15 gridH15 panels15 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows15 : panels15.ok gridL15.out gridH15.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected15 : Needed14_15 :=
  bands doneL15 doneH15 inputs15 rows15
    (xs := needed14_15) (by decide +kernel)

end SunCheck14
end

-- Raster14R016
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL16 : Grid := ⟨12, 1371, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 431, 447, 449, 479, 485, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 799, 809, 895, 959, 971, 1007, 1049, 1079, 1119, 1151, 1199, 1214, 1279]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001]), (5, [0, 1, 3, 4, 5, 6, 13, 14, 15, 20, 24, 26, 29, 31, 34, 47, 53, 55, 69, 80, 99, 104, 161, 174, 188, 199, 215, 223, 224, 251, 255, 287, 314, 335, 399, 524, 767]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 47, 53, 55, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 111, 119, 125, 127, 134, 139, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 485, 503, 511, 559, 575, 719, 755, 767, 839, 863, 1023, 1119])], subDigits 0x2 13208 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL16 : gridL16.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH16 : Grid := ⟨7, 1853, (7, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 341, 374, 451, 605, 682, 759, 781, 869, 913, 1045, 1221, 1309, 1375, 1397, 1529, 1573, 1749]), [(2, [0, 128, 256, 384, 896, 1280]), (6, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 1023]), (4, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245]), (0, [0, 5, 15, 30, 35, 65, 75, 135, 155, 315, 555, 635, 1115, 1275]), (5, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 315]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 447])], subDigits 0x1000a009822106173acf0992833344a3d24d29d9f38c27fbaf9bdfed3ddab3cded9ba6cbecabdffbf7beff9ffdfdf7efffffeffffdb7ffbfffebffdffffffefffffefffefaffffffffffffffffffffffffffef 12124 0x80000000000000000000000000000000000000000000000000000000000000000000000800001000040000000000000000000000000000008000200000040004058a0000204000a80800004800004000080202000100000000c000024000050880001000000000001000800060d5418016583a4682259d01e1917c8af1795e3d1d7c9f7f4f5ff7bfeffdf9ff7efeffbffffefeffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH16 : gridH16.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R016
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need16 : Fin 14 → ℕ := ![3575, 11, 6237, 1, 1, 675, 1, 256, 27, 7, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base16 : Fin 14 → ℕ := ![3575, 11, 6237, 1, 1, 2700, 1, 34560, 540, 3780, 2700, 17820, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels16 : Panels := ⟨1, 540, 5004471, [], subDigits 0x1 22076 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [9271, 9272, 9273, 9274, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287, 9288, 9289, 9290, 9291])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs16 :
    Inputs 5443200000 840 145 1080000 602417 1 5 need16 base16 gridL16 gridH16 panels16 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows16 : panels16.ok gridL16.out gridH16.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected16 : Needed14_16 :=
  bands doneL16 doneH16 inputs16 rows16
    (xs := needed14_16) (by decide +kernel)

end SunCheck14
end

-- Raster14R017
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL17 : Grid := ⟨12, 1360, (6, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 209, 215, 223, 239, 251, 255, 269, 279, 287, 299, 319, 323, 349, 383, 399, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 647, 699, 755, 799, 944, 1079]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 110, 132, 143, 154, 176, 198, 209, 242, 253, 275, 286, 308, 330, 363, 374, 418, 440, 473, 506, 528, 572, 594, 638, 671, 682, 748, 770, 803, 858, 869, 902, 968, 1034, 1078, 1133, 1166, 1210]), (3, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 17, 20, 23, 26, 27, 29, 31, 34, 35, 41, 44, 47, 53, 59, 62, 63, 71, 80, 89, 95, 104, 107, 111, 119, 134, 161, 179, 188, 209, 223, 242, 251, 255, 269, 279, 314, 319, 359, 377, 404, 485, 566, 647, 944, 1214]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 27, 31, 34, 39, 49, 53, 55, 59, 63, 69, 79, 80, 83, 99, 107, 111, 127, 139, 149, 159, 161, 174, 191, 199, 223, 242, 251, 255, 279, 319, 349, 359, 377, 383, 399, 419, 447, 449, 485, 511, 524, 559, 599, 639, 699, 799, 895, 1119])], subDigits 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400410010010000000010040010002000000000150400000000410400400000000001000000002001401000040000400400000400000000000400042000010000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000001000000010040000000000000000000000000000000000000400000000000000000001000000000000000000000000000000000000000000000000000000000000040000400410010010000000010040010002041000001150400000400450400440000000001000000002001401000040000400440000400040000000400042000012 9968 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000001400410010050000000010040010002000000000150400000400410400400000000000000000002001401000040000400400000400000000000400042000010000040000400410010010000000010040010002040000001150400000400450400440000000000000000002001401000040000400440000400040000000400042000011ffffffbfeffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000400410010010000000010040010002000000000150400000000410400400000000000000000002001401000040000400400000400000000000400042000011ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL17 : gridL17.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH17 : Grid := ⟨7, 1853, (7, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 253, 297, 341, 374, 429, 451, 649, 682, 693, 759, 869, 913, 1045, 1309, 1375, 1397, 1529, 1573, 1749]), [(1, [0, 128, 256, 384, 896, 1280]), (0, [0, 5, 15, 30, 35, 65, 75, 275, 555, 635, 1115, 1275]), (4, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245]), (6, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122]), (5, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 315]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319])], subDigits 0x1000a009822106173acf0992833344a3d24d29d9f38c27fbaf9bdfed3ddab3cded9ba6cbecabdffbf7beff9ffdfdf7efffffeffffdb7ffbfffebffdffffffefffffefffefaffffffffffffffffffffffffffeefffffffffffffffffffffffffffffffffffeffffffffffffc 11928 0x1200000000000000000040000004058004000044002c0800804814800624000a42300340410a4951041f4208098a041b2a4d2100000080c0200240000518880010000200000310008000e0d5410016587a4682279d01e1917e8af3795e7d1d7c9f7f4f5ff7bfeffdf9ff7efeffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH17 : gridH17.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R017
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need17 : Fin 14 → ℕ := ![3575, 11, 6237, 1, 1, 675, 256, 1, 27, 7, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base17 : Fin 14 → ℕ := ![3575, 22, 6237, 1, 1, 2700, 34560, 1, 540, 3780, 2700, 17820, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels17 : Panels := ⟨1, 540, 5004471, [], subDigits 0x4 22068 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9268, 9269, 9271, 9272, 9273, 9274, 9275, 9276, 9277, 9278, 9280, 9281, 9282, 9283, 9284, 9285, 9292]), (0x800000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9269, 9270, 9272, 9273, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9287]), (0xffffdfdff5ffdf7ff7fd7ffffffff7fdfff7ffefdf7fffff757dfffffdffdd7dffddffffffffff7fffffffefff5ff7fffdffffdffddffffdfffdfffffffdfffdefffff7, [9269, 9273, 9274, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285]), (0x800000000000000000000000000000000000000000000000000000000, [9269, 9273, 9274, 9275, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287, 9289]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9269, 9273, 9274, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9288]), (0x20000000000000000000000000000000000020000000800000000000020000020000000000000000000000000000000000000020000000020000000000000000000, [9269, 9274, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000, [9269, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287]), (0x2002080000080000000080200080010000000000a8200000000208200200000000000000000001000200800020000200200000200000000000200021000008, [9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9289]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9275, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287, 9289]), (0x800000000000000000000000000000000000000000000, [9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9288, 9289])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs17 :
    Inputs 5443200000 840 250 1080000 567858 1 5 need17 base17 gridL17 gridH17 panels17 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows17 : panels17.ok gridL17.out gridH17.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected17 : Needed14_17 :=
  bands doneL17 doneH17 inputs17 rows17
    (xs := needed14_17) (by decide +kernel)

end SunCheck14
end

-- Raster14R019
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL19 : Grid := ⟨10, 1289, (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 239, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 449, 524, 539, 566, 599, 639, 647, 671, 674, 719, 755, 767, 799, 839, 863, 899, 944, 1049, 1119, 1133]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (10, [0, 1, 2, 3, 4, 8, 15, 24, 95, 251, 319, 349, 559, 639, 699, 719, 809, 839, 863, 895, 944, 959, 971, 1007, 1049, 1079, 1119, 1151, 1199, 1214, 1259, 1279]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 80, 83, 89, 95, 99, 107, 111, 127, 134, 139, 149, 159, 167, 174, 188, 209, 215, 223, 239, 255, 269, 314, 319, 323, 335, 349, 377, 447, 539, 559, 599, 639, 674, 755, 809, 944]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 199, 209, 215, 223, 224, 239, 242, 251, 269, 279, 287, 299, 314, 323, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 511, 524, 539, 575, 629, 674, 719, 839, 899, 944])], subDigits 0xffffffffd800000b6fbffffffffffffffffff9ffdfe1800012db6fffffffd77ff7fffffffffffffffffffffffffffff7ffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffbffffd800000b6fbfffbffffff7fffffff9ff5fe18000125b6fffffffd77fb7ffffffffffffbfffbffffffffffff7ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000027fffff4904000000000000000000600201e7fffed249000000028800800000000000000000000000000000800000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0004000027fffff4904000400000080000000600a01e7fffeda49000000028804800000000000040004000000000000800000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000001d92 5840 0xfffffffffffffffffffffe26efffbffffd800000b6fbfffbffffff7fffffff9ff5fe18000125b6fffffffd77fb7ffffffffffffbfffbffffffffffff7ffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d91ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec89c0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL19 : gridL19.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH19 : Grid := ⟨12, 1672, (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 575, 767, 895]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287, 1573]), (7, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553, 889]), (0, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309, 1463]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279])], subDigits 0x202048a90342000302098008040220200866824e24a8584028520864b44c40220e40c2008ad0a6cd8e20008c60a0a581ce8a28546081c8682e4c6160078a17045a94e89545c9dccbe3c606838a3d4ae1230e29c9380288a206b9c1a62a53a0b2cca8e3bdae9765b07220c1d2eaa9ef57e1d98feae8e79ecdc3f00b0e8dff47ed9c5fa7ff7d7fecd7ff6f8efffd4f1e6b6f53eeb15ff6fbffcb7775fdb5fbf43fffdf9effd7fdefa5db6b7ef7bf6bb2ffffdebfffef77fd7ffffbdf7befff7fed77ff7edefbfdafdffffffefefffe7ff7fffd7fffeffeffbfff7affff5f7bfbfeff7fffffdefffffefff7fffffffcfdffffff7ffffffffffffef7fffbf7ebff7fffff77ffefdffffefffffbfbfffedffffeffffffffffffffffeffffff6ff5fff7fffffffffffffefffffffbffffffffffffffff7f7fffffebffffeffffffffffefffffffffffffffffffffffffffffffeffffffffffff7fffefffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 14104 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000080020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000080000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000002000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000400000000000000000000000000000000000800000000000000000000000000000000000000000000000000000088000000000000000000000000000000000000000000000000000008020000000000000800000800000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000010000000000000000000000000804000000008800000000000000000120008000000000000000000000800000080002000020008000000000000000800000000008000480000000000000000000000004000000800088000000000000000000000000000000000000000000000000000100000000000000000000000280100800000000000000000000000000200000002008006000000000080400000000400000000000000880004080100200080020000080000800000000080000000000800088400008800020800000000000080020000000000000020000102000200004000000480880000000010000020100000800002100000000000240046000004400004000002000830004000020142002090020080c04420808e2000008000400201040010280408800001000002a3684c20208200200121084001008020100000004800229020a40070224849002228100100807000a09169001020948021001002060b20008801842cc6085a2861080120b248a8e204ae4aad52c00010c00808426c382ba0a09a099680010ac8a8004848049aa420080902391602a114400b02223508121941810a06b01a261d8148158b41a4f920282a0842e3850ea20803e3418ee266e4c35b633a04a6d8ed621be8d30eb581b3f18d9398b3df6586a120369e4916bb43b30b6dbaa8082290a681b1ab039abf7cdb8e7ee8e9a76f99bbdf8dcfb267fa8173e3eebbeadebaff6ffbffeec9f2632bb2337afe3bd8cbf9e902bd7a3e9fed9727edbb5f70f1f54619f83765efffe7cff77cffd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH19 : gridH19.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R019
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need19 : Fin 14 → ℕ := ![143, 77, 891, 1, 5120, 27, 1, 1, 189, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base19 : Fin 14 → ℕ := ![143, 41580, 17820, 1, 5120, 540, 1, 1, 3780, 540, 1, 17820, 11264, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels19 : Panels := ⟨1, 540, 902880, [], subDigits 0x2 20744 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x137640, [1672, 1673, 1674, 1675, 1676, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1686, 1688, 1689, 1690, 1691, 1693, 1695]), (0xfffffffffffffffffffffe26e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1672, 1673, 1674, 1675, 1676, 1678, 1679, 1680, 1681, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691]), (0x1d910000000027fffff4904000000000000000000600201e7fffed249000000028800800000000000000000000000000000800000000000000, [1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691]), (0x40000000000000000004000000800000000008000000000800000000000004000000000000040004000000000000000000000000000, [1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1688, 1689, 1690, 1691, 1695]), (0xfffbffffd800000b6fbfffbffffff7fffffff9ff5fe18000125b6fffffffd77fb7ffffffffffffbfffbffffffffffff7ffffffffec89bf, [1673, 1674, 1675, 1676, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1686, 1688, 1689, 1690, 1691, 1693, 1695])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs19 :
    Inputs 5443200000 840 76 1080000 1470574 0 1 need19 base19 gridL19 gridH19 panels19 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows19 : panels19.ok gridL19.out gridH19.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected19 : Needed14_19 :=
  bands doneL19 doneH19 inputs19 rows19
    (xs := needed14_19) (by decide +kernel)

end SunCheck14
end

-- Raster14R020
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL20 : Grid := ⟨6, 1413, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1199, 1214, 1259, 1279, 1295, 1343, 1399]), [(2, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 20, 23, 27, 29, 31, 34, 39, 41, 49, 53, 55, 59, 62, 63, 69, 79, 99, 107, 111, 119, 125, 127, 139, 149, 159, 188, 191, 199, 223, 224, 239, 255, 279, 299, 319, 349, 399, 419, 431, 447, 449, 479, 559, 639, 671, 699, 799, 809, 839, 895, 1049, 1119, 1279]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 80, 89, 95, 104, 107, 111, 127, 134, 139, 149, 161, 167, 174, 179, 188, 191, 199, 215, 224, 269, 287, 314, 323, 335, 349, 377, 404, 419, 447, 449, 479, 524, 539, 559, 566, 629, 639, 647, 671, 674, 699, 755, 809, 895, 944, 1049, 1079, 1279, 1295]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 26, 27, 29, 31, 34, 39, 44, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343])], subDigits 0x1affffffff340000000000000000000000000000000000004000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000100044020000000000000000004000100000000000004000000000000000000004000004004000000000000000000000000000000100000000000000000000000001afbefffbe340000000000004000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020001afbffffbf3407ffffffdffffffffffffbfbfffbffffbffffffffffffffffffffffebfffffffffffffffbffffffffbffbffbffffffedefdffffffffffeffefbffffffffe400000040cbfffffffefbefffffffeffffbfefafbbfffed9200000000000000000000000004000000000000000000000000000004000100000000004000000000020001afbefffba340000000100004000000000000100000000000100000000000100000004000004004040000000004000060000000040021020004000000000140000020001bffefffba360ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffbfffffffffbfffffffffffffbffffffffffffffffffffbfffffdffffeffffffbffffffffffefffffffffffffffffeffffffffffbefffffffffffefffffffffffffbffbffffffffffffffffbfffffffffffffeffffbffffffffffffffffffffffffeffffbfdf7ffffffdfffbfffffbfffefffffffffbffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffe504000040cbf800000124104000005000140105044040122dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffe500100005cc 2992 0x4000000000000000000000000000000000000000000000000100000020000000000000000000000000004000000000000000000000000000000000000000000004000004004000000000000000000000000000000000000000004000000000020001afbefffba3607ffffffdbefffffffeffffbfffafbbfbfedd300000000000100000004000004004040000000004000064000000040000000004000000000040000020001bffffffbe360ffffffffffffffffffffbfbfffbffffffffbffffffffffffffbfffebbfffffbffbfbfffbfffffbffbffbffbffffbfedefdffffffffffeffebbffffdffffefbefffbafff000000020000000000000000000000000000000000000000000000000000004000000000000000000000000000000021020000000000000000000000001afbefffbe340000000104104000001000040101044000126e00000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL20 : gridL20.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH20 : Grid := ⟨12, 1665, (3, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (12, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309]), (2, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (5, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553, 889, 1113]), (11, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (8, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115, 1275])], addDigits 0x2829b148361a1eb1c15c2dca1135c3ed12c0baf6b345b40b4be25e543f4a876e1accb63d5023dcc73583cbec50580de26b6a794b719bab28d873547c29a018ae3057b5e9a96b08da98c8f05d6e9a81a695281546d936d3a9bd7b43c1bcf43de9cd029275b8354c6ef54bf6dfeeef761b85837b2ef687f4b0a33db263a5ee5da2fa3d3f535ebfb2793edbaab5ef592dc6453eebef06537de7f36978cb6ab71eed6dd3996efb2df5fd3f979dccb59b47aa4ae8b1ef6feefbfbf817cf299a437f5cbdbcbaeb67fefb6fbe6b7c3e9ec5f97beeb7aba76ee9af0a1db6dab1b98bc3b5f6f569dbf97ed6356cbd7eb6f6cfb6dbceaffecbc7db793bff63e6b98b24bafba7fe7da4fafe37976dacbb793f93edfdfb5fad9e73aefeed3bd73af683f8fdfaffa3efedefd37b7673a5fcfd3ba2ffeeb79f4beaf3ceedb3b9fef9fbd0fb7d6dbe67f6defda5bbffbfd6ffdfaefa7e9fdeedfb7c8f92f7b0b2efffff7bf6caabbdfedbffc7ef8adee94dbdbdbcbd5cb6b75bb59fbfef5fdba7d7e9777f69fdbe8fffda6ff5fbfd677adf3f916fff2dfd2efafffdf7ff6ffe263ffeee3eff797ebbcb7cdedbfdfff77fdbfd7a7f7ff0bffbf7dbffb78e6ff7fec9a3efb9ef9ffbf5bdedfffff3fff271fefecffed67fefb96bfd9efee6bbffcfaf57aef7ebefff7bfebbebfd8edbfff7fbbefbedf6bfbdffff5fbeffffb7ff1fefff0fefc7fb67ffebf4baefbdff7ffdeafdefffffb7d67fffbbbd3ff2fdfffeffeff3ef6df6af7eff7bfeffeffd9fffaffefbe8fbfbebfbedf7ffffee9fefbfffedeffb6fff97b9efdffbfffb6efffbfff6fef5eedfcfbed67fbfbdff7fbffda7ff7dffd3eb3ebfedb7fffff7e3ebfdfedbffffffefbbfffafffffffffeffbfebb7ff7f77fbebf3f7efaffffffde9cffdbf7ff7fafd7ffffdbfdf7fffb9dfffbf7fedffff67f7ffadf7e9fffff9f6dbefbcffddffffffeffbffebfffffeffffbeffffbfffcfffffcff7f7bfaebbfbbfff6ffffbfff7f6fd7fffffffdf7fffbf7f7ffff7ffbfefffff7fbeffadffff7bfffbfbfefafffffeffbdfbfbffffffffbfff3ffb3fb5bf7feffbffeff7fffffffffdbeeff5bff9f7f2fdfeffdfbede7dffff7fffff7feffffffff7ffefffeb5fffbffdffeffedf4fbdffe7edfbffff9ffdffbffdfdffdfb7ff4ffffa5ffff3ffebfb7bffb76ffffbffe7fffffefaefffdefdffbf7fffffbfbfbfffbf6f7fbff7ffbffbfbf7fffbfdff79fefe7ffdfbfebfffeffdffeffeffdeb5ff7de7fbeffff7effffffffffffdbfbeeff7fafdffffffffffff3fffffffbffde79febefdfffefffeffffffbf6bbfffeff7ffffebffcfbfeeff3fdffbffffef7fbbefbffffffefbfffffffff7fbfffebffeffff7fcffffbfff7eddfdbfbfffffbfdfafbf7ffffeffbefffdfffffbffffebfeff5ffefef7fcbbefffbfcfffbfffbebfffedfff9ffffffb7f7ffeff7fff7bff9ffeffdf7fafdffffff7eff7d7fbffb3effffffbf7fefebffffffefffff7bf4dbefeeff7dfeffb7fffaffffbffdffbffffebeffbffffffffbefeff7ffbfdfffbfffeffffbffb7ffffffffff7fdffdffbfffefff5ffffffffdfffdbff7fdbfdffbf7ffffffff7bfeffffa5faffbfbfeffffffffeffdbffbffdffffcfaff76bffffdffff7efffffebb7defffefafdfeffff3ffd4fbfbfdef7bffdefe7ffffffebffdffff7bfffffff7ffffefffdffff77b3ffbedfefbeffdff7ffbbefffefaffbff7ffffffff7efbf7dfffdfcfdf7fb7fbf9ffff7dbefbfffdfffbf7feed6ffaffe7fffdffbfefbffffff7bfffaf7effbebfffbadffff7f76bbdfbdfb7fefff7fbff37dfffffbfff7fff1bffff7fefff6bbfffedfff7fff7f3fbfceefbf7feefefdffffeffdffebf7fffffdfb7dfffefdfffbfffebeffffffebfefbdffefffffffaf7eff7ff3ffffbffb7effdfbdfb7fffffffbfdfed6ffffffef3fffd7fddfdfdfd6fffff7fd7bdffbf7ff6bfffaedf7ffffadfbfff7feaf77bffffeffdfbcffffafdadfbef3fdfff7fbf5b7efffffdff7beede7f3effeffdd7f3f6bbfdfddffb7ffeffbfdf7e0ff7f5ffb359ffbbcffdff5defffffefffebfeffebffbfefa5fffffefb7dbcf8ff3ff26dffbbf97ebbdfefff7b7fffffbdf7ef37d7fbf7bbefb7db5f6dffe5fddbde3ff37dfe3f7df7dfdff7df6bfd7e5fbff76fee7fffffffeb7ffaf3f6fe7da9dacf5ad6fdffbb7b0edf9bddff7dedea6ba7f7e73e77f9bfffeffddbc3f5fce57efffd77f3fc3eb74e6fff5bbc7f5fef6eddeff16b8fde8dfdbfe7359a7ff5fedda7fa7f5ed1febeb8eb26738f859b79ecdecf27f6eb7d563ff691efbdebcbf5fcfdfd5bdfe0b36df73b6e979dd59d9b0feed2cfadb66f2b9ad313f7abb9b1fef5aa4d22488b35da6d3eb95c6effccc5432bed725aaf86e9cdd60976b8bbfd8acbb5feed67dbca5e967465b04c36b5c194571d8b8e748f514d2fc2f353146b6098e8853e4d77fa533e9a5d3c99a976939d8dbb1a3cd0f017b6290fdab2a292e0bd0a11f43c8dc5634f6a628d63342f82ab47bc8108c4534da1c12d085b11c1c4418180c08 2420 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH20 : gridH20.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R020
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need20 : Fin 14 → ℕ := ![143, 11264, 891, 25, 1, 189, 1, 1, 675, 1024, 1, 891, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base20 : Fin 14 → ℕ := ![77220, 11264, 17820, 2700, 1, 3780, 1, 1, 2700, 1024, 1, 17820, 41580, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels20 : Panels := ⟨1, 540, 5652, [], subDigits 0x8 17024 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 13, 14, 15, 16, 17, 18]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 17, 18, 19, 21]), (0x800000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 13, 14, 15, 16, 18, 19, 21]), (0x4000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 14, 15, 16, 18, 19, 21, 22, 24]), (0x7fffffedbefbfffffaffbebfefafbbfbfed9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 14, 15, 17, 18, 19, 21, 22]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 13, 14, 15, 16, 18, 19, 21]), (0x40000000000000000000000000000000140000000000000004000000004000004000000100000000000000100004000000000000000000000, [11, 12, 13, 14, 15, 16, 17, 18, 19]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 16, 18, 19, 22]), (0x1000, [11, 12, 13, 14, 15, 16, 18, 19, 23, 26]), (0x40000, [11, 12, 13, 14, 15, 17, 18, 22, 25, 26]), (0x100000000000000000000000, [11, 12, 13, 14, 16, 17, 18, 19, 20]), (0x4000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 16, 17, 18, 19, 25]), (0x100000000000, [11, 12, 14, 15, 16, 17, 18, 20]), (0x40000000004000000000000040000000000000000000040000000000000000000000, [11, 12, 14, 15, 16, 17, 18, 20, 22]), (0x100000000, [11, 12, 14, 15, 16, 19, 23, 25, 26]), (0x4000000000, [11, 12, 14, 15, 17, 18, 19, 20, 26]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 17, 19, 22, 24, 25]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 15, 16, 17, 18, 20, 22, 24]), (0x4000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 15, 16, 17, 19, 20, 22, 24]), (0x20000000000000000, [11, 12, 16, 17, 18, 20, 21, 22, 23]), (0x4100000001000000001044000122cfffffffffffefbfffebbfffffbffbfbfffbfffffbffbf9bffbffffbbedeedfffbfffffbeffebbffffdfffe400000000c9f, [11, 13, 14, 15, 16, 17, 18, 19, 22]), (0x4000000000000000000000000000000000000000000, [11, 13, 14, 15, 16, 18, 19, 21, 22]), (0x100000000000000000000000000000000000000, [11, 13, 14, 15, 17, 19, 21, 22, 24]), (0x4000000000000000000000000000, [11, 13, 15, 16, 17, 18, 19, 21, 22]), (0x20000000000000000000000000000000000000000000000000000, [11, 14, 15, 16, 17, 18, 19, 20, 22]), (0x100000000000000000100000000000100000000000100000000000000000000000000000000040000000000000000004000000000000000000000000000000000, [11, 14, 15, 16, 17, 19, 20, 22]), (0x20, [11, 15, 16, 17, 19, 20, 22, 25]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 15, 16, 18, 19, 20, 21, 22, 23]), (0x21020000000000000000000000000000000000000, [12, 13, 14, 15, 16, 17, 18, 19, 20]), (0x4000, [12, 14, 15, 16, 19, 23, 24, 25, 26]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [12, 16, 17, 19, 20, 21, 22, 23, 24]), (0x1afbefffba340, [15, 18, 19, 20, 21, 23, 24, 26])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs20 :
    Inputs 5443200000 840 247 1080000 846202 4 0 need20 base20 gridL20 gridH20 panels20 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows20 : panels20.ok gridL20.out gridH20.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected20 : Needed14_20 :=
  bands doneL20 doneH20 inputs20 rows20
    (xs := needed14_20) (by decide +kernel)

end SunCheck14
end

-- Raster14R021
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL21 : Grid := ⟨13, 1231, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(0, [0, 1001]), (2, [0, 891]), (11, [0, 891]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1079, 1119, 1133, 1151, 1199, 1214])], addDigits 0x40018000000000020004800000208010040008210040048000100a0080000400000202814405020030002800ca5abe2fea7a9baaba2f5ee2a2a6888b37b3bbab92f9927462762a050213409093016090116412196030c900b4080082110422006096300490072210692080090b207a0ba7c90936032ab809008203bd00000010000000000000000800000000000000000000400000000000000000000010010004000000000000000010000000000001000000000008010000010000101184000010000000000000000004000020000000000000000000000000000080000005000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000005000000000000000000000000000000000000000000082000940002000084000001040400000200000004000400080004000001000000001000000000224a05100148020340140a0410810737084004054010624d30414c160a5c0a5064184100140138812804205070005a4404434c0d09408483100c05c8004544ac4a0800130400202c15507020035016808db5fbeefeb7fdfebbeaf5ff6f7efbc8f7fffbbabfef99b7cebff3e9f5a3fdaf9bfefeefebbec77fd7fbcfff8fffb5bffbb8f3fee6bf7b7ceffbfea7ffbebb5af6f7e7aafbfed7d3ebbfabdffcbbe93fd00000010000000004010000800002000000004000000400094001000000400000018010044000000000000000014054100209004000001200000050410010214101184000014808110044000216084008082040040009080200040200000808000000028104010202000380c0000408000004000002000000010400004000081000022002010110040072200200000000200000280c000200000108000000000000000000000400000000000100000000000000000000000010000000020000040001008001000000400000000000100040000010000000000000100040000000000004000100000000000000020000020004100000020040000a0054410026080040000010201010000c030b1e10002000010008013088099010004000082004000401084080c100148108004100800800000200000624000010044900068805b5c8a2d2a4e09089a8d1f1400ab180978900a82ca198008086a06880a3c0831aa0128d28a4c370842899838ca683806890b09080be700ca9428401d4ba081280c4a3889070d199a2af88909029201708000000001800010401020018010001000000100000000021000410021800400040000000000000000420000000000000000000480000000000000000001400000808000000080000000400000480000000110000000820004000020000c00044000400848800008020000800008880008c088402a008004000c009008a04028a20200000020a0800280080802880002000a002400000008088020200c080080002000000000000000000000000000000001000000000004000000000000000000000400000000000000000000000000000000220008020400000002100000000000400000000000000000000000800000000000000000040000000004000200000000000000000000000020000000080000000400020000000000000000001040404400000000500000500000001010500100004000044000000400c0004008108400000480001000800002400000000800000000042482080000000800010060000002000804400600006002400c1404100d09030140004400000100024160144004104000000004500000021000400001040005046041641080005440040400073441050427501700001090401108144481646c0008d49d0404c441816270227484401048c4004333004004405044600400441800e40050024464c0410003250041405401446101400040184045600440544404066485019c84482400302601000021008000020002130001011400200300000000004d000000422004100000050116000000000900020004010402040020c01101040301620110010140100048000020000800008100024004264104220608108061210044220221124101008800264820060328108066800224000100408058220008a4000012002c1000000000100030000200220082220000000222200020200200000000031003020010300200110020212020200000220200000000000000000000000000000826930122024020200005a00020560804120500834012800432100000a008001421e68100c43411c25003e400594484404106005895012430080480115405140010001c103220b01020000004000000040000201001000040002000001080050004002100008000340040040000110b481500400c001044000800000985d14582906d008600258300410220a1008b0084002802c100c2000083286b808d2092040091400c031020167404408407a060018204000021c2808104800000418ca901800203688100082009a8c0812000400808c0480a48080080c0c2190802103800008898881080480010822810a2288082000002a00080988 724 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL21 : gridL21.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH21 : Grid := ⟨11, 1512, (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 17, 20, 23, 26, 27, 35, 41, 53, 55, 62, 71, 80, 83, 107, 125, 161, 167, 188, 215, 242, 251, 323, 377, 485, 503, 566, 647, 755, 971, 1133]), [(11, [0, 176, 352, 528, 704]), (3, [0, 16, 48, 64, 160, 208, 496, 640]), (7, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918]), (4, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (6, [0, 7, 14, 28, 35, 56, 63, 98, 119, 182, 203, 308, 371, 560, 623, 938, 1127]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 583, 605, 649, 682, 759, 781, 880, 913, 979])], addDigits 0x22da6bb7f67aaeb76dfef3efb2dbea64ffefafdb6fffff6fbe9aefe6ebfffcfbefbefeefbeeaebbefafdf69b7beebbebfaffefffffefffefe9f2fbefbebf7fffffebaefafffffbefbedbefeffefebf9befbffffbfffefbbfffeffffffffefffbbebfffaefbeffffbfffeffefefffffffffffbffffff7ffffffffffffffffeffbfffffeffbffbffefffffffffffffbffffffffbfffffffffffffffffffffeffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffbffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffeffffffbffffffffffffffefffffffffffffffffffffffffffffffffeffffffeffffffffffefffffffffffffffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffbffffbefffffefffdfffffffffbffffeffffffbeefffffffffffffffefbfffffffeffffffffffffffffffffffffffffbffffffffffffffffeffffffbfeffffffbfdffffffffffffffffffffffbffefffffefffefffffdbffffefbffffffff7ffffffffeffffbffff7fffffefbfffefeffffd3ffeffaffffbfdf3ffefdfdfffffd9fffefdffffefffffeffffeed7effffffdf7dffeffffbffedafffffefff7beff7ff2faaebffbfffffbffbbdbfff63fefbbfb6cfefeefffdff7ffebffbefbfbf65bfddffdffe7ffffbefbaffeebfdfbfb6cbefbefb7fb68feff6eff7f7f7fcb6ffeedfff67fbffbeff7fbddedbefdeca7f9ee8 4180 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH21 : gridH21.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R021
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need21 : Fin 14 → ℕ := ![1001, 11, 891, 1, 5120, 27, 1, 7, 27, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base21 : Fin 14 → ℕ := ![1001, 7040, 891, 1, 5120, 17280, 1, 4480, 17280, 640, 1, 891, 56320, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels21 : Panels := ⟨1, 640, 967680, [], subDigits 0x2 14084 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x8000000000000000000100000000080000000008000001000040000040000200000000400000000000000000000080000000000000280080208000000000000000000000000000000000000000, [1513, 1514, 1517, 1530]), (0x800000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1518, 1531]), (0x80000000000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1523, 1530]), (0x8000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1530, 1531]), (0x800000000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1525, 1530, 1532]), (0x8000000000000000000800000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1529, 1530]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1529, 1534]), (0x280000000000000000000000201008000000000004000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1530, 1535]), (0x802000000002200000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000, [1513, 1516, 1530, 1535]), (0x4000010400000000000000000000400000000000000080000000000000000000000080000000000200000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1517, 1518, 1530]), (0x1000000000000000000000180000000000000000000000, [1513, 1517, 1519, 1530]), (0x2000000000000000000000000000000000000, [1513, 1517, 1520, 1530]), (0x1000001000000000000000000000000000000000000000000000000000000000000000000000008000008000002000000000000000000000080000000000000000000000000, [1513, 1517, 1525, 1530]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1517, 1527, 1530]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000040000000000000000000000000000000000000000000000000000000, [1513, 1517, 1530, 1535]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1518, 1520, 1531]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1518, 1526, 1531]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1519, 1520, 1530]), (0x1000000000000000000000000000000008019000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1519, 1526, 1530]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1520, 1524, 1531]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1520, 1527, 1531]), (0x80000080000000000080800080008000000000000080010080000008000000000000080000000080080000000000000000000000000000000000000, [1513, 1523, 1525, 1530]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1523, 1531, 1536]), (0x8000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1524, 1530, 1535]), (0x800000000000000000000000000000, [1513, 1524, 1531, 1532]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1525, 1526, 1530]), (0x80000040000000800000000000000000200000200000000080000040000000000000000000000000800000000000001000000022000000000002000000808000000000000000000000, [1513, 1528, 1530, 1535]), (0x10000000000000000000000004004000004000000010000000000000000000000000000000000000000000000000004000000000100000000000000000000000000, [1514, 1515, 1518, 1531]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1519, 1525, 1530]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1524, 1531]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1525, 1526, 1533]), (0x8000000000, [1514, 1515, 1528, 1530]), (0x10000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1531, 1532]), (0x1000000000000000000000000000000000, [1514, 1516, 1521, 1529]), (0x8000000000000000000000000000000000, [1514, 1516, 1530, 1531]), (0x300000000000000200000000000000000000000000000100020000000000000100000020200000000000000000000000000000000000000000000100000200200000040000000000000204, [1514, 1516, 1530, 1535]), (0x200000200000000000000000000000000000000000000000000000000, [1514, 1517, 1522, 1530]), (0x100000000000000000000000000000000000000001000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1517, 1525, 1530]), (0x2000000000000000000000000000000000000000000000000000200000000000000000000, [1514, 1517, 1531, 1536]), (0x40000000000040040000000000040000000000000000001000000000200000000000000000000000000000000000000000000000000000000000040000000000000000000000000000, [1514, 1518, 1519, 1530]), (0x10000, [1514, 1518, 1519, 1531]), (0x10000000000000000000000000, [1514, 1518, 1520, 1531]), (0x100000000000000000000000000000000000000000000000008040000000020000000000000000000000000000000000001000000000008000000000000000000000000000000000000000000000000, [1514, 1518, 1525, 1530]), (0x2000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1518, 1526, 1531]), (0x20000000000, [1514, 1518, 1531, 1536]), (0x400000000000000000000000000000000000000000000000, [1514, 1519, 1520, 1528, 1530]), (0x8000000040000000000000000000000000000000000000000000000000000000040000000000004000000040040000000, [1514, 1519, 1521, 1530]), (0x40000000000000000000000000000000000000000000000000000000000000, [1514, 1519, 1521, 1532]), (0x40000000000000000000000000000000000000000000000000000000000000000000080008000200200000000008000020000000000000000000000000000000000002000000000, [1514, 1519, 1523, 1530]), (0x40000000000000000001000000000000000000000000000000000000000000000000000000000010000000000000000000000000060000000000000000000, [1514, 1519, 1526, 1530]), (0x400000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000, [1514, 1519, 1530, 1531]), (0x4000000000000000, [1514, 1519, 1531, 1536]), (0x1000000000000000000000000000000000008000, [1514, 1522, 1529, 1530]), (0x8000040000000400000000000008000000000000000000200000000000000000000000000000000000000000000000200000000080000000000000080000000000000, [1514, 1523, 1525, 1530]), (0x8000008000000000000000000000000000000000000000000000008008000000000000000000000000000000000000000000, [1514, 1523, 1530, 1531]), (0x10000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1524, 1526, 1531]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1525, 1526, 1530]), (0x400000000000000000000, [1514, 1525, 1529, 1530]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1525, 1530, 1531]), (0x800008000000000000000000000000000000000000000000000000000010000000010000000000, [1514, 1525, 1530, 1532]), (0x1000000000000000000001000000000000000000000, [1514, 1527, 1529, 1534]), (0x100000000000000000000000000000000000000000000000000, [1514, 1528, 1529, 1530]), (0x400000000000000000020000004000000000000000000000000000004000020000000, [1514, 1529, 1531, 1536]), (0x1000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1516, 1529, 1534]), (0x4000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000, [1515, 1517, 1522, 1530]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1518, 1519, 1529]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000, [1515, 1518, 1523, 1531]), (0x1000000010000000000000000000000000000000000000000000000000000000000000000000, [1515, 1518, 1525, 1530]), (0x400000000000000000000000006000000000000200010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1518, 1526, 1531]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400, [1515, 1518, 1529, 1534]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1518, 1531, 1533]), (0x100000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1520, 1531]), (0x1000000000000000000000000000400000000000000000000000000000000004080002000000400000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1523, 1530]), (0x2000000080000000000000000000010000000000000080400000000000000000080080000004000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1526, 1531]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1529, 1531]), (0x1000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1529, 1534]), (0x400000000000000000000000000000000000000000020000000000000000000000000000000, [1515, 1519, 1530, 1531]), (0x10000000000000000000000000000000000000000000000000000000, [1515, 1519, 1531, 1532]), (0x10000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1520, 1524, 1531]), (0x400000000000000000000000000000000000000000000000000000000000000, [1515, 1520, 1527, 1531]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1520, 1528, 1531]), (0x200000000000004000000000000008000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000, [1515, 1523, 1530, 1535]), (0x20000010000000000000000000000000400000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000, [1515, 1524, 1526, 1531]), (0x10000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1526, 1527, 1531]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1526, 1531, 1533]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1528, 1529, 1530]), (0x2000000001000000000000000008000000020104010002000080400004000000000000020000000104000040000000000220020100000000400000000000000000000004000200000100000000000, [1515, 1528, 1530, 1535]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000, [1515, 1529, 1530, 1531]), (0x100000000000000000000000000000, [1515, 1529, 1530, 1534]), (0x200000000000000000000000000000000000000000000000000000000000000000002000000000000000, [1516, 1517, 1525, 1530]), (0x200000000000000200000200002002000000002000002000000200000000000000000000000000000000240000000000002000008000001200041000, [1516, 1517, 1530]), (0x2002200000000000000000000000000000000000000000000000000001000000100000000000000000000000000000000000000000000000001000000000000000000000000000000, [1516, 1517, 1530, 1535]), (0x10000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000004400000000, [1516, 1519, 1526, 1530]), (0x40000000000000000000000000, [1516, 1519, 1527, 1532]), (0x22000000002000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, [1516, 1519, 1530, 1535]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1516, 1520, 1530, 1535]), (0x2000000000000000000000000000000000000000020000000000000000000000000000, [1516, 1523, 1525, 1530]), (0x8000200000000000000000000000008000000, [1516, 1523, 1530]), (0x200000000000, [1516, 1523, 1530, 1535]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1516, 1526, 1530, 1535]), (0x20000000000000000010000000000000000, [1516, 1529, 1531, 1536]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000400000000000000000000000000000000000000000, [1517, 1518, 1519, 1530]), (0x20000000000000000000000000000000000000000, [1517, 1518, 1522, 1530]), (0x400000010000000014000000000400000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1517, 1518, 1531]), (0x1000000000000000000000000000000000000000000000000, [1517, 1518, 1531, 1536]), (0x40000000040000000000000000000000000000000000000000000000000000000000000000000, [1517, 1519, 1523, 1530]), (0x1000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1517, 1519, 1524, 1530]), (0x400000000000000000000000000000000000000000000000000, [1517, 1519, 1526, 1530]), (0x400000000000000000000000, [1517, 1520, 1521, 1531]), (0x400000000000000, [1517, 1520, 1531, 1536]), (0x4000000000000000000000000000, [1517, 1522, 1530, 1535]), (0x80000, [1517, 1523, 1524, 1530]), (0x200000000000000000000000000000000000080000000000000000, [1517, 1523, 1525, 1530]), (0x400000000000000000000000000000000000000000000000000000000, [1517, 1524, 1529, 1530]), (0x1000000000000000000000000000000400000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000, [1517, 1524, 1531]), (0x40000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000, [1517, 1525, 1529, 1530]), (0x1000000000000000000000000000000000000000000000000000000000000200000, [1517, 1527, 1529, 1530]), (0x10000000000000000000000000000000000000000000000000000000000000000, [1517, 1528, 1529, 1530]), (0x1000000000000000000000000000000000000000000000000000000000000000000000, [1517, 1529, 1530, 1534]), (0x4000000000000000000000000000000000424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1520, 1531]), (0x100000000000000000000000000000000000, [1518, 1519, 1521, 1530]), (0x2000000000000000000000000000000000000004000000000000000000000000, [1518, 1519, 1523, 1530]), (0x4000000000001000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1527, 1530]), (0x100000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1530, 1531]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1530, 1535]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1531, 1532]), (0x2, [1518, 1519, 1532]), (0x4000000000000000000000000000000000000000000000000000000000000000000, [1518, 1520, 1529, 1531]), (0x40000000000000000000000000000000000000000000000000, [1518, 1521, 1525, 1530]), (0x10000000000000000000000000000, [1518, 1521, 1529, 1534]), (0x40000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000, [1518, 1522, 1530, 1535]), (0x2000000000000000000000000000000000000000000000800000000000000, [1518, 1523, 1525, 1530]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1524, 1526, 1531]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1524, 1531, 1532]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1525, 1528, 1530]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000002000000000000000000000000, [1518, 1528, 1530, 1535]), (0x20000000400000000004000000000000000014000000000000010000000000000000000100000000000000000000000000000000000000000000000000000000000100000000000000, [1518, 1530, 1531, 1535]), (0x100000040000000000000000000000000000000000000000000000000000000000, [1519, 1520, 1521, 1530]), (0x400000000000000000000000000000000000, [1519, 1520, 1524, 1531]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1520, 1526, 1530]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1520, 1527, 1530]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1520, 1530, 1533]), (0x4000000000000000004000000000000000000000000000000000, [1519, 1520, 1531, 1532]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000, [1519, 1521, 1526, 1530]), (0x80000000000000000000000000000000000000000000000000000, [1519, 1522, 1526, 1531]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1522, 1530, 1535]), (0x400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1523, 1525, 1530]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1523, 1530, 1535]), (0x401000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000400000400000, [1519, 1524, 1529]), (0x400000000000000000400000002000000000000000000000000000000000000000000000, [1519, 1525, 1530, 1532]), (0x20000000000000000000000000000000000000000000000000000000000000000000, [1519, 1525, 1531, 1532]), (0x400000000000000000000000000000000000000, [1519, 1526, 1527, 1531]), (0x40000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000, [1519, 1528, 1530, 1535]), (0x400000000000000000000000000000000400000000000000001000000000000000, [1519, 1529, 1530, 1531]), (0x4000000000000000000000000020800000000000000000000000000000000000000000000000000000000000, [1519, 1529, 1531, 1536]), (0x40000000000000000000000000000000000000, [1519, 1530, 1531, 1532]), (0x500000000000000000000000000000001000000000000000000004000000000000000000000000000000000000000000000002000000000000, [1519, 1530, 1531, 1535]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1530, 1533, 1535]), (0x10000000000000000000000000000000, [1520, 1521, 1529, 1534]), (0x1004000000000000008000000000000008000000000000000800000008000000200000020008040002000020024008040000090803010000040000010000012004400000000000000050000002100040, [1520, 1525, 1530]), (0x100000000000000000000000000000000000000000000000000000000, [1520, 1527, 1534]), (0x400000000000000000000000000, [1520, 1529, 1534, 1536]), (0x40000000000000000000000000000000000000000000, [1521, 1525, 1530, 1531]), (0x4000000000000020000000000000000000000002000000000000000000002000000000000000000004000400000000010000010000000000000000000000000400000000000004000, [1521, 1526, 1531]), (0x8, [1521, 1530, 1531, 1535]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1522, 1531, 1532, 1533]), (0x20000000000000000000000000, [1523, 1526, 1530, 1531]), (0x80, [1523, 1526, 1530, 1535]), (0x8000000000200000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1523, 1528, 1530, 1535]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1523, 1530, 1531, 1535]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1524, 1528, 1530, 1535]), (0x1000000008000000000000000000000000000, [1524, 1529, 1534]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1525, 1526, 1527, 1530]), (0x800000000000000000000000000000000000000000000, [1525, 1526, 1530, 1534]), (0x800000000000000000, [1525, 1529, 1531, 1536]), (0x4a588a2d2a4a09089a0d1e0000a2080930900a82821980000062020002100010820120900044120840008800800800020100000000860000900000104920800808003809070909120228880900820130, [1525, 1530, 1535]), (0x1000000000000000080000000001004000800004000800010080080000000000002000001000010002800, [1526, 1531, 1536])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs21 :
    Inputs 5443200000 840 196 1080000 978581 0 1 need21 base21 gridL21 gridH21 panels21 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows21 : panels21.ok gridL21.out gridH21.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected21 : Needed14_21 :=
  bands doneL21 doneH21 inputs21 rows21
    (xs := needed14_21) (by decide +kernel)

end SunCheck14
end

-- Raster14R022
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL22 : Grid := ⟨13, 1231, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1049, 1133, 1151, 1199, 1214]), [(2, [0, 891]), (11, [0, 891]), (13, [0, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1049, 1079, 1151]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049])], addDigits 0x80008000000000000000000000108080008100200000000100800040000008000080200000011000000000000000000000000000000004000000000800000000000000000000000000000000000000000082800008000000000800000000001000808000000000000001000000081040002000000000080040800020004080000100124000000000028128000020020000020000020000000000000000000000000000000000000000000000000008008000808008000000000000000008000000000000000000000000000000000000000000000000000000000000000a000200002000000000002000012200000000000000000400110080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000040000004000000000000000000000000000000000000000000000004000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000002000200000000000000000080080000000000000000000000000000040000000000000000040000000000000000000200000000008000001004000220000000400000000040200000000200000000000000000000000000000000000000002000220200000008800242802008000000c02808000000020240800004800220a50e00208062010820a202200a02220026281402220006002000282000182a02200080020800300000221800208028808028800800008020208820080802020224000022924800000000000022160084422040830c0082400450040000102010100020000420400408a850526660043044800800000000000020000000000010000000000000000004 10048 0x400000000120404020260026125050400004440000001060000040004041004410001020410000420010100021105100100000000000100020000020000000000000000000000000000200000000000000000000000000000200000000000000000000000000000000000000002000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000200020000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000400000000004200000080200000000020000000000000000000a00000080000000400000000002080000000040000080004000000002040000000005001003400080248042080008008000041008d090001010400010400000000000000000000402000000040010280000400c0a00100021008000000000880100008008120848918001041081c6318913b040295081151088141050d5149c0210a14725000514456810d180153859300000000000000000000000000000000000000000080000000000008000002000040000000000000000000000000800000400200000000800000000000000000002000000000000000000008002000604d4470d03d4106091c4078d1299600115751c401556e114161104643c0553450010641001650402000404080402000000000000000000000000000900000000104000020000004100000008802000800822000000000288080110000000000220022020800108000020000900020820882c00448000128164304a22820c110a40e0078d1683402aa206a2c28c202860e8850c3098d1d8823012480019c0842080080000a809000c0028a02004021a206088c00c0a021403218080800020a088470092290c9a096c918201045161e4f59f1bb842e95cbf551cd91d3451ddd79e0138b3cf072a053cc7e934d7621d5a59b00080000c08409a0000002020800200e0000202002202008800001000488002802000002000100002202802800000000000400000a8008040000009240000211044000000000001080009080000018007d57fdf7ff4fd71f5d647fffb7d67dd5f751f5175d4e5f49657577c7bddd755b6d3ed92536d66330a55d4f94c1a2200100040910000100000000009020002021e444008202020010004820808002480022218b20400c9910001000021a0800200022321800904200024121103020c029ea289c2b008e2216610ea20ea8c3b0a70e047bd16a352eaeb67eacbae2aea63fbc74c38f8dd588b1812c9289988a5a0412818a0900389074829a0028d2699a88288c18f0aaa1e23a9829289872824aa438c1b2fbc9a6bcd99d2c9a4b1e9ccf5af1fb8e7e9d4af7d55db5db453ddd79d0d3abbcd172f0dbcefed35f76a1d5f5db10080001008008240001002804400908000008200a00008000600038000000000240000800000000848208008000000000440040000026008630880040ac0200500480010290a88200008000008000487fd7fdf7ffcff7bfdd65ffdf37d66d5fd759fd375f4eb7c965967767f1dd75530d96d16536534920a6db6db2492000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL22 : gridL22.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH22 : Grid := ⟨11, 1512, (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 17, 20, 23, 26, 27, 35, 41, 53, 55, 62, 71, 80, 83, 107, 125, 161, 167, 188, 215, 242, 251, 323, 377, 485, 503, 566, 647, 755, 971]), [(11, [0, 176, 352, 528, 704]), (3, [0, 16, 48, 64, 160, 208, 496, 640]), (4, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (7, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (5, [0, 7, 14, 28, 35, 56, 63, 98, 119, 182, 203, 308, 371, 560, 623, 938]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 583, 605, 649, 682, 759, 781, 880, 913, 979])], addDigits 0xed34cfdfffb6ddbedeff7effe1e6fad5bddf7bfbdf8fecf76dfedbfffdbb7feff1effcfe7ff7bfdfffbfdfbefe7bbfdfff6ffffbfffffd2fdfdfe7f7ffffffeffdfeedf6fbffeffffffffffd6efbffefffffffffcff7ffffffffffffffeffffffffffffff7ffffffffffffffffffff7ffffffffeffff7fffffffff7ffffffbfdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffffffffffdffffffffffffffffffffffffffffffff9fffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffbfffbefffffffeffffdfff7ffffbfffefffffffffff7ffffffffffffdffffffffffeffffffffffffffffdffffffbfffffbefefffffffffdffffffffffffffffffffddffffffeffffffeffefffffffffdffffffbfffefffffefbfffff6fffffa7bfffbfffffffdfeffedfedffffffafd3effdfffffeff5daffbeffdfbffb7fffffdffdbfffafffeff7dbf9fcfbffbfdffffffb6ffefb7dff9feffffffffeff7db6f7effefefdffdfffbfff7ff7faedfddffdfdfeffb6dbffeeffffaddbedf4defd3fbf7fafd37bf1ffed7edf69bedbefff9bddbcbf6fbfdb6bfddb7dbe9bdfb7bbedbefa4fb69febe7dfcdb69b7fb6d2e9b7f3697c9 4124 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH22 : gridH22.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R022
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need22 : Fin 14 → ℕ := ![143, 11, 891, 1, 5120, 27, 7, 1, 27, 5, 1, 891, 11264, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base22 : Fin 14 → ℕ := ![143, 7040, 891, 1, 5120, 17280, 4480, 1, 17280, 640, 1, 891, 56320, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels22 : Panels := ⟨1, 640, 967680, [], subDigits 0x4 14024 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1000000100000004000000080040080000000000080000000000000000000000000000000000000084000800000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1514, 1516]), (0x20000000000000000800000020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1514, 1517]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1514, 1528]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1515, 1517]), (0x400010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1516, 1532]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1517, 1518]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1519, 1526]), (0x800000002000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1529, 1535]), (0x1880000089010000000001200000000001010000002000000200030004000080090210002000000080000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1515, 1516]), (0x80000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1515, 1522]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1515, 1528]), (0x80000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1516, 1517]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1517, 1528]), (0x800000000000000000000000000080000000000000000000008000400000080000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1519, 1535]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1520, 1526]), (0x40040100000000020000000000002000000000000000010000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1515, 1516, 1517]), (0x2000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1515, 1516, 1532]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1515, 1516, 1535]), (0x80000000000002000000200400000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1517, 1518]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1518, 1532]), (0x4d4470d03d4106091c4078d1219600115751c401554e11416110464380553450010641001650402000404080402000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1520]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1523, 1532]), (0x12040402024002412405040000444000000106000004000404100401000102041000042000010000110510010000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1526]), (0x80000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1517, 1518, 1519]), (0x1000002000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1517, 1519, 1526]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1517, 1519, 1528]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1519, 1523, 1526]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1525, 1529]), (0x80000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1534, 1535]), (0x240004108000008c000010000000008000800000000000800000, [1513, 1514, 1515, 1518]), (0x1000000000000000080000000000000000000000000000004000000200002008000000000000008001001088000000000000000000, [1513, 1514, 1515, 1519]), (0x20000000000000000000000, [1513, 1514, 1516, 1518]), (0x200000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1516, 1528]), (0x40000000000000000000000000000000, [1513, 1514, 1516, 1530]), (0x8, [1513, 1514, 1518, 1519]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1519, 1521]), (0x20000000000000000, [1513, 1514, 1519, 1533]), (0x800000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000040, [1513, 1514, 1521, 1528]), (0x4000000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1516, 1517]), (0x40000000000000000000000000000000000000800000000000000000000000000000000000000000040000000000000000000000000000, [1513, 1515, 1516, 1529]), (0x800000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000004000020000000000000000000000800000000000, [1513, 1515, 1517, 1519]), (0x800000000000000000000000000000000000000000000000, [1513, 1515, 1518, 1529]), (0x20000000000000000000000000000000000000000000000, [1513, 1515, 1523, 1529]), (0x20000000000000000000000000000000000000, [1513, 1515, 1528, 1529]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1517, 1527]), (0x20000000000000000000, [1513, 1526, 1530]), (0x40000000000000000000200000000080000000000000000000000000000000000000000000000000200000000080000000000000000000000000, [1514, 1515, 1516, 1518]), (0x201001040200008000000000081000000000000000000000000080000000000000000000000080004000, [1514, 1515, 1516, 1519]), (0x4000000000000000000000000000000000000000000002000000000000000000000000000000000000000, [1514, 1515, 1516, 1530]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1516, 1535]), (0x8008000000000000000008000000000000000000000000000000000000000000000000000000, [1514, 1515, 1517, 1519]), (0x20000000020000000000000000000000000000000000000004000000000000001000000000000000008000100000001000, [1514, 1515, 1517, 1528]), (0x80000000000000000000000000000000000000000000000000, [1514, 1515, 1519, 1521]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1519, 1528]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1519, 1530]), (0x8000000000000000000000000000000000000000000000000080000000020000000000000000000000000000200000000000000000000000000000, [1514, 1515, 1521, 1528]), (0x20000000000000000000008000000000000000000000000000000000000000000000000000000000000000000020000000000000000100400000000000000000000004000000000020000000000, [1514, 1515, 1528, 1530]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1519, 1533]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1522, 1528]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1523, 1528]), (0x40000000000000, [1514, 1516, 1525, 1528]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1527, 1532]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1528, 1530]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1517, 1518, 1520]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1517, 1528, 1533]), (0x400000000040010200000400c0a00100021008000000000880100000008120848918001041001c4318913b040295081151088141050d5149c0010a14505000514456810d1001518593, [1514, 1518, 1522]), (0x80000800100000020800000020800008800000000000200800080002020004000022904800000000000000160004402000800c00024000400000001000100000000000200000082810406620042000, [1514, 1518, 1528]), (0x8200000000000000080000000000100000000000000000000100000000104000200000000008004080002000408000010012400000000002812800002002000002000000000000, [1514, 1518, 1534]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1519, 1521, 1528]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1524, 1525, 1528]), (0x8000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000, [1515, 1516, 1517, 1519]), (0x900000000104000000000000100000008000000800, [1515, 1516, 1517, 1520]), (0x400800000000020000000004000200010000000000010000000000000000002000000000000000000000000000000000, [1515, 1516, 1518, 1529]), (0x8000000000000000000000020000000000000000000000000000000000020000002000000000000000000020000, [1515, 1516, 1522, 1529]), (0x10000000000000000000000000000000000000000000000000000000000, [1515, 1516, 1526, 1528]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000, [1515, 1516, 1529, 1531]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1517, 1520, 1534]), (0x800000000000000000000000000000000000000000000000000, [1515, 1517, 1524, 1529]), (0x2000000000000000000000000000000000000000000000000000000, [1515, 1517, 1526, 1529]), (0x20000000000000000000000000000000000000000, [1515, 1517, 1529, 1530]), (0x200000000000000000000000000000000000080000000000000000002080000000040000000004000000002040000000005001003400080048042080008008000041008d0100010104000100000000, [1515, 1519, 1523]), (0x2000000000000000000000000000000000000000000000000, [1515, 1519, 1524, 1526]), (0x2000220200000000000200000000000000800000000000000240000000000000a40e00208060000020200220080202000608100200000400200020000018080200, [1515, 1519, 1529]), (0x1000000000000000000000000000000000000000002000000110000000000000000000000000000000040000000008000000000000000000000000, [1515, 1519, 1535]), (0x800000000, [1515, 1520, 1521, 1522]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1523, 1533, 1534]), (0x4000000000000000000000004, [1515, 1528, 1532]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1516, 1517, 1525, 1530]), (0x8000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000200000000000, [1516, 1529, 1533]), (0x800000000000000000000000000000000000000000000000000000, [1517, 1518, 1528, 1530]), (0x20000000000000000000000000, [1518, 1520, 1522, 1529]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000, [1519, 1523, 1527]), (0x800000000000000000000, [1519, 1523, 1533]), (0x4000000000000000000, [1520, 1524, 1528]), (0x2000000, [1520, 1524, 1534]), (0x200020, [1521, 1525, 1529]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1522, 1526, 1527, 1528]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1523, 1527, 1531]), (0x40000000, [1524, 1528, 1532]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1529, 1533, 1534])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs22 :
    Inputs 5443200000 840 316 1080000 985256 0 1 need22 base22 gridL22 gridH22 panels22 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows22 : panels22.ok gridL22.out gridH22.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected22 : Needed14_22 :=
  bands doneL22 doneH22 inputs22 rows22
    (xs := needed14_22) (by decide +kernel)

end SunCheck14
end

-- Raster14R023
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL23 : Grid := ⟨4, 1413, (4, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 74, 79, 80, 83, 89, 99, 104, 107, 111, 119, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 431, 447, 449, 479, 485, 511, 524, 539, 559, 566, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 895, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349]), [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 26, 29, 31, 34, 35, 49, 55, 62, 79, 119, 127, 139, 223, 251, 279, 314, 319, 349, 383, 431, 447, 559, 566, 599, 674, 719, 755, 767, 799, 839, 895, 1007, 1119, 1133, 1151, 1199, 1259, 1279, 1295, 1343, 1399]), (3, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 69, 71, 79, 80, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 485, 511, 559, 566, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 971, 1007, 1023, 1079, 1133, 1151, 1259, 1295]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 127, 134, 139, 149, 161, 167, 174, 179, 191, 199, 209, 215, 223, 239, 251, 269, 314, 319, 349, 399, 404, 431, 449, 479, 503, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 719, 767, 809, 839, 863, 895, 899, 944, 1007, 1049, 1079, 1119, 1133, 1199, 1259, 1279, 1343])], subDigits 0x3ffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000004004000000000000000004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000004 4480 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffbffbfffffffffffffffffc0000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL23 : gridL23.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH23 : Grid := ⟨11, 1641, (3, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255]), [(8, [0, 35, 105, 245, 525, 1085]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (1, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309, 1463]), (2, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (11, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279])], addDigits 0x6000000000002000000000000000000000000000000000800000000084002000000409000000000000000000000410000000600040000061104000000000000000000a00018020000080040c0400040048104c028000000000000000100c080900100001406400002a01a602000411081483204034080822b0008888000084344000142249c521040000002010000000001010014d600000001240e8420508009000000944310218080a00a80000824000200400000040108108c920840220131008422120610082000000104003010000002002088402640188c4424390100010628002c2020244a880000b1048008201038848322203a90c60090004406501801b5d2020039880027a54896086259a10b806188a8042200628825907001290480002052e4021410909800d810d4461751c0704c0641105a182360f80f0aa810a2d0477d198c924b312808aa2463a104888814941c4980d03518c32410b884060d708d4c0611d65bcc824106298ac212b2fa1b8521a03012cc8103ebaca20e3ab96da5112421400d4b28b90c82452c9104e64a418542a2513b141a0412da14452bee1d984d3a62538c698c13250d0234f328c526393609744206f5ac9a470673b120d22435667896a32ba9802a9a82a98c3aa993da868aeb429f84b22b2e5b7cff4f51aefcd27d29d824f671110fc171553588a1e6713d97ed327d28fcfdfc3f1992e82275a6809ae2a00286c448b2349e42a2622e848fa35318064491701b5d5096f5590642e4a05816d36758689d6ea6bf1b0403b52ae8299ee01611f096843208660f69b08e70a2c3728750823fa3f5e44ac73319c45b42e75fa9aa7f26a86eaa6d6abcceeb65aee1a8feacbbabaa6277a432d8d41cb7fff423d4daa65b7fb933ebd5d4f75419de411e1e1e1345eadebfad2ae6fa23cdaebba7188e6aeaf8bc83eeda18acfd1f9b76465fbfc2ebfc4666df5b967ace49427cff6ec9f486f4a6bf4fb010866fd0f5de8e65bf88fc4fcfa7a59a3d072ad5d1f22337aff4fe6f0fc880efaf2b9bc4fd2d03cbe6fa09128651603c998fe1f07c0bf8f1e268b60de1f1ffdc069173f98d2dcbbbb06cee0fb86b3c8fa5c9f93c7fa4b3f8ff9f81c1cdec02f7f5d9de0e053298789febfbaf8a3d37855b7e7fdd929ef6aeb37bd8cea377babae97eedbfd1efbdffd7bb9f7385ca8e7ebd77fdd9fcfa7daf195fffff7bba7ab7ef7be7fd8f3b77fd2feff3bffffefdf9bfdfefb6feddfd7ddfbffbfeefadf6fdbbfeeefcf9defeed58ff77f8df7f7fffffbfe9fbffdfffb7f9fffe7dfefddc2e7fffbf7effbfffbfbef7ff5efffff57f7fdbf7efdffefdfbff7bfffff6fbffefbeffbfffb7cffffffdbfbffbefbbbffffffffdbfef7ef5f7bfbfffeff3ffdff77f7ffefff77ffffddfff3fd7ff5dfff7d5fbffff37fffcffaedfdfeb3fffbfffffdffb3fffff77fffffffe35ffd9dfbfffffffffffdfffddebe7febffffffbfffefffffdfeffffffeeffffbffffffeefdfffbdffffffffeffeffff7effffffedfffffeffff9cf5ffffdffffffaffffffff7fdffffffff7fff7ecffbfffffffefffffffeffffbbf67ffffefffffffffffffffeffffbfffff7fffffffbbf75bffedffffbffffdffffffbf7ffffffdffffffffbbfffffffffb9ffffffffffffffffffffffffbffffeffffffffffffbfffffffecffffffbffffeffffbffffffffffffffffffffff7fffffffffffffffffdffff7fffffffdfffffffffffffffffffffffbeffffffffffffffffffbffffeffeffffff7ffffffffffdfffffdfffefffffff7fbffffffffffffffffffffbfeffffffffffffffffffffffdfbfffffffffefffffffffffffffffffffffdfffffffffffefffffffffffff77ffffffffffbffffffffffffff7fddffffffffeffffefffffffffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffffffffffffffffff7ffdffffffffffffdfffff7f7ffffffffffffffffffffffffffffffffefffffbffffefffffdff7f7fdfffffffff7ffffffffffffffffffffffbfffbfffffffffbffffffffefffff7ffffffffffffffffffefffdfffdfffffffedffffffffff7ffffffffffffffffeffffffffffff7feffffefffffefffffbffffffffffff77fffffffffffffffffffffffefbdfffff7fffff7fff77ffffffbffffefffefffff7fffdfffffffdfffff77ffffeffdfffffffeffdf7ffffffffdfffffbffffdfffefffffbfffbffffeffeffbffffefffdffff3ffffdffdfdfffffff3fefffeffdf7bfd7fbff9fffff7df7bd5f9ff3febfdfefdffdffbfff9ff3fefdf7fbf77fcfffffaafbfe7f8ffbbf7feff7f7defbdfef4f7bff7dff99f7def6ff7f977bef77e7f9fe1cb7dff9bf7df77feffcffbeb3fafb6e31afafc3bdf69b63dabf5f5befb5dfb4ff0fd3ee795fc3cc7cb7bddfdef17c3ddda1df7ca78ca6caa29a7bc7e2e51dcfa4e320f0da4fcf60a67bee91e8be42962b4970cd3ee7b1789520c65145410f11e1bc9b2cc3004 1100 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH23 : gridH23.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R023
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need23 : Fin 14 → ℕ := ![143, 77, 891, 25, 1024, 27, 1, 1, 4725, 1, 1, 891, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base23 : Fin 14 → ℕ := ![77220, 41580, 17820, 2700, 1024, 540, 1, 1, 18900, 1, 1, 17820, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels23 : Panels := ⟨1, 540, 8478, [], subDigits 0x2 9456 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1001000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [15, 16, 18, 19, 20, 22, 23]), (0x1000000000000000000000000000000000000000000000000000000000000000000, [16, 17, 18, 19, 21, 22, 23, 25]), (0xffffffffeffefffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [16, 18, 19, 20, 21, 22, 23, 25])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs23 :
    Inputs 5443200000 840 412 1080000 621011 6 0 need23 base23 gridL23 gridH23 panels23 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows23 : panels23.ok gridL23.out gridH23.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected23 : Needed14_23 :=
  bands doneL23 doneH23 inputs23 rows23
    (xs := needed14_23) (by decide +kernel)

end SunCheck14
end

-- Raster14R024
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL24 : Grid := ⟨7, 1135, (0, [0, 1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 111, 119, 125, 127, 143, 149, 159, 161, 167, 174, 191, 209, 215, 224, 239, 242, 269, 279, 287, 299, 314, 323, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133]), [(7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 27, 29, 31, 35, 39, 41, 44, 47, 49, 53, 62, 63, 69, 71, 80, 99, 111, 125, 149, 159, 161, 167, 174, 242, 314, 377, 383, 399, 404, 419, 447, 485, 503, 511, 524, 559, 639, 674, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1133]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 125, 127, 139, 143, 149, 159, 161, 167, 174, 188, 191, 209, 223, 224, 239, 255, 269, 279, 299, 314, 319, 323, 335, 349, 377, 399, 404, 419, 431, 447, 449, 524, 539, 559, 575, 599, 629, 639, 671, 674, 699, 799, 809, 839, 959]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 199, 209, 223, 224, 239, 255, 279, 287, 299, 314, 319, 323, 349, 359, 404, 419, 431, 447, 449, 524, 539, 559, 566, 575, 599, 629, 639, 647, 674, 699, 719, 899, 944, 1007, 1049, 1079])], subDigits 0xe8000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000000000000000000000004007fffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffeffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbf10000000000000000000000000000100000000000000000100000000020000000000000000100000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000000000000000000000004007fffffffffffffffffffffffffffefffffffffffffffffefffffffffdffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff8000000000000000000000000000100000000000000000000000000000000000000100000100000000000000000000800000000000000000000000000000000000000008 4692 0xe8000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000000000000000000000004007fffffffffffffffffffffffffffefffffffffffffffffefffffffffdffffffffffefffffeffffffffffffffffffff7fffffffffffffffffeffffffffbeffffefbefbf10000000000000000000000000000100000000000000000100000000020000000000000000100000000000000000000000000000000000000000000000000000000004007ffffffffffffffffffffffdffffefffffffffeffffaffffb6da0000200000000036f3fffefffffffe000000004dc0000000000000000000000000000000000000004007fffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffeffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbff80000000000000000000000000001000000000000000001000000000200000000000000001000000000000000000000000000000000000000000000000000000000040000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000004100001041000e8000000000000000000000000000000000000010000500104925ffffffffffffffc90c000000000001ffffffffb240⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL24 : gridL24.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH24 : Grid := ⟨13, 1617, (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1397, 1529, 1573]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (2, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122]), (4, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 441, 497, 665]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223]), (8, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319])], subDigits 0x81723048c56215e03351c240c786c5b82fbe57ed74efd63cfef8c57fd6ee7b77b2fb6fbaff7abf43ffc3fbfbff7bf9e5f5df9d7c5da7ffddfb7bff75fffbf7fbdbfaf9fdd3bdbff3fdefff74ddcbf77ffdffe87fdffcbdff7bffff755fb65f3df95dbfbfff7ffffbadf7ff7ffff7fffeffbdfffff7ffbefdfffbfdffeffff7ffffffffffff7ffffffffddffffffffffff7ffefff7fffffff7ffefffffffdfffbfffffff7ffd5fdfffffffffdfff7fffffffffffdf7ffffffffeffffffd7feffffffefffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 16872 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000000000000000000040000000400000000040000004000000000004100004000000100000100004000004004000000000000000401044000000000000001140040005000000000000000040104044004004005100041004000000401080000100014011440010054000000d4000415414411401505001110400000114000014011001401114500140554081410504114110401401d1401150544150219451071441441054114144155455441441c54110401001445010054051751010055551542555c425051554115d17510dd00554714175331146c711c0ec130d61451745055815734501413596915b1551e351cd5c1c577fd55b478d555edd155e4df7527dd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH24 : gridH24.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R024
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need24 : Fin 14 → ℕ := ![143, 11264, 891, 1, 35, 27, 1, 1, 27, 5120, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base24 : Fin 14 → ℕ := ![77220, 11264, 17820, 1, 3780, 540, 1, 1, 540, 5120, 1, 6237, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels24 : Panels := ⟨1, 540, 3405, [], subDigits 0x4 20068 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffbffffdfffffffffdffff5ffdf6db4000000000000006de7fffdfffffffc000000009b8000000000000000000000000000000000000000000, [6, 7, 8, 11, 13, 14, 16, 19]), (0x20000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000, [6, 7, 10, 12, 13, 14, 15, 18, 19]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 8, 10, 11, 13, 14, 16, 19]), (0x20000000000000000000000000100000000000000000000000000000000000000000, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]), (0x20000a0000924bffffbfffffffff9018000000000003ffffffff647effffffffffffffffffdffffffff7dffffdf7df7e2, [7, 8, 10, 11, 13, 14, 16, 19]), (0x20000000004000000000000000000000000000000000000000000000000000000000000000000000000000800, [7, 9, 12, 14, 17, 18, 20]), (0x20000000082000020820000, [8, 10, 11, 12, 13, 14, 16, 19]), (0x1d, [8, 10, 11, 12, 13, 16, 21])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs24 :
    Inputs 5443200000 840 31 1080000 1258897 3 0 need24 base24 gridL24 gridH24 panels24 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows24 : panels24.ok gridL24.out gridH24.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected24 : Needed14_24 :=
  bands doneL24 doneH24 inputs24 rows24
    (xs := needed14_24) (by decide +kernel)

end SunCheck14
end

-- Raster14R025
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL25 : Grid := ⟨13, 1253, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 188, 191, 199, 209, 215, 239, 242, 255, 279, 287, 314, 319, 323, 335, 349, 359, 377, 383, 431, 447, 511, 647]), [(10, [0, 5, 8, 11, 19, 24]), (12, [0, 77, 154, 231, 308, 385]), (13, [0, 143, 429, 572, 715, 858, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (4, [0, 1, 2, 3, 4, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 26, 27, 29, 31, 34, 35, 41, 44, 47, 53, 55, 59, 62, 63, 69, 95, 104, 111, 125, 127, 139, 159, 161, 223]), (9, [0, 1, 2, 3, 4, 6, 7, 8, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 167])], subDigits 0x1 15660 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL25 : gridL25.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH25 : Grid := ⟨10, 1667, (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279]), [(10, [0, 165, 495, 990, 1155]), (6, [0, 128, 256, 384, 896, 1280]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (4, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553, 889, 1113]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265, 1485]), (5, [0, 5, 10, 15, 25, 30, 35, 55, 65, 75, 100, 115, 135, 155, 205, 235, 275, 315, 415, 475, 555, 835, 955, 1115])], addDigits 0x10000000000000000000000000000000100200000000000000000001000000000002020000200008010000020001000010000a080080000000002080110080880282800c802000008108840c00006b80048302100400020001000204008090043009b249000818010c8434802188042a87181cd8072a0001a04428088041920791047ca0f2080692e40a2182a5590829c0b3a00592d4200e3c1a386201a228002b2aeab412760b10942c8bf0c058c4d42093bd1da887efd426324155d6a8d13dde76641f4dfd92fc4f3e153fe716b7b4c0ccd930eec7d406bb025eb2693f943bfd1e5db24d7461abe8fd7087e77b858db1b2b13f44ebfcde3f43f9b5dbdd6d962e5e53fdf3cddd3fdd3f7edff837dda9b81f75aef1e63c8f6fbbc975faf4ad73c2c099c50dc05ce977c47877efce7dd2edc605135ee6373d79359a7fb55fabcf9ebb0ceaa074bd3adbda6edf63efa5f91b297cafc3b43d67c863b95f571bf16afc83a5f5509f7a5fba9db07a6af9c2cafe762497caf7a94e017c3003372dfacaa7f5ea88dfb0a8991a85f0eb5c0ff9fcec1fc7dae4ff83cdc19fa8d199c83b2cc21d39a0e301b3d683ac8dcb604a9ba8d734b31d00acfa0cd0a9accb892fd92beeebfbba8fb6d9d2ec60b7e732f9c81f1af33eb6f7edb78cca4db6463b600a267a33eef965a3d36ebabe7ecefabea2b16d736979a26a9ed05c8153dbfae8e190f1d44ffe8a02cc0d56e10c4b96efde106fdb3a1edf3fbce6f3f699e44a1f1f9000d25636367964134002c4c2be3842a280225e8c4c22620f7455210749d0ee6329f683a8ea4ce97aac2ea7e235b163e47e18e7afb6d5e89a66b0e952ea68cc1f13ae0e9f7c74fca176c8075fcfe2e772b8fd0364e17bedcf4a5d3cf63d12ffec2d5c6bfc9fff928f2b76348824ccdb77c4e3aeffb3ee6f777868a4afe3feeff647e36efcbc87937fdf726f6682f36e707d5f24feb748ede75df43d3fb2ffcf3cbce36bf22a7e9b0ff6f7fe7bffe97668adfef568bfff17f7ffff7f8bbe66ab7ff7e7fdbcef6ce67efc775fbef77fef9fc3f9e9e677ffe3ffa3dbe7ffff729ffafdddafbadf5aedbdfd7efffffd7fffbdfffb69dff6befedfffe7ffeff7ef775affffefcfffeebf7ffbffe75def9fdffb7fff7efcef3ffbafefdf6efbfbdf7ffedb3baf6bef74bebfa77bee7efff7af7b73dfffbedf7afdfffdfafefeffffe73e7ffffd7e6efcff9ebbfb8ffffffbfffffefe4e3feefeddb6f5fdd5ffeeff3f77ffebe7feffffcefbeffffefffdbffe7bf77befffffffeefefffdbf3ffffedaffe7feff3ff6fdff6feff7fefeffefd8f1d7ff7ffe3fffefbef7bf9fffb8fffdff7b7ffbcfe7fffb92dfeeb3faeffdf6ef6bf7fffeffe77efeffbf7eff76f77fbfffddbfe7ffcbfe5ffffb7bfebfbdfdffdfafffffe7fed6fbeefeffcebff7ffbfffff9feffdbfff39f3fbbeebfefff7fffefffeffbfbbffee71c7efeffbffffbafbfffffbb6feb74ffffeff3bfde57e9fffbfff3fbffafff7ffbffeea3dfefbff9ffffbbffff783dffe77bffdecfdf7ffbf7ffff8f5fffbafdfefffffdf8bf6befb5fdbd6ffefffe7afe7f7ff9efbdb2a9ffab4bf7ffaffff9fbe0abffffc7fffcadf7fffebffb777fbfadfdffeffb5b3feff3fbffffde6faeff919be1fff7b3faff6bdfbc3affeeffa9fe7fb7e53aeffaceadfbdbffffff6bfddffbf5bfff8fabd42edbff7aafefeffffbffffbfffceffffef59afbfe77feffbffed7e69fed3efebfc7bb6ebf9a66ffffeacedddffbfadd79bbdeffb9bfaee7a8ceeb7fffffe7feaffffaffff8bff9fb7f7ccf1fdaedfff9fbeca87dfdfef8aafc87ff9df77f5eff7fd74fffbf7deff7bdbf1febf9a7fd7bfbecff3bdfebfdbfff1f3fbcee7ff7cef9f67fbef3fef3efeb2be8dafd79ff3ffdff68fe5efeeb9ffafdfe7bfdadffeeff7bffe7fee9f76fff7fbbeffbff6efffb6edbffcfea7fffef53aaf777f9f6fedf9efeffffefabd7fd7afbd9f4fe8ffaca8d6fedf37ffefbceee9ac6df7fafdaf6e7abaaffcbfafeeeebdfaffdf8efbee7acffbf7feffefafee3ebabffbd8baff9bfefdcfbbe773abeef8f6d3feaffffd3fea9b6af6ebeffb3a97fb66fbeabbe7899eabbbe1bbeaf3b6e77faefafcb73ba3aec7b22c72bcf0be55aebb8eaf87ee7ea3452cce2ed7633a79bbcb1112a5fba4f82e77c38c02be334fff2d38ead7eeb800b799aaa1eb7279aefe2c92badb77699fd60dcf301f14e93c2558816e253262bb3e89ae5008462b5c81a08f817231221d2e0af8068040ef00099060822212aa8e1be690a401bae910bcca812e022ea8812b00017ab82e101111089ae080b00089908418ca0388008b40848000809c00400018808001a4202010080000080002108020000208003099200020002001024080aa0408e1101e8903ae01042042b300208400201002828000100001088900029010000024881011c000280001600a2080280022008160890208a401000282a004008020020020800008 688 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH25 : gridH25.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R025
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need25 : Fin 14 → ℕ := ![143, 275, 891, 1, 1, 189, 25, 256, 27, 1, 1, 22275, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base25 : Fin 14 → ℕ := ![143, 29700, 17820, 1, 1, 3780, 2700, 34560, 540, 1, 1, 89100, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels25 : Panels := ⟨1, 540, 900180, [], subDigits 0x2 16236 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs25 :
    Inputs 5443200000 840 289 1080000 1329589 0 1 need25 base25 gridL25 gridH25 panels25 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows25 : panels25.ok gridL25.out gridH25.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected25 : Needed14_25 :=
  bands doneL25 doneH25 inputs25 rows25
    (xs := needed14_25) (by decide +kernel)

end SunCheck14
end

-- Raster14R026
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL26 : Grid := ⟨12, 1001, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 215, 224, 239, 242, 279, 299, 314, 319, 323, 335, 349, 359, 377, 404, 431, 447, 449, 479, 485, 524, 539, 566, 599, 674, 699, 719, 755, 767, 809, 895]), [(0, [0, 143, 286, 429, 572, 715, 858]), (10, [0, 1, 13, 15, 17, 19, 20, 24, 62, 79, 80, 83]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 26, 31, 80]), (12, [0, 11, 22, 55, 88, 99, 220, 286, 297, 341, 374, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 31, 34, 41, 44, 62, 63, 69, 71, 134, 139, 223, 242, 255, 314, 319, 323, 335, 383, 447, 485])], subDigits 0x6c 11960 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL26 : gridL26.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH26 : Grid := ⟨10, 1642, (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279]), [(10, [0, 165, 495, 990, 1155]), (6, [0, 128, 256, 384, 896, 1280]), (5, [0, 35, 70, 105, 175, 245, 385, 525, 805, 1085]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279])], addDigits 0x10000000000000000000000000000000100000200000010400000100000000040002042001000006821808001000410414401010000001008010010010100120000050200210408409400088000700104e6003030000028210188203111181247320611922244302104c0200522094244e40048641350d8100243000180203119412e50a1051248274200005308f48080724fdce9864ba230805f30e3090402cd7108d4fec725b0a2bb3010d38b9424c3f716d94317d8f42336abb8d80018a354801590e18110931ddcac94281aa5ff16a8d4b0d3a7f9fb007ee7112acf31ed6279d26dd94f9ae6bbeeaf9acbbf31a88cb7ff3d79369ffbe5b8edee699d587b8a4eebb0d76d97efdf7ea3e278bd9cab2378ac8ee90118e5c2a2b79f73a6509b03fc8583a516eb42709abf667a65b2fa031cc71cb9b5f1cb25ba76d9fb67d5fb1f515b9054b69642b4c003e27beda4f049148449d1922bdd08b09ec275a9b8ff9775b20914ea063017a719d8e1a27078903e172144e440836c0436722787105dd59ff8d5663a00c9232636182e22f92697461682a5a3c3d38e030012ca9769ee6550324b757620dd94c54070a615589d4731e701611ab0fc3623b40ace3d320b7d0d56055f1071501b1dd713011c614067bd771e65722bd61fa06b2a035e5cfbb970f7ef2a0a7276b7a99016c42461239109ad463a78d7530e61ce9705f20c46ef77af8d4ed2cd3e0e617288210207b0353a1c0440821b654520904e7be966827002c41149e441c74635e6942af92d223f2f13570e8dc32f00671e3d324b2483fd284b787e924c14b8b8da57b99b6a0fd88cbcd879f1174f6c30544761f68e8e6c6aba36ac84361eac4fc7a7dbc624d65c0aaafc3ee97cd699ac09b9fbd62f59fec6a3b6b2e11c2be67f23ff7dfee839fb72f236dbee5602be4a47b3e79fbaeabfef730e5e46bf06eae753ecb86ada3fab4fa9365de8665e6ef79d2ad5ee16bf2f2bc23acfbffcaee5f7b7fdf5b6ffe2edef9bfcefe7fe1fdf378f687be7aaffff8eff2ffe79ffaef36edffccfedf8ffdfaa5d3b7fdfe3bcff7facfefb39cfddf649fff35bffffcfefeedffbffdfb77ffbee8f3fffbb7fdf7ddfcffb93dfefff6deeff7ffedfffefffeffbffefc7a9ffefbebffdffffffefdfffeafdfdcffff3f3deffdbff3ffddfffeeff9ddbcffe9fefb6bfd7bfd3ffdffffdffbc7fffffee4fffbbdfc67dfff7fd766bfff7edfdfbdeff7fcda7ffeffafefff7fef7bfeeafdaefff6ff8ff2ffff9feeffeffb3dbf6efbedf7ebbef8e7fffffdeef0ffbebbeffedeffbfffffdecafbcadfbfa7bbaf9ffdef2bbdfdff96af3febfffffa6ff0b9bee9fdfef3f7fffeb3dbbfbfdffbfadfbfefe7bfbeeffaffffcbefffefeebffadfe79efffffefefdffb7ef7e3ae5fefbf9ff9dfbdf3ff9fafefbafcdeeefbefdbdbfffefbf57ffffdfefef7ff7effdfff679f6ce97ffbe21f3d2bbefffebbefffb7d9ee9efffefffadf67c0babe3bfffebe37ab7f6c9e7faef7fefab7ffbffde8bfe9eeffeefbeff7febfffeaeffbb6ff0f96ffeae96f5eaf6eefeff2eeafebafedbffbabf87aff7f3b2ebe7faefabfebb4bfebadea7abfe6fbeebeffeabbd67df9b3cbeefba5fb9cabefdaafacce9bb3efba0ecb3f9f8f271fefdfdf0b9efd6fbf9fabfca6e9a7bf9eefb4f7abf93e7ed3becefbb5ffaeec4efbea5e6aeb2ebeebffb3e7f79eafef0a7fb7eefbfcff3bb2f6ab01f6bfefde7ffdfefe3a7a9dcbf3fd2abbecef7bdb9feffbfeeaf4bfaee3f62bfbefeebf7f9feffbe2f3ffbcffeefeabe7d78f9edbb2cfdcfd6b1bcf6efa8efbff6fee77ebca77c7deeedf95fef7f7ebfad6e2fbfdfe7eb76fbbc4af6ffaadcf8ddebbae95fd9f4e6b3ff7dfafdaf79edeb78fcdd6a7f75ffefcffff7fedbfebbd3faf3757ef79e3bffefe7e7ebfbf6fefd3ffff9b8ffff7dfdfafa6fbcfbba836fd0fbf26e5d74fbe4f271bfb1f820bf2e98cfdc73f7d471ed46731ff2897fc3ff64df7d53cd5ad6cd5f743f5de1175efcfaf971715ff45dfd7077ceff76f79bedf5feff6f2453ed8f6ff1a9df4bb75c3e19325c726f4f5a67b5b9e96e6d011c3a8a2dc2b1776bff5fd77ae3f2bca9aca172afabc9a3d528a9d1ea9fdf42dbd083b29ddc2925136ed6659ea374ae4d52aa1a079f349ff478ca6c7e069d732b8d3a3f14da8862517385d0c4178253a4a530c915904504d26bd410319da0e60808fa962c322910080ca0136210c984eb6429a01003014da101182c42061173874011c50cf1551172010017248645e1031906970413120c86476113034400821b34960c4413c9153600149034000064103000061100002 1356 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH26 : gridH26.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R026
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need26 : Fin 14 → ℕ := ![143, 275, 891, 1, 1, 27, 175, 256, 27, 1, 1, 22275, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base26 : Fin 14 → ℕ := ![143, 29700, 17820, 1, 1, 540, 18900, 34560, 540, 1, 1, 89100, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels26 : Panels := ⟨1, 540, 886680, [], subDigits 0x2 15712 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9400000000000000000000, [1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663]), (0x6bffffffffffffffffffff, [1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1663, 1664])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs26 :
    Inputs 5443200000 840 169 1080000 1420951 0 1 need26 base26 gridL26 gridH26 panels26 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows26 : panels26.ok gridL26.out gridH26.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected26 : Needed14_26 :=
  bands doneL26 doneH26 inputs26 rows26
    (xs := needed14_26) (by decide +kernel)

end SunCheck14
end

-- Raster14R027
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL27 : Grid := ⟨13, 1025, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 24, 27, 31, 34, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 139, 143, 149, 159, 161, 167, 174, 188, 191, 215, 224, 239, 242, 255, 279, 287, 299, 314, 319, 335, 349, 359, 377, 404, 419, 485, 524, 539, 566, 575, 629]), [(0, [0, 143, 286, 429, 572, 715, 858]), (13, [0, 143, 286, 429, 572, 715, 858]), (10, [0, 1, 2, 3, 6, 7, 11, 19, 20, 27, 44, 63, 314]), (4, [0, 1, 2, 4, 6, 7, 9, 11, 13, 14, 15, 17, 19, 23, 26, 29, 31, 35, 39, 41, 44, 47, 53, 55, 59, 63, 71, 80, 83, 89, 95, 104, 107, 111, 119, 127, 188, 215]), (9, [0, 1, 2, 3, 4, 6, 7, 8, 9, 14, 15, 19, 20, 26, 27, 29, 34, 39, 44, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 319, 323, 335, 377, 383, 419, 431, 575])], subDigits 0x1 12420 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL27 : gridL27.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH27 : Grid := ⟨10, 1708, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), [(1, [0, 165, 495, 990, 1155]), (5, [0, 128, 256, 384, 896, 1280]), (4, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553, 889, 1113]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (6, [0, 5, 10, 15, 25, 30, 35, 55, 65, 75, 100, 115, 135, 155, 205, 235, 275, 315, 415, 475, 555, 835, 955, 1115, 1675]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279])], addDigits 0x20020a00000a0002200002a00021a0a20aa02008002202a6a2020280a206002aaa1a2882808e8aa0f2ca129a8232a200aaba6842f8e229286802ea0946a2e90322c09a2ea00fea3026e8a00ca282d6e30b22a012be86803f8618aaee0090ab19e88ea448ee42e81002faf00eeab94efe3843faa907aaa70eaaa396e5e28fead29fe3c0bff0847eab2c7ea115febec8fefa48dfd68cbfc6d9abf6c49ece05ea7b0bfebabbfed853fafaabfa689fefb8bffafeefeba3bffb232ebbfb5ffbd36af2bcbfaaaaffba11afef92fbefc3e6ef1bbf7f5bfe76effbfae3ffd1ffeffeaffefdeff6f897f7fb9ffef67ffb723fefb7efeff27ff6eaf7ffdcbff6dfdffff2ff8ff37f7dbaff3f1ffffe7bfffebffff667febfefff7f6feff687eef9fffb76bfbe6f1ffef1ffeffefffde7ffffd27f7fcfdeef5affef1fefdfbfff1d57ffee39f76af7ff7eebfefe6ffbdfebfbff6ff6debfef67afffc7cffb723ff4f7bedbf25ed5d7fff2c2ff4d6ffefed5ff57e4ffceb3f67f4bf67abfe6f6f3fdfe5ffe7cafdfebbffef1e776fbeff6ebdffeeffffc761fe7fd7fdef7eff5e9ff5ebeffff7ffff7fbf7bfb6ff7e3bffd7bffceff7dff7e37efef7fafff7fff777fffff7effeef7eefb7f77f67ff7fb7ebfefffeeffffffbffff7dffce7bfeefafffefadef6f6ff6ff7ffe62d7fdfe6ef77e67f7fef7ffed37fffbfff7fbfffbf4e7fffa5fffef3fef7a7fffff7fffc1ffffe7ffffffffdcf6efffbffe7eeffffe6ffff7c7febefffffe67ff7fd7eeffff77dfd7ffebdfffffffdfff7fffefffdeedf7efeffffff5ff7fdffffffdffdfeffffffbfed7b7ffbfefffee67fffef6fffff7ff73fff7fffffffeef7ffedfffffffff7ffffffeffffffffffcfffffedfffffefffbfffffffff7fffffffffffff65fffffefffdfffffff6ffffffffffff7fffffffff6efffffffffffffffff7fffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffdffffffffff7ffffffffffffffffdffffffffffffffffffffffffffffffebffffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffffffdfdfffffffffffffffffffffffffffffffffffffffffffffffffeffffdfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffffffdfffffffddfff7dffffffffffffffff7ffffffffffffffffffffffff7ffffffdfffffffffdfffffffffffffffffffffffffffffffffdffffffdfffffffffffdfffffdffffffffffffffffdffffdfffffffffffdfffffffffffdfffffdfffffffffffffffff7fffffffffffffffffffffdffffffffdfffffffffdfffff7dffdff7fffffffffffdfffadfffff5ffffffffffdffffffffffffffffffdfffffffffffffffdfffdfdfffffff7fffdfffffffffffffffdfffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffdffffffffffffff7fffffffffffffffffffffffffffdffffffdffffffffffffffdffffffffffffffffffffffffddfffffdfffffffffff7ffffffffffffffffeffffffffffffffffffffdffbffdfddfffffffffffffffffffffffbfffeffffffffffffdffffbffffffbffffffffffffffffffffdffffffffffffffffffffffffdffffffdfffffffffffffffffbfffe7ffffffffffffffffffffffdfffffffffffffffff7fffffbffffffffffff7ffffffffffdffffffffffdfffffffffffffffffffffffffffffbffffffffff7fffffefffffffffffefffffdfffefffffffffffffffffffffffffeffffffffffeffffffffffbffff7fefffffffffff7ffffefffffefffdff5fffffffffffffffffffffffbffffffffff7bffffeffffffffffbf7ff7fffffbffffef7ffffffffffe77ffff75fffff7ff7fbff7ff4bffff6ffffffffb7fbfffbffffff6fffff65ff57f5fdbffffdfff7ffbfdfffdddffbfffffffbbffdffdffbf7bff7f77ffdee7fefe4ffdfefffd76dffeb77ffef3dffbfd5fbfe77ffdf33ffffe5ffed6fffdcfb7ffb8ffff76ff9f31fffbb9fff733ffbe61d3fd63fde98d7bfec7fdbb4fffd9d7fbb15fcdff0f9ce31fedf6ff67f39febc85f57ecffff07bd1facfdd549fb4ff37d79ddff1e31b8b677ff5f6fb9480bffb807d9731fdcebaffb518f51f2bdd3fa66d1d85fda801f4a807f37286b5a885ca709b74c895a9c0164f919fed440ae2927d69c03ef42a370d0a9e25a05d02100f1c08ce6e35a76841721864d6ac25e0f80380605b9b410302030d70520fb4121581622b4a60034000108000010000618000388010450810784b00580200046040c81281465801c40c8c4050849090040a400ab0a02064920fd080190200488480a006100680003104000200008 740 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH27 : gridH27.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R027
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need27 : Fin 14 → ℕ := ![143, 11, 22275, 1, 1, 189, 256, 25, 27, 1, 1, 891, 1925, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base27 : Fin 14 → ℕ := ![143, 5940, 89100, 1, 1, 3780, 34560, 2700, 540, 1, 1, 17820, 1925, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels27 : Panels := ⟨1, 540, 922320, [], subDigits 0x1 17028 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1709, 1710, 1711, 1712, 1713, 1714, 1715, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs27 :
    Inputs 5443200000 840 58 1080000 654625 0 1 need27 base27 gridL27 gridH27 panels27 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows27 : panels27.ok gridL27.out gridH27.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected27 : Needed14_27 :=
  bands doneL27 doneH27 inputs27 rows27
    (xs := needed14_27) (by decide +kernel)

end SunCheck14
end

-- Raster14R028
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL28 : Grid := ⟨13, 1380, (3, [0, 1, 2, 3, 4, 6, 8, 11, 13, 14, 17, 19, 20, 24, 26, 27, 34, 39, 41, 44, 47, 49, 55, 63, 69, 71, 74, 79, 80, 99, 104, 111, 119, 127, 134, 143, 149, 159, 161, 174, 188, 191, 199, 215, 223, 224, 239, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 479, 485, 503, 511, 566, 575, 599, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295]), [(0, [0, 1001]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 15, 20, 24, 26, 27, 31, 34, 35, 39, 41, 47, 53, 55, 62, 69, 71, 74, 79, 80, 83, 89, 95, 107, 111, 119, 125, 134]), (4, [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 47, 62, 63, 69, 79, 80, 83, 104, 119, 125, 127, 134, 159, 161, 167, 179, 188, 191, 215, 242, 255, 269, 314, 319, 323, 383, 404, 419, 447, 479, 511, 539, 559, 575, 629, 639, 671, 719, 767, 809, 863, 944, 971, 1007, 1023, 1079, 1133, 1214, 1279]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 79, 80, 83, 89, 95, 104, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 179, 191, 209, 215, 223, 239, 251, 255, 269, 279, 319, 323, 335, 359, 383, 404, 419, 447, 485, 511, 566, 639, 839, 895])], subDigits 0x219e8 17640 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffff7ffffffff7ffde6980000002080000000000010000000080000000080000000000002000080000000802000080082000082080002000000000080000000000002000000800000000800219e7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdf7fffffffffffeffffffff7ffffffff7ffffffffffffdffff7ffcffff60d00c20e3080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000020800000000000100000000800000000800000000000020000800300009f2ff3df1cf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL28 : gridL28.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH28 : Grid := ⟨11, 1721, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 154, 165, 187, 209, 220, 253, 319, 341, 374, 385, 429, 451, 517, 605, 649, 682, 693, 759, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), [(10, [0, 165, 495, 990, 1155]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265, 1485]), (5, [0, 5, 10, 15, 25, 30, 35, 55, 65, 75, 100, 115, 135, 155, 205, 235, 275, 315, 415, 835]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319])], subDigits 0x210000080000000000000000000000200002008400000016000500484c808934aa0904c358640600c8944430704da4bb891cedc96fc68b8c822924986f08fa89aebacb0e25efc2ccca9cfae9dfdffdf7cf5f2ffc4db5beeabb93d9fb2a4a673a5f6fffe7fd7fee7feffefcbf5dffd7fbfff7d7fff77b7dffeff7ff757fdbfdfff7fff3afefab9fe5f7ff3fbefae77efe7fbfdffffabff77f9fbffdf7e7fe7ed777bddaffff7ffaf7ff7fbffe6bffefeff3fffeff7beefffbaffffffefeffbffdfffbfffbbffefb3fff6efffffffffffffdffff7f47ffffffdbffffffffffffffffffffffebfffffff7faffffffeffeffffffffdfffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffffffff78 16088 0x100000000000000000000000000000000000000000010000010000000000000004000000100000004000000000000000000000000000001000000000020000000000000004000000000000000000000000100000000000000000004000000000040000100000000000000000004000000400000000400000000000000008004001010000000010000010000000010000400000000000004000010110000100025001004100100000000104800002300000418140008d0045004015511412002410003440554814044013047433d0458003451553253e5355055115555beb77d675615355154d7c35075544179df75b3d159924c5df4cf5557875df5d5e8d5ff7d5e55678f45e79dff57df257d9d57f5f7de3d179e7fffdffcf5fe745f5eff7bdbf5968f57d57fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH28 : gridH28.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R028
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need28 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27, 25, 1792, 27, 1, 1, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base28 : Fin 14 → ℕ := ![1001, 29700, 17820, 1, 1, 540, 2700, 1792, 540, 1, 1, 89100, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels28 : Panels := ⟨1, 540, 929340, [], subDigits 0x4 19948 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffff7ffffffffffffdffffff7ffffffff7ffde618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1723, 1724, 1725, 1726, 1727, 1729, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752]), (0x8000000000000000000080000000080021967ffffffdf7fffffffffffeffffffff7ffffffff7ffffffffffffdffff7ffcffff60d00c20e30800000000000000, [1723, 1724, 1725, 1726, 1727, 1730, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1723, 1724, 1725, 1726, 1727, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752]), (0x300001f0ff3d71c75ffff7df7fffdff, [1724, 1725, 1726, 1727, 1728, 1730, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753]), (0x80000000208000000000001000000008000000008000000000000200008000000080200008008200008208000200, [1724, 1725, 1726, 1727, 1728, 1732, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs28 :
    Inputs 5443200000 840 49 1080000 1154369 0 1 need28 base28 gridL28 gridH28 panels28 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows28 : panels28.ok gridL28.out gridH28.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected28 : Needed14_28 :=
  bands doneL28 doneH28 inputs28 rows28
    (xs := needed14_28) (by decide +kernel)

end SunCheck14
end

-- Raster14R029
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL29 : Grid := ⟨12, 1264, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 511, 524, 539, 559, 566, 599, 629, 639, 647, 671, 699, 944, 959, 1079]), [(4, [0, 1, 3, 4, 5, 10, 11]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 286]), (12, [0, 11, 22, 33, 44, 55, 77, 88, 121, 143, 187, 209, 220, 297, 341, 374, 429, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1177]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 26, 27, 31, 34, 35, 39, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 111, 127, 139, 159, 161, 167, 209, 255, 279, 323, 404])], subDigits 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 5928 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL29 : gridL29.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH29 : Grid := ⟨9, 1803, (1, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435]), [(5, [0, 128, 256, 384, 896, 1280]), (6, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (4, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 203, 217, 273, 329, 413, 441]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559])], subDigits 0x2148930001802404480014210a2a62a04890004c3a84a4b204a328fb4bb4c9e9e6feffeb1fcbfc96bb29cb7be66fefafa6bf7e4f7ddedeff2efbffffff7fffbc7fbfafdff67f7cfdfff5aebeefffffeb37effebffffff9ffeef7f6ffffdfeffffdffafffff7fffffefbeffffffffffffefffffffffff9fffffbffffefaffffffffefbfffffffffbffffffffffffeffffefffffffffefffffffbfffffffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff8 12616 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008000000000000000020100000000000000000000000000000000000080000000082000000000002000000000000200000001000000200a00920020004020a80008801100020108800020050d220022080a313090030006902483880a0a082580910c89590803899b9289a2122d48b62a6a9a21fc88a1828828b2a28dbab6d319262e8f17eec7db1b3e1edbefbfe3fef77f78f5f864f3f7bb2deffbd6efb3ff7ff5e7afeedb8f69bffb77deffabfeb3ff3efffffb9ffdbbfbef9affff7af3f3f7ffeffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH29 : gridH29.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R029
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need29 : Fin 14 → ℕ := ![143, 11, 891, 25, 1, 27, 7, 256, 675, 1, 1, 891, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base29 : Fin 14 → ℕ := ![143, 11, 17820, 2700, 4, 540, 3780, 34560, 2700, 1, 1, 17820, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels29 : Panels := ⟨1, 540, 1947252, [], subDigits 0x4 17948 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3607, 3608, 3609, 3610, 3611, 3612, 3613, 3614, 3615, 3616, 3618, 3619, 3620, 3621, 3623, 3627, 3628, 3629, 3630, 3631, 3632])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs29 :
    Inputs 5443200000 840 337 1080000 854151 0 2 need29 base29 gridL29 gridH29 panels29 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows29 : panels29.ok gridL29.out gridH29.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected29 : Needed14_29 :=
  bands doneL29 doneH29 inputs29 rows29
    (xs := needed14_29) (by decide +kernel)

end SunCheck14
end

-- Raster14R030
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL30 : Grid := ⟨13, 959, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 799, 809, 944]), [(0, [0, 143, 286, 429, 572, 715, 858]), (13, [0, 143, 286, 429, 572, 715, 858]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 575, 629, 639, 647, 671, 719, 755, 767, 944]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 599, 639, 647, 671, 674, 699, 719, 799, 809, 839, 863, 944])], addDigits 0x1000010000000000000800000000800280004400000000048000000000008009008800100000000000200040000000000000004009000000000000c01000000000080000010010004080000006512046474dd24210164100424d0520415511410c120000108708405900005244000000001a00800004000100100000040805000001000300148000804006000400000000200000000000000008800000000302000000000400004000000004020200000004400100000000040200000390a008000080000000002002000008000000000000000000080000000000000000000000001080000008a00a0008008d68b2cfffa3da4bba1e4991d2c67bb2e9793b41fddb0d7210e9184a83797a86a4a542365bb20209b842a2981a720cb28280a0a008a4a8bc99006a6831a80ab44825cbd881c0a269a3caf4023ab1238728024030000824a0452980ea0c00844500000414220882880a40420024860573011a95c120e03d76563d5d62f74df30d7d775b5ff75b778366ffb5974e37f30397da36a57e1f5d965c65037fcdde5c6cd7df39ffeff7fadfbef6ffbff3fffbbbffff7bebdfb7fdf7f7fffffbdb7ffb8dfee75ff7df7fffefedebffde6f9fffb7dbf3f8ff7feede3cffe35fff779febbeebefdffbf5f7ff6dbf99fdfef46777fbf6f0a6544f4dd262189749055b450df8635551490c5e0204508d08457d408402459c321032060a80015102a1d116183bab260e0080340190000028c18869140d003063340a080050c0666a89411088a5932e5839b8b2299de7603ebbb4bbf2d3aca8aeb45329fbfaaf78f7ba26bffbafb977dffefde9777feeeb7fda6dafeff770f3f0ff77cede6cf6eb7f7e779eeb7aebef9ddff5bfefaf3e97e576fce7f75ff4d0a6444745d2421096c1044b468128515551490c52020450c508457902005044882800a4160890090400010000000004280500880500030014804080400400040002040a081000800c2020020800000b11068a800801300209a0c40831840450008080b02c36006d128421a080842a08c88008a2b00800101000a592e00048012406000010214089082000886016c9101020060a600092c16e1a8109908814002a933120a22c89a820807a80827a07982aaa0a43c5d9f38228528a02fd7ff7a2a7fff74f50fdefec2ffdfbefadf78dfedbfdffffebdebf76f7f7bff7d7ed36efcfdcebffbfff6dbe938dfefeff7fee78addda3207e3d35e5e936fe2da0c64e8eaeef76e779ffbfad36e5beeaaf7ef6f20b496aeea5f53ff39e2034bdf0b3cc0df5abaef37b297b7bbdf3bb7db7fae1f6d9aeefdf7ffedf63f7971ffbf97feefb9ad0b9aae63989ebac083b95917a93e82dee54f3c59dfac22c528fdf7ffbdded37ffffdfc67ffffe6fffdf6cdfeff7f6fbf5ff7feffefffff7df7ef7deedfeffefdfdbf5f7ff6dbf99fdf6b46ff7db61b49c8880d80e340b41b61431321cd8368444a810662054e552b5b504d014285970aa190115080101900005930018028b040a0080102120800000818921140d2030e0300b480010c2780aa9210002b31265aa0251100024004357006a53006005c0802b004810008801219400808428180c0008800140000090802092a01008092c0e00801021000008208188611209201020220a600092407a0209039008300c0d4f4326b38435f54db6402cbed3069ebb3ebc69a1334bbd3ab5fa23bb4efcbeed6a32ed0bc088b296209088400080248c83000811098300148228388018213411280e8000b21b60b686011b2921100d0245cc9c85c1ea129908858c04b10110129186bc9806415a8c1a41e81081090268248537e0c2501470df4e124b4470500452510490f7448d4a0c040a2811d319163104208001b25d6452610516800480432034590067ca48b2492bd24828b921400011028288ac02834a001044a101000215c5104837e64f69df4f659fff77fb5b7cffffeed6dc76e35dd7465fe556dbee577174d74d641c01615ccc46d46974d56d44575dd65655d6f7c4676c056c57d755ff0c32600d75d7ad755d0000005fd00000003f8000038 312 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL30 : gridL30.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH30 : Grid := ⟨11, 1507, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 286, 297, 319, 385, 429, 484, 583, 605, 649, 682, 759, 781, 880, 913, 979, 1144, 1177, 1309]), [(4, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729]), (7, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (11, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 935, 1100, 1265]), (5, [0, 4, 8, 12, 16, 28, 40, 52, 68, 88, 124, 160, 208, 268, 376, 628]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 119, 161, 182, 245, 371, 497, 560, 749, 1127]), (6, [0, 5, 10, 25, 30, 40, 65, 85, 100, 130, 205, 265, 310, 400, 625, 805, 940])], subDigits 0x90439fadf824d7dfd792792ff24b7c56ff3cb2cf0d8b7f05d65b7f1beff4924f65d56b371f59fff7c7e7fbfdbf9efbecf6fde5b7ff7dfecb7dff7ffebbe92ffeed6fa2fbfffef9f5ffff6fd7f97fdfffadbfffefbfdfe7bfeff7d77fe7f7ddadf6ffffffdf3ebfffbe9f5fffbbebf7f7fffdf7fffeffffefffeffedffba7f7fdffffebf7ff7f7dd7ebffff78befeffffbffbf5fbffecffef7fdfd9b7beffffff7f7ffffbefbeddffbfcffdbbfbe5fbddfffefffdbffffdffffffffffa7f7dfffffffffbfffeffffb7ffefdfeffffbff7ffffdfdfefff7ffffffbbfffffeffbfdffdffffdffff7efbfffebfefeffbff7fffffbfffffffbfff7ededffff7fffffffffffbdbeffffff7f7fffdffffffffffbfffffeffbfbeffffffdfeff7dffffffffffffffff6efeff7f7ffffffffffffffbfdfefbfff7ffffbfffefbfdfdfffffedffffffbfff7fbfffffffffffbfffefbffffff6fbfffffffffffffffffffdfffffff7fbffffffffffffffffffefbeffffffffffffffffbffbfffffffdb7ffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffc 10764 0x40000000000000000000000000000000000008000001000000000000000000000000000000000000000000000000000001000020000000000000000000000000000200000000000000000000800040100000000000000000400000040000000000002000008000000002000000000000000200000000000001000000001000000000000000010008000000000000201002000000010000040240000202040000200001000841002000040400041001449002004021000240008040006080211864200a4020446000020202c35430d02802108ce005088800a024040506a38c81d00004188948c0208c5840257a4824c44c0480c0431214051aa86c046c3036914984304906031d0f8944284a0eaa0203000e4de00e41a05fec01c58124800948860a4170e6c95190fc888008441a612d20ade95c9c28748828a88410300804d60b2c9c802a381fc5a4190c93cc25a593adaf938f8ec31415108f9651489e9371a0b145c78b9b966309bef38476b37d9ae05ab3a9e2aab85d3fc9f8575f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH30 : gridH30.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R030
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need30 : Fin 14 → ℕ := ![143, 11, 22275, 1, 7, 27, 256, 25, 27, 1, 1, 6237, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base30 : Fin 14 → ℕ := ![143, 7040, 22275, 1, 4480, 17280, 1280, 3200, 17280, 1, 1, 6237, 35200, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels30 : Panels := ⟨1, 640, 964480, [], subDigits 0x8 16136 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1511, 1518, 1522, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1513, 1514, 1517, 1519, 1520]), (0x4000040420010000000000000000000000000000000800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1517, 1519, 1520, 1522, 1524]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1511, 1514, 1516, 1520, 1524]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1512, 1514, 1515, 1521]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1512, 1514, 1516, 1520, 1524]), (0x4000000000000000000000100000000800000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1513, 1514, 1518, 1521]), (0x80000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1518, 1520, 1524, 1525]), (0x402000410000000002410042400020014000010000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1511, 1517, 1519, 1520, 1522, 1524]), (0x8000000000000000400000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1512, 1514, 1517, 1519, 1520]), (0x2000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1512, 1517, 1519, 1520, 1522, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1513, 1517, 1519, 1520, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1512, 1514, 1516, 1517, 1519]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1512, 1515, 1516, 1517, 1520]), (0x800000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1512, 1516, 1518, 1520]), (0x4000000000000000000004000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1513, 1514, 1518, 1521]), (0x100000000000000000000000000000200000000000100000000000000000200000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1514, 1515, 1520, 1523]), (0x4000040040180001000000000040100001010000800000010000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1517, 1519, 1520, 1522, 1524]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1511, 1514, 1515, 1520, 1525]), (0x40000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1512, 1513, 1516, 1517, 1519, 1520]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1512, 1514, 1516, 1517, 1519, 1520]), (0x400000000000000000000000000000000000000040000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1513, 1514, 1517, 1519, 1520, 1524]), (0x8000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1514, 1516, 1518, 1520, 1521, 1522]), (0x1000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1514, 1517, 1519, 1520, 1522, 1524]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1511, 1512, 1513, 1516, 1518, 1520]), (0x40800001000040040160020000000048000200000000000002110000000001000000000010000008000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1511, 1512, 1514, 1518, 1520]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1511, 1512, 1515, 1517, 1519, 1520]), (0x100000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1512, 1513, 1514, 1518, 1521]), (0x100000200000200000000000000020200025108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1512, 1514, 1516, 1518, 1520]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1512, 1514, 1519, 1520, 1523]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1512, 1515, 1516, 1517, 1520, 1521]), (0x20000000004000000000000000100000000000000000000010000000400000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1513, 1517, 1519, 1520, 1522, 1524]), (0x4000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1514, 1515, 1516, 1521, 1523]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1514, 1518, 1520, 1521, 1523]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1515, 1516, 1517, 1519, 1520, 1522, 1523]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1511, 1512, 1513, 1514, 1517, 1519, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1511, 1512, 1514, 1518, 1519, 1521]), (0x800000000000000000000001000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1513, 1514, 1517, 1519, 1520]), (0x4000000000000000000000000400000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1513, 1514, 1517, 1519, 1520, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1513, 1516, 1517, 1519, 1520, 1524]), (0x40000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1513, 1518, 1519, 1521, 1523]), (0x800000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1514, 1516, 1519, 1521, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1515, 1516, 1517, 1520, 1522, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1517, 1518, 1520, 1521, 1522]), (0x10000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1513, 1514, 1517, 1519, 1520, 1522, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1513, 1516, 1517, 1519, 1520, 1522, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1514, 1515, 1518, 1520, 1523, 1525]), (0x100000000000000000000000000000000, [1508, 1509, 1510, 1513, 1514, 1516, 1521, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1513, 1515, 1520, 1522]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1513, 1515, 1520, 1522]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1513, 1516, 1518, 1519, 1520]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1512, 1513, 1514, 1516, 1520]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1512, 1513, 1515, 1520, 1521, 1525]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000000000000000000000000, [1508, 1509, 1513, 1514, 1516, 1518, 1525]), (0x2000000000080000000000000000100000000000000000200020000000101000004800040004004205d42000940005000505104005600044204040200010201021000200001001c000040040600000, [1508, 1509, 1513, 1515, 1518, 1520, 1521]), (0x80000000080002000000000000000000000000000000000000000000400000000000000080000040000000000008080040000000000000010080400000080002000000000000000000, [1508, 1509, 1513, 1515, 1518, 1520, 1522]), (0x80000, [1508, 1509, 1513, 1516, 1518, 1519, 1524]), (0x80000000000080100000000000000000000000000000000000000000000000010000200004002000002003000000000000000000000080000080000000001000000000000004000000000000, [1508, 1509, 1513, 1518, 1519, 1520, 1522]), (0x80000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1511, 1513, 1515, 1517, 1524]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1513, 1515, 1517, 1519, 1520, 1524]), (0x80000000000000000000000000000000000000000000000000000000, [1508, 1510, 1513, 1515, 1517, 1520, 1522]), (0x20000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1513, 1515, 1518, 1519, 1521]), (0x800000000000000000000000000000000000000000000000000, [1508, 1510, 1513, 1515, 1519, 1521, 1522]), (0x80000000, [1508, 1510, 1514, 1515, 1516, 1518, 1521, 1522, 1523]), (0x40000000000000000000000, [1508, 1511, 1512, 1513, 1514, 1516, 1520, 1522]), (0x800000000000000000000000000000000000000000000000000000000, [1508, 1511, 1512, 1514, 1515, 1517, 1519, 1521]), (0x100008000800000000000000008100010000000000200000000000000008000000200, [1508, 1511, 1512, 1514, 1515, 1519, 1520, 1521]), (0x1000000000000000000000000000000000000000000000000000000000000000, [1508, 1511, 1512, 1514, 1516, 1519, 1520, 1521]), (0x80000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1511, 1513, 1514, 1515, 1516, 1518, 1520]), (0x400000000000000000000400000000000000000000000000000000000000, [1508, 1511, 1513, 1515, 1516, 1517, 1519, 1524]), (0x10000000000000000000000000000000000000400000000000000000000000000000000000, [1508, 1512, 1513, 1515, 1516, 1517, 1519, 1524]), (0x800000000000800000000000000000000000000004000000000000000000000000000000000000082000000000000000000000000000004000040000000000000000000000000000, [1508, 1512, 1513, 1515, 1519, 1520, 1522]), (0x10000090200000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000002000100000000000000000000000010, [1508, 1512, 1513, 1518, 1519, 1520, 1522]), (0x100000000000000000000000000000000000000000000000000000000000000000000001, [1508, 1512, 1514, 1515, 1518, 1519, 1520, 1521]), (0x20000020000020002a00000000000000000200808000004000000400000002014000003526400800002400a3040051000e734a000062a111124416e00082c8040154174c0400010114804054484, [1508, 1513, 1514, 1515, 1518, 1520, 1521]), (0x820000000000000200000000000000000000000000000000000000020a0000000081000400000000000400000400000000000000000000000002, [1508, 1513, 1514, 1515, 1518, 1520, 1522]), (0x2000100000000000000000000000000000004000000000000000000, [1508, 1513, 1514, 1515, 1519, 1520, 1522]), (0x2000000000000000000000000000, [1508, 1513, 1514, 1517, 1519, 1520, 1521, 1522]), (0x10000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1513, 1514, 1519, 1520, 1522, 1524]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1513, 1515, 1517, 1518, 1520, 1522]), (0x10000000000000000000000000000000000000000000000000000000000000100000000000000100004004000100020000000000000000000000000000000000000000000000000000000000000, [1508, 1513, 1515, 1518, 1519, 1520, 1521]), (0x400000000004000000000000000000000000000002000000000000, [1508, 1513, 1517, 1518, 1519, 1520, 1522]), (0x400000000, [1508, 1514, 1515, 1518, 1519, 1520, 1521, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1512, 1513, 1516, 1518, 1520]), (0x200001000000000000000000000000000000000000000000000000000000000000001000000000000000040200001001000000000008001001001020000000001040200201010000000, [1509, 1510, 1511, 1512, 1514, 1516, 1519, 1521]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1513, 1514, 1515, 1518, 1520]), (0x8000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1514, 1516, 1517, 1519, 1521]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000, [1509, 1510, 1511, 1514, 1516, 1518, 1521]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1512, 1513, 1515, 1517, 1519, 1523]), (0x8000000000000000001000000000000000004000001000001000000020000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1512, 1513, 1515, 1518, 1520, 1522]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1513, 1514, 1515, 1517, 1518, 1520]), (0x8000000000000000008000000000000000000002000000000000000000000000000000000000000100000000040000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1513, 1514, 1516, 1521, 1522]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1513, 1515, 1518, 1519, 1520, 1522]), (0x20000000000200000000000000020000000000000000000000000000000000000000000000000000000000000040000000000040000000000000, [1509, 1510, 1514, 1516, 1517, 1518, 1519, 1521]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1514, 1516, 1517, 1518, 1520, 1521]), (0x20000000000000000000000000000000000000000000000000000, [1509, 1511, 1512, 1513, 1514, 1516, 1521, 1522]), (0x1000000000000000000000000000000000200000000000000000000000400000000000000, [1509, 1511, 1512, 1514, 1516, 1519, 1521, 1522]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1512, 1515, 1516, 1520, 1521, 1522, 1523]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1513, 1514, 1515, 1516, 1518, 1525]), (0x1000000, [1509, 1511, 1514, 1515, 1516, 1519, 1521, 1522]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1514, 1516, 1518, 1519, 1521, 1522]), (0x8000000000000000000000000008000000000000000000, [1509, 1511, 1514, 1516, 1518, 1521, 1523]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1512, 1513, 1514, 1516, 1520, 1522]), (0x20000000000, [1509, 1512, 1513, 1515, 1517, 1518, 1520, 1521, 1523]), (0x1000008800000000200000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000, [1509, 1512, 1513, 1516, 1518, 1520, 1522]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1513, 1514, 1515, 1516, 1519, 1520, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1513, 1514, 1516, 1518, 1521, 1522, 1525]), (0x8000040000000000800000000000000000000000000000000000000000000000000000000900000000000080000000000000000001001000000000000, [1509, 1513, 1514, 1516, 1520, 1522, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1513, 1514, 1517, 1518, 1521, 1525]), (0x40, [1509, 1514, 1515, 1516, 1518, 1519, 1521, 1522]), (0x8, [1509, 1514, 1518, 1519, 1520, 1521, 1523]), (0x80000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000100000000000000, [1510, 1511, 1512, 1513, 1514, 1515, 1518, 1520]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100, [1510, 1511, 1512, 1513, 1516, 1518, 1520]), (0x8000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1512, 1514, 1515, 1516, 1518, 1521]), (0x4000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1512, 1514, 1515, 1516, 1519, 1521]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1512, 1515, 1517, 1518, 1520, 1522]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000, [1510, 1511, 1513, 1514, 1515, 1516, 1518, 1520]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1513, 1514, 1516, 1517, 1518, 1520]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1513, 1515, 1518, 1519, 1520, 1522]), (0x20000000000000, [1510, 1511, 1514, 1515, 1516, 1518, 1519, 1522]), (0x20000000, [1510, 1511, 1514, 1515, 1517, 1522, 1523]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1514, 1516, 1520, 1522, 1523, 1524]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1515, 1516, 1517, 1519, 1522, 1523]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1512, 1513, 1514, 1515, 1517, 1518, 1520]), (0x21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1512, 1513, 1515, 1518, 1519, 1520, 1522]), (0x100000000000000000000, [1510, 1513, 1514, 1515, 1517, 1520, 1521, 1523]), (0x500000000000000000000400000000000004000100000100030014800000000000040000000000000000000000000800000, [1510, 1513, 1514, 1515, 1517, 1521, 1524]), (0x8000120220001a00000000080420288282a00410101020020000a02294a84a001402248000008a00220100800008000808000000008000000022830800820000108088000a20920808400102121000, [1510, 1513, 1514, 1515, 1518, 1520, 1522]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1513, 1514, 1517, 1518, 1520, 1521, 1523]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1513, 1515, 1516, 1518, 1519, 1520, 1522]), (0x8000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1512, 1513, 1514, 1515, 1517, 1519, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1512, 1513, 1514, 1516, 1518, 1523, 1525]), (0x80000000000000000000000000000000000000000, [1511, 1512, 1513, 1515, 1516, 1517, 1519, 1524]), (0x80000000000000, [1511, 1512, 1513, 1516, 1517, 1520, 1522]), (0x8000000000000000000000000000000000, [1511, 1512, 1513, 1516, 1518, 1519, 1520]), (0xa00000000000000000000000, [1511, 1512, 1514, 1515, 1516, 1517, 1519, 1521]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1512, 1514, 1515, 1518, 1519, 1522]), (0x20000000000000000000000, [1511, 1513, 1514, 1515, 1516, 1518, 1520, 1524]), (0x200000000000000000000000000000000000000000000000000000000000000, [1511, 1513, 1514, 1516, 1517, 1518, 1519, 1520, 1521]), (0x2000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1513, 1516, 1518, 1519, 1520, 1524]), (0x200000000000000000000000000000000000000000000, [1511, 1514, 1515, 1516, 1518, 1519, 1521, 1522]), (0x8000000, [1511, 1514, 1515, 1516, 1518, 1521, 1522, 1525]), (0x20000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1514, 1515, 1516, 1518, 1522, 1525]), (0x200000000800000000000000000000000000000000000000000000000000000000000008000, [1511, 1514, 1515, 1516, 1519, 1521, 1523]), (0x200000000000000000000000000000000000, [1511, 1514, 1516, 1518, 1520, 1521, 1522, 1524]), (0x1000000008000000001000000000000000000000001000000000000010000000000000000001000000000000000000000000000000200000000001000000000080000100000002000000200002020, [1512, 1513, 1514, 1515, 1518, 1520, 1522]), (0x800, [1512, 1513, 1514, 1515, 1519, 1520, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1515, 1516, 1517, 1519, 1520, 1521]), (0x80000000000000000, [1512, 1513, 1515, 1516, 1517, 1519, 1520, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1515, 1516, 1518, 1521, 1523, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000880000000000, [1512, 1513, 1515, 1516, 1519, 1520, 1523]), (0x8000000000000000000000, [1512, 1514, 1515, 1517, 1518, 1519, 1521, 1525]), (0x800000000000000002000000000, [1513, 1514, 1515, 1518, 1520, 1521, 1522]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1516, 1518, 1519, 1521, 1522, 1524])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs30 :
    Inputs 5443200000 840 178 1080000 817118 0 1 need30 base30 gridL30 gridH30 panels30 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows30 : panels30.ok gridL30.out gridH30.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected30 : Needed14_30 :=
  bands doneL30 doneH30 inputs30 rows30
    (xs := needed14_30) (by decide +kernel)

end SunCheck14
end

-- Raster14R031
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL31 : Grid := ⟨10, 1116, (0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 17, 19, 20, 23, 24, 26, 27, 29, 31, 35, 44, 47, 49, 53, 59, 62, 69, 74, 79, 80, 83, 89, 99, 104, 107, 111, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 242, 255, 279, 299, 314, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 449, 485, 503, 511, 524, 559, 566, 575, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959]), [(10, [0, 143, 286, 429, 572, 715, 858, 1001]), (3, [0, 1, 2, 4, 5, 6, 8, 11, 13, 14, 20, 24, 26, 34, 41, 44, 53, 62, 74, 80, 83, 95, 107, 111, 134, 149, 188, 224, 251, 299, 314, 323, 349, 359, 377, 383, 404]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 19, 27, 29, 34, 39, 47, 62, 71, 79, 80, 104, 111, 127, 139, 159, 215, 223, 255, 279, 319, 323, 335, 377, 447, 479, 511, 559, 566, 575, 639, 647, 767, 863, 895, 944, 1023]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 239, 242, 269, 279, 287, 314, 319, 323, 335, 377, 383, 404, 419, 431, 447, 539, 566, 639])], subDigits 0x200a000000000000000000000002000002080080002000002000000000000000000080000008000000080000000002000000000000000000000001 9612 0x200a000000000000000000000002000002080080002000002000000000000000000080000008000000080000000002000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL31 : gridL31.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH31 : Grid := ⟨11, 1849, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 154, 165, 209, 253, 297, 341, 374, 451, 517, 605, 649, 682, 781, 869, 913, 1144, 1221, 1309, 1375, 1397, 1529, 1573, 1749]), [(10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023]), (4, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 1115, 1275]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 759, 913, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573, 1749]), (9, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 310]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159])], subDigits 0x91032148a1538842b8180868a803a04cea8784f58ad770f63f3f8bd7be652bf60ce7873762fda9bab4ffceda7feebffd37fef5f99efad5fbfb7cfffdffbffffdff6fff9e77bffffbbf97ffffffdfbfffefadfffffffbfefffffffffffffffbfffffffffffffffffffffffffffec 19136 0x1002000000000000000000000000000000800400000000000000040500000440010804010000c04511046c00273010019004801300c04004c641e0235d354091cc400227e60100815984740180741a00600e05213087018441078572bd61d46b759c831d9c750dc237d6739cefb9dc4631e66b1de7519d45999675d547d8f7f1dd7e71ef7f3fbc7fdedf7ffeff7fff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH31 : gridH31.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R031
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need31 : Fin 14 → ℕ := ![25025, 11, 891, 1, 1, 675, 1, 1792, 27, 1, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base31 : Fin 14 → ℕ := ![25025, 5940, 17820, 1, 1, 2700, 1, 1792, 540, 1, 2700, 17820, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels31 : Panels := ⟨1, 540, 1001808, [], subDigits 0x1 21884 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffdff5fffffffffffffffffffffffdfffffdf7ff7fffdfffffdfffffffffffffffffff7ffffff7fffffff7fffffffffdffffffffffffffffffffffff, [1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872]), (0x200a000000000000000000000002000002080080002000002000000000000000000080000008000000080000000002000000000000000000000000, [1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs31 :
    Inputs 5443200000 840 385 1080000 368125 3 1 need31 base31 gridL31 gridH31 panels31 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows31 : panels31.ok gridL31.out gridH31.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected31 : Needed14_31 :=
  bands doneL31 doneH31 inputs31 rows31
    (xs := needed14_31) (by decide +kernel)

end SunCheck14
end

-- Raster14R032
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL32 : Grid := ⟨13, 1185, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 377, 383, 399, 404, 419, 431, 447, 449, 479, 524, 539, 559, 566, 575, 599, 639, 647, 671, 674, 699, 755, 767, 799, 863, 895, 899, 1007, 1079, 1133, 1151]), [(11, [0, 891]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 671, 719, 755, 767, 809, 839, 959, 971, 1007, 1023, 1079]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 959, 971, 1007, 1023])], addDigits 0x2000006144011904020040806100845300024048842988944080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005550000004444100010400050410005040120c21560241134112441174421d50510500100004510840084500d1485410314012c520804804251104401050611000100441aa4e186505080000d1b93800200008806208201000201888200400088809028008a000509024120142a0400000000808120020808001928200000008820200000002a6f2d9a28a08820208020882228000808495ca506d920040008e1537fb691ce3dfab7fc9a7338df1fdd3f4b7f9add39ba5a92e824148805403254a61804149801a09021a0d20d8800080292c821301105c04026b3011c520020104100820104030806044021530c00908c00e504030078400504201144228180022a11144a5c04a06cea920142906b88c0e521424d041c45714304048277a91115001d0e4588c1008255471357579061042140869bd576000100502052908d021a008089642108254847758487284002c0b6c06d228401a0422412a0292292482040c7b88863a20a08441b29302252a4a86926d20da4fb6f2c8a6cbeeaa9a5536fbeff79a47bd879edeb3fdea1ad7adbf1f72f33fadf359eeff99e7338d6bffd777d3f82f520bafbfd9f651cd6552ab97d36fe7f75dbf977f737a2d74fb7ffff27d3dff53b6f9490d024d04436885555df77ddd12526852030482926d16976d40cb890400a110904494524020580a02048161004204c45004966514b0050011009408718290284000215048140000284600400484142411002410412c1043008100000049ad924100304108500948c211208470c41205841040650c48210e42280e2e041002052a0003088866100924c4084083418000000002050c000220000004024400800ba2fbca8492516f25f66adb86ffb4160def788f3e73efe43565d6ca69a7294dfc6aeea69af286c2d9a7c71150e84a34ecc2f07041b51fc150b2d185ba75b489add75e556641782e32edc749ed40be6c1c0001351c4da43059ad4842100149a9d3596531291c00cd29d27122800c96425c305589344ca83104402c8f48061208b1304a005c8a603aab4c6a20896aca267a28a08881b292014d3a7e96523dc186c3f6fbc881aa4a8a8669e7bdeff69642a89f7acfdaedfac27236965df5fb699ded7dab7e89b7a78d53fdd3d616f9add72fe5f91586d5f946d45335f970805329845b0c6a8e412ddc804481a9ac821e2130190536da149155649a4904140865b8423000a024420535cc1b40e0080480620602110122081c7264000828811154a55058008439a61609acd04800931d2c4241e4d69425d6ca2492810d420300ad4906e2faed11eb24125830a2188222cdad178c7c1b1925c2c969d6a72020dbbf4ba8eaba2eecbecab195e5ab1c2ce6980829b4ea35000b4a9229043621d40a18265628a08cc5b28b0405020986922d0a9257a6f2d8aa8fcbca86c927bdebff9642ad8e9aceb2ffef52972d8fdf7aa329aca259ab3b8ba3739c61bdd37092f96dd75ad5bbd9b655996dde5b19f321921359c45709631e4525d9c854b0392c92df25b4490c36596504105484d904000041b8160904100100600d090041208004840258001500200848600c022c080000820014000441000e2206a14000140c098a920020808511928300800008820204008102a2f2c8a0a2488207c082088226800788d4958e5069b20015608e1167a36918a30cab6789a2728869a7833081e408001880a80a1015080810824942b7856549818757523200682c92c5a5482d001221100000020b30100525b3180000812000006161254c1050b4b52d5006055440750435041040008502080050001208007ab00054d03c30054100800428c20424b001805219a0084422128124404140204c0010090102383145390a61101009280041600d6044021d6000d230948d0852100185004800410502001010c120024360840f0402592420000020a04c041010000008000008000110250000049024205a4814051004509625b837bce76910365430232f70ef8410ae4614700995545691112440d01415c447925a24044d1134a1072e01249be8e4800524d68d4000422452002028c42810c220024020d0eb20ca690909114414bb6daa12cc7269492a5121204221a4920d26228260c2480412c1088240805240044a820000832402412ce04d40224920968840914a2492f425b47fd57e7fe86d5d2497ff6745d139ed7fe5550c273049a698c82894a16dd05fed370ae2118b8408cb2a922928920896820822100c2418c834860828ca4806b00822124b2882caa2b22b2ca2a2040a0a261228a1a8c1b287d36d1238b692fb4892ebaff2d8e682caaa86cd37ffeff69642a8869aceb2fdaa1296298e1e72a329acb259efa399e3338c63bfd771d6f92fd31a85b7d9e6518965d64b11d329e09359ac1309631a0d34d9c87cf2392c965b25b04904024924 744 0x2003eb2ca2b38be6fec2ffbaef69da6baef2d5fabbfda6d09100000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL32 : gridL32.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH32 : Grid := ⟨11, 1505, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 583, 605, 649, 682, 759, 781, 880, 913, 979, 1144, 1177]), [(6, [0, 20, 60, 80, 200, 260, 620, 800]), (4, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (7, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (11, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 935, 1100, 1265]), (2, [0, 7, 14, 21, 28, 35, 56, 63, 77, 98, 119, 133, 182, 203, 245, 308, 371, 413, 560, 623, 749, 938, 1127]), (9, [0, 7, 14, 21, 28, 35, 56, 63, 77, 98, 119, 133, 182, 203, 245, 308, 371, 413, 560, 623, 749, 938, 1127, 1253])], subDigits 0x79011c5aa9653c813c657714884187b378dec629838b452dcb04fddc9a3cafb8a893bdee36d1a174ce3c910c42b24f1dc98176746da5bb7dd7cedbf79c5235aae7fbee69248f3561c3c1e853f1fbbb2f9ebbc9eef77bfbfefdb4dbabeef35bff7fcdc8976daeb67bbd4bffbffff9bfdf7ffddeef7ebbffbedb77ffddfbfffffbfcb2edadf6dff7f95ff7de7b3dffffffff5feddf7fffdf7efebbff7ffffefd9fffb5b7fb7ffffbb7dbfff79ffffff3fbffbf7ffdfbffefff7ffeffdfffff7ffff7fbfffff7fffb7dfef7ffeefffb7ffb7ffffffffdffffffffffffffffffdfffffd7ffffff7dffde7fffffffffff7ffffffbfffffdbfffff7ffffbfdffffffdfeffeffffffefdfffff7fffffffffffff7fbfffffffffffffffffffffffdbfb7fbffffffffbffffefffffffffffffefffffffffffffbffffffeffffff7ffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffbffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 11780 0x40000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000800001020000000000000000000000000000000000100000000008000000000000000000000000020100004000000000000000008000000000000000000000000000000100000020000804000000000000000000000000000004000000000200000020100000000000000008000000000800000000020000000000000008200004000040800000100000800010000000000000000300000000000004000000800004000001000000000000800800128000000000000200024040000130100000020b2120400010000004014000800080000000000080006890080000822000400412000402200000000a004408020a0c2008000000091241a0000040024801002910104200020481c2000188404810010410220122482c820b2c02c1543001241300038000443e6000910008331b0ca0851135090092c105b4c802b400048166015b80408599000ee0a106d961b6d82282ea243ada2004318041130012dd0823c82c30a18c30c74cb408ac02ab404018c5825bd484b13d8c28420298f1ce2c79bad562a41afa1cd1d5724d6d00033cf10bb9b6c70f958144e37317fac52bbe58a5d601dff39b3caed92cfe6025fec175b7d860ea6922f6df63000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH32 : gridH32.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R032
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need32 : Fin 14 → ℕ := ![143, 11, 22275, 7, 1, 27, 1, 6400, 27, 1, 7, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base32 : Fin 14 → ℕ := ![143, 7040, 22275, 4480, 1, 17280, 1, 6400, 17280, 1, 4480, 891, 35200, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels32 : Panels := ⟨1, 640, 963200, [], subDigits 0x1 16568 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000000000000000000000000000000000000, [1505, 1506, 1507, 1508, 1511, 1512, 1514, 1518, 1522]), (0x400000000000000000000000000000000000000000000000000000000, [1505, 1506, 1507, 1508, 1511, 1514, 1517, 1521, 1522]), (0x2002080000000000000000000000000001480010100000000000000000000000000000000000000000000000, [1505, 1506, 1507, 1514, 1518, 1522, 1524, 1527]), (0x80000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1508, 1509, 1511, 1520, 1521, 1522, 1525]), (0x100000000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1508, 1511, 1513, 1514, 1519, 1521, 1522]), (0x6000002800000000000000002802000000000000000000000000000000000000000000000000, [1505, 1506, 1508, 1518, 1519, 1521, 1522, 1523]), (0x10020100200000098002000002002008000080082c00100000000000000000000000000000000000000000, [1505, 1506, 1512, 1514, 1517, 1519, 1522, 1525]), (0x80400000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1513, 1514, 1516, 1517, 1518, 1526, 1528]), (0x400000010000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1513, 1514, 1517, 1521, 1522, 1527]), (0x80080000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1513, 1518, 1519, 1521, 1522, 1523]), (0x200000000880000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1508, 1509, 1511, 1515, 1517, 1518]), (0x200000000041200200000200000000200000009000000000000000000000000000000000000000000, [1505, 1507, 1508, 1509, 1515, 1518, 1522, 1523]), (0x100000000000000000000000000000000000000000000000000000000, [1505, 1507, 1508, 1510, 1513, 1514, 1515, 1517, 1523]), (0x50000000000000000000000000000000000000000000000000000, [1505, 1507, 1508, 1510, 1515, 1518, 1522, 1523]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1508, 1511, 1514, 1515, 1517, 1518]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1510, 1512, 1513, 1515, 1522, 1523, 1527]), (0x2000000000000008000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1510, 1515, 1517, 1518, 1525]), (0x2000020000000000808020020808000928200000008020000000000000000000000000000000000000000000000, [1505, 1507, 1513, 1515, 1516, 1518, 1523, 1526]), (0x200000000000000000000000000000000000000800000000000000000000000000000000000000000000000, [1505, 1507, 1513, 1515, 1517, 1518, 1523, 1526]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1514, 1515, 1518, 1520, 1522, 1523]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1515, 1518, 1520, 1523, 1527, 1528]), (0x4000000000000000000000000000000000000000000000, [1505, 1508, 1509, 1511, 1518, 1519, 1521, 1527]), (0x4000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1509, 1514, 1515, 1516, 1518, 1524]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1511, 1512, 1515, 1516, 1518, 1519]), (0x4000000000000000000000000000000000000000000000000, [1505, 1508, 1511, 1512, 1516, 1518, 1519, 1521]), (0x800000020424000180521020004020128100400100000000000000000000000000000000000000000000, [1505, 1508, 1511, 1512, 1516, 1519, 1522, 1524]), (0x800000800000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1512, 1514, 1516, 1518, 1524, 1528]), (0x4000000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1512, 1514, 1516, 1519, 1522, 1524]), (0x100000000000000000000804000001000000000000000000000000000000000000000000000000, [1505, 1508, 1512, 1515, 1516, 1517, 1519, 1524]), (0x40000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1512, 1516, 1517, 1519, 1522, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1513, 1515, 1516, 1519, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1509, 1510, 1511, 1517, 1520, 1524, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1509, 1512, 1517, 1518, 1520, 1522, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000, [1505, 1509, 1514, 1515, 1516, 1517, 1519, 1520]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1512, 1513, 1516, 1519, 1520, 1521, 1522, 1523]), (0x80800002020000000000008000000000000000000000000000000000000000000000800000000000000000000000002000000000000000000000000020010000000000000000000000000000000000, [1506, 1507, 1508, 1509, 1514, 1517, 1521, 1522]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1508, 1509, 1517, 1520, 1521, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1508, 1510, 1514, 1517, 1519, 1521, 1522]), (0x80000000000000000000000000000000000000000, [1506, 1507, 1508, 1514, 1515, 1516, 1517, 1519]), (0x1000000010400080000000000000000000000000000000000000, [1506, 1507, 1508, 1514, 1518, 1522, 1524, 1527]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1509, 1513, 1514, 1517, 1518, 1521, 1522]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1509, 1514, 1515, 1517, 1518, 1522, 1525]), (0x2000000000000080000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1509, 1514, 1517, 1519, 1521, 1522]), (0x8000000000000000000008000000000000000000000000000000000000000000000000080000000000000400000000000000000000000000000, [1506, 1507, 1509, 1514, 1517, 1522, 1524, 1525]), (0x10000000000000000000000400000000000020000200010002400000000000000000000000000000000000c0000000200002000000080000000000000000000000000000000000, [1506, 1507, 1509, 1514, 1517, 1522, 1525, 1527]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1509, 1518, 1519, 1521, 1522, 1523]), (0x4000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000, [1506, 1507, 1510, 1514, 1517, 1522, 1525, 1527]), (0x8000200000000000000000000000000000000000000000000080000000000000002000000000000010000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1512, 1514, 1522, 1524, 1525]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1514, 1515, 1518, 1522, 1524, 1527]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1509, 1510, 1514, 1515, 1517, 1522, 1525]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1509, 1514, 1516, 1518, 1519, 1522]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1509, 1515, 1517, 1520, 1523, 1525]), (0x4080100000000000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000000000000000000000000000000, [1506, 1508, 1509, 1518, 1519, 1521, 1522, 1523]), (0x100000100000000000000000000000000000000000008000000000000000000000000000400000000000000000000000000000000, [1506, 1508, 1510, 1514, 1517, 1522, 1525, 1527]), (0x4000000000000100000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1510, 1518, 1519, 1521, 1522, 1523]), (0x100000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1511, 1513, 1514, 1521, 1522, 1524, 1526]), (0x100000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000, [1506, 1508, 1511, 1514, 1518, 1519, 1521, 1522]), (0x800000000000000100000000000000000000000000000000000000, [1506, 1508, 1512, 1513, 1514, 1516, 1517, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000001004000000000004400000000002000000000000000000000000000000000000000, [1506, 1508, 1512, 1514, 1517, 1519, 1522, 1527]), (0x8001000000000200000000000000000000000000000002000000000000000000000000000000, [1506, 1508, 1512, 1514, 1517, 1520, 1522, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1512, 1514, 1517, 1521, 1522, 1525]), (0x400000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1514, 1515, 1517, 1519, 1522, 1527]), (0x10000400000000000000000000000000000000000, [1506, 1508, 1514, 1516, 1518, 1522, 1525, 1527]), (0x40000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1514, 1516, 1520, 1522, 1525, 1527]), (0x40000000000000000010080000010000000000010000000000000000000000000000000000000000000000, [1506, 1508, 1514, 1517, 1519, 1522, 1525, 1527]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1514, 1517, 1521, 1522, 1525, 1527]), (0x4000000000000000000000000000000000000100000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1510, 1514, 1517, 1522, 1524, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1511, 1512, 1514, 1516, 1519, 1521, 1522]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1512, 1513, 1519, 1520, 1521, 1522]), (0x10000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1513, 1518, 1519, 1521, 1522, 1523]), (0x1001000000000000000000000000000000000000000000000000000400000000000000000000000000, [1506, 1509, 1514, 1515, 1517, 1519, 1522, 1527]), (0x100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1514, 1516, 1517, 1522, 1524, 1525]), (0x10081000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1514, 1516, 1517, 1524, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1511, 1513, 1521, 1522, 1523, 1524]), (0x40000000000010000000001000000100000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1511, 1514, 1517, 1522, 1525, 1527]), (0x100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1512, 1514, 1517, 1522, 1525, 1527]), (0x4000000000000000000000000000000000000000000, [1506, 1510, 1513, 1515, 1518, 1520, 1521, 1522, 1523]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1513, 1518, 1519, 1521, 1522, 1523]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1514, 1515, 1517, 1519, 1522, 1527]), (0x2000000000000000000000000000, [1506, 1511, 1512, 1513, 1514, 1516, 1518, 1524, 1525]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1512, 1513, 1514, 1516, 1518, 1525]), (0x400000000102000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1512, 1514, 1517, 1519, 1521, 1522, 1526]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1513, 1514, 1519, 1522, 1524, 1527]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1513, 1518, 1519, 1521, 1522, 1523]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1515, 1517, 1519, 1521, 1522, 1526]), (0x100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1516, 1519, 1521, 1522, 1524]), (0x10800800000000002000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1516, 1521, 1522, 1524, 1526]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1518, 1521, 1522, 1525]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1518, 1521, 1522, 1526, 1528]), (0x400000000000000000000400010080010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1519, 1522, 1525, 1527]), (0x10000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1519, 1522, 1526, 1527]), (0x2000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1520, 1522, 1525, 1527]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1513, 1514, 1516, 1517, 1518, 1525]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1513, 1514, 1517, 1519, 1521, 1522]), (0x10000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1513, 1514, 1521, 1522, 1524, 1525]), (0xa102182000000860020832908a008aa2288a2028001a5831000e008000880a0000001080000000000000000000000000000000000000000000000020010000000080000000000000000000000000000, [1506, 1512, 1514, 1515, 1517, 1519, 1522, 1525]), (0x8000400000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1516, 1517, 1519, 1522, 1525]), (0x1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000, [1506, 1512, 1514, 1516, 1518, 1522, 1525, 1527]), (0x2000000000010002000002080000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1516, 1522, 1524, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1517, 1518, 1520, 1522, 1525]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1517, 1518, 1521, 1522, 1525]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1517, 1519, 1520, 1522, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1517, 1520, 1522, 1523, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1513, 1514, 1515, 1517, 1520, 1522, 1527]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1514, 1515, 1517, 1519, 1522, 1525, 1527]), (0x8000000000000000000080000000000000000000000000, [1507, 1508, 1509, 1510, 1515, 1517, 1519, 1523]), (0x20000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020000240000000000002008000042069000240200002, [1507, 1508, 1509, 1510, 1515, 1518, 1522, 1523]), (0x1000000000000080000000000400000000000, [1507, 1508, 1509, 1515, 1518, 1520, 1522, 1523]), (0x40000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1515, 1519, 1521, 1522, 1523]), (0x8000000000000000000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1515, 1519, 1523, 1525, 1528]), (0x100000000000000000, [1507, 1508, 1510, 1512, 1514, 1522, 1523, 1524, 1527]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000, [1507, 1508, 1510, 1515, 1516, 1517, 1518, 1520]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000008100101000000200, [1507, 1508, 1510, 1515, 1518, 1520, 1522, 1523]), (0x40000000000000000000000000000000000, [1507, 1508, 1510, 1515, 1518, 1523, 1525, 1526]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1515, 1518, 1523, 1526, 1528]), (0x1000000000000000000000000000000000000000, [1507, 1508, 1510, 1515, 1521, 1522, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1517, 1518, 1521, 1525, 1526]), (0x100000000200000000000000000000000000000000000000000000000200040000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000, [1507, 1508, 1511, 1515, 1517, 1518, 1519, 1526]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1511, 1515, 1518, 1523, 1526, 1528]), (0x800000000000, [1507, 1508, 1512, 1515, 1518, 1520, 1522, 1523]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1513, 1515, 1516, 1519, 1520, 1523, 1528]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1513, 1515, 1517, 1518, 1519, 1526]), (0x800000000000000000000000, [1507, 1508, 1513, 1515, 1518, 1523, 1525, 1526]), (0x200000000000000000000000000080, [1507, 1508, 1513, 1515, 1523, 1525, 1526]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1515, 1516, 1519, 1523, 1525, 1528]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000, [1507, 1508, 1517, 1518, 1520, 1522, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1513, 1517, 1518, 1520, 1521]), (0x10000000000000000000000000000000, [1507, 1509, 1510, 1514, 1515, 1517, 1519, 1526]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1515, 1516, 1517, 1518, 1523, 1526]), (0x200000000000000208000000000000000000000000000200000000000000008000000040000200000004200000000000000, [1507, 1509, 1510, 1519, 1520, 1522, 1523, 1524]), (0x1000000000000000, [1507, 1509, 1511, 1515, 1516, 1518, 1520, 1522, 1523]), (0x8000080000000000000000000200000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1511, 1515, 1517, 1518, 1519, 1526]), (0x2000000000040000000000000000000000000000000000000000000, [1507, 1509, 1511, 1519, 1520, 1522, 1523, 1524]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1512, 1513, 1514, 1515, 1520, 1523, 1528]), (0x1001000008000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000, [1507, 1509, 1513, 1515, 1518, 1520, 1522, 1523]), (0x200000000000000000000008000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1513, 1515, 1518, 1520, 1523, 1528]), (0x8000200000000000000000000, [1507, 1509, 1513, 1515, 1518, 1521, 1523, 1526]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1515, 1516, 1518, 1520, 1523, 1528]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1515, 1517, 1519, 1523, 1526, 1528]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1515, 1518, 1520, 1523, 1526, 1528]), (0x40000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1515, 1518, 1520, 1523, 1527, 1528]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1516, 1517, 1518, 1519, 1520, 1528]), (0x200000000000000008, [1507, 1510, 1511, 1515, 1516, 1518, 1520, 1523]), (0x1000000000000000000, [1507, 1510, 1512, 1515, 1518, 1519, 1522, 1523, 1527]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1514, 1515, 1517, 1518, 1519, 1526]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000, [1507, 1510, 1514, 1515, 1517, 1518, 1522, 1525]), (0x4000000000000000000, [1507, 1510, 1514, 1519, 1520, 1522, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1515, 1517, 1518, 1523, 1525, 1526]), (0x20000000000000000000000000000, [1507, 1511, 1512, 1515, 1517, 1523, 1525, 1526]), (0x10000000000000000, [1507, 1511, 1514, 1515, 1517, 1518, 1521, 1522, 1525]), (0x400000000000000000000, [1507, 1512, 1513, 1514, 1515, 1517, 1518, 1520, 1522]), (0x80000000000000000000, [1507, 1512, 1513, 1514, 1515, 1517, 1519, 1520]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1514, 1515, 1517, 1518, 1522, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1515, 1517, 1519, 1521, 1522, 1523, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1515, 1518, 1520, 1523, 1527, 1528]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1513, 1514, 1515, 1518, 1520, 1522, 1523]), (0x1080000200000800200001000200808200400080800000000000000000000000000000000000000000000000001000000000000000200000002a2f2c8008200020000020882228000008410, [1507, 1513, 1515, 1516, 1518, 1520, 1523, 1526]), (0x800000000000000000000000000000, [1507, 1513, 1515, 1517, 1518, 1520, 1523, 1526]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1513, 1515, 1517, 1523, 1525, 1526]), (0x800000, [1507, 1513, 1515, 1518, 1519, 1521, 1523, 1526]), (0x40000040000000040002080000, [1507, 1513, 1515, 1518, 1520, 1522, 1523, 1527]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1514, 1515, 1516, 1518, 1520, 1523, 1528]), (0x100000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1514, 1515, 1516, 1518, 1521, 1523, 1528]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1511, 1516, 1517, 1519, 1524, 1527]), (0x2000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1511, 1516, 1518, 1520, 1524]), (0x4000020000000000000000000000000000000020000000000000020000000000020000000000000000000000000000000000000000000000000204800000000000000000800000000000000000000, [1508, 1509, 1510, 1511, 1516, 1519, 1523, 1524]), (0x800000000000000000, [1508, 1509, 1510, 1513, 1514, 1516, 1518, 1521]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1513, 1519, 1521, 1523, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1516, 1519, 1521, 1523, 1524]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1516, 1520, 1522, 1523, 1524]), (0x4000040000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1513, 1516, 1518, 1519, 1521]), (0x800000000000000000000000000000000, [1508, 1509, 1511, 1514, 1516, 1518, 1520, 1522, 1524]), (0x10000, [1508, 1509, 1511, 1515, 1516, 1519, 1520, 1523, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1515, 1517, 1519, 1521, 1522]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1516, 1519, 1520, 1522, 1524]), (0x20000000000000000800000000, [1508, 1509, 1511, 1516, 1519, 1521, 1523, 1524]), (0x1000000000000000000000000000000, [1508, 1509, 1511, 1516, 1519, 1524, 1526, 1527]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000040, [1508, 1509, 1512, 1516, 1518, 1519, 1520, 1527]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000, [1508, 1509, 1513, 1516, 1519, 1521, 1523, 1524]), (0x100000000000000000000000000000000000, [1508, 1510, 1511, 1517, 1518, 1521, 1523, 1524, 1525]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1511, 1518, 1519, 1521, 1524, 1525, 1526]), (0x20000000000000000020, [1508, 1510, 1512, 1516, 1518, 1519, 1520, 1527]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1512, 1520, 1521, 1523, 1524, 1525]), (0x4000000, [1508, 1510, 1513, 1516, 1520, 1521, 1523, 1524]), (0x20500000000800800000000000000000000000000000000004000000000000000000000000000001000000000000000000000000000000000000000000000004004000000000000000000100000, [1508, 1510, 1514, 1516, 1519, 1521, 1523, 1524]), (0x800000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1515, 1520, 1521, 1523, 1524, 1525]), (0x800000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1511, 1513, 1519, 1520, 1521, 1523, 1524]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000, [1508, 1511, 1515, 1516, 1518, 1519, 1523, 1526]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1511, 1515, 1520, 1521, 1523, 1524, 1525]), (0x800, [1508, 1514, 1515, 1516, 1518, 1519, 1520, 1527]), (0x4000000000100000000000000000000000000, [1508, 1514, 1515, 1516, 1519, 1521, 1523, 1524]), (0x40000, [1508, 1514, 1515, 1516, 1520, 1523, 1524, 1527]), (0x4000000000000000000000000000000000000000040040000000001000001000000000000000400000004000000000000000000400000000241000001040000000000041a8020000, [1508, 1514, 1516, 1517, 1519, 1521, 1524, 1527]), (0x800000000000000000000000000000000000000000, [1508, 1514, 1516, 1518, 1519, 1521, 1524, 1527]), (0x20000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1514, 1516, 1519, 1521, 1523, 1524, 1528]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1512, 1514, 1516, 1518, 1522, 1527]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1512, 1517, 1519, 1521, 1525]), (0x40001000000000000400401000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010052002000000002000002000, [1509, 1510, 1511, 1512, 1517, 1520, 1524, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000, [1509, 1510, 1511, 1517, 1518, 1519, 1520, 1522]), (0x80000000000000000, [1509, 1510, 1512, 1514, 1517, 1519, 1520, 1522]), (0x10000000000000000000, [1509, 1510, 1512, 1516, 1517, 1520, 1522, 1523]), (0x1000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1512, 1517, 1520, 1522, 1524, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1513, 1517, 1519, 1520, 1521, 1528]), (0x10000000, [1509, 1510, 1514, 1517, 1520, 1522, 1524, 1525]), (0x10000000000, [1509, 1511, 1512, 1515, 1519, 1520, 1522, 1523]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1514, 1515, 1517, 1519, 1521, 1522]), (0x400000000000000000, [1509, 1511, 1514, 1517, 1518, 1519, 1520, 1522]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1514, 1517, 1521, 1522, 1524, 1525]), (0x50000000000000000000000000000000000000000000000000000000000400400000000000000000000000000000000000000000000000000001400000000000080000000000, [1509, 1511, 1515, 1517, 1520, 1522, 1524, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1512, 1514, 1517, 1521, 1522, 1525, 1527]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1512, 1516, 1521, 1522, 1524, 1525, 1526]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1515, 1516, 1517, 1520, 1522, 1524, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1515, 1516, 1517, 1521, 1524, 1525, 1528]), (0x400010040000400000000012000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1515, 1517, 1518, 1520, 1522, 1525, 1528]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1515, 1517, 1519, 1525, 1527, 1528]), (0x1, [1510, 1511, 1512, 1513, 1519, 1522, 1526, 1527]), (0x4, [1510, 1511, 1513, 1514, 1516, 1519, 1523, 1526, 1527]), (0x1000000000000000000000, [1510, 1511, 1514, 1516, 1519, 1523, 1524, 1527]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1512, 1513, 1514, 1516, 1517, 1519, 1521, 1527]), (0x100, [1510, 1512, 1514, 1518, 1519, 1520, 1521, 1523]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1512, 1515, 1518, 1519, 1520, 1521, 1523]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1512, 1513, 1514, 1515, 1518, 1519, 1521, 1522, 1526]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000004000, [1511, 1512, 1513, 1519, 1520, 1521, 1522, 1524]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1513, 1514, 1515, 1517, 1519, 1520, 1521, 1522]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1516, 1517, 1518, 1519, 1520, 1524, 1527]), (0x10000000400000, [1511, 1517, 1519, 1522, 1524, 1525, 1527]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000, [1513, 1517, 1518, 1519, 1522, 1525, 1527])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs32 :
    Inputs 5443200000 840 193 1080000 813349 0 1 need32 base32 gridL32 gridH32 panels32 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows32 : panels32.ok gridL32.out gridH32.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected32 : Needed14_32 :=
  bands doneL32 doneH32 inputs32 rows32
    (xs := needed14_32) (by decide +kernel)

end SunCheck14
end

-- Raster14R033
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL33 : Grid := ⟨10, 1012, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 74, 79, 80, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 149, 159, 174, 188, 191, 199, 223, 224, 239, 242, 251, 255, 279, 314, 319, 335, 349, 377, 399, 404, 419, 503, 511, 524, 566, 599, 647, 671, 674, 699, 755, 809]), [(0, [0, 143, 286, 715, 858, 1001]), (10, [0, 1, 8, 9, 11, 671]), (7, [0, 1, 2, 3, 7, 11, 15, 27, 31, 34, 35, 39, 44, 49, 55, 79, 95, 111, 199, 251]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 20, 26, 27, 31, 34, 44, 53, 55, 62, 63, 69, 71, 79, 89, 104, 111, 143, 161, 188, 191]), (9, [0, 1, 2, 3, 4, 6, 7, 35, 53, 55, 62, 63, 69, 71, 80, 89, 95, 104, 111, 127, 134, 139, 159, 161, 179, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 404, 419, 447, 485, 503, 511, 559, 566, 629, 639, 647, 671, 719, 755, 809, 839, 863, 895, 944, 959, 971])], subDigits 0x1 9720 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ffffffffffffffffffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa000000000000000000600000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL33 : gridL33.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH33 : Grid := ⟨12, 1505, (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 223, 255, 279, 319, 559, 639, 895, 1119, 1279]), [(10, [0, 165, 495, 990, 1155]), (12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891]), (4, [0, 7, 28, 49, 63, 105, 133, 217, 273, 441, 553, 889, 1113]), (11, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309])], addDigits 0x40083123204488001200404029090424c0909b1222204c4839070084d0980042224048080504a4d4828142424c68382500a4008a13406e4549892324b4549a93626e4d49b83504e4d08a03424e054895262404d09a13002e484899222484889812086049c8100524844882134a2c414820262004988900424105491d07846494129028024448090406a0048a01406945c92501a4a4928291422a4108bd3726f4dc8b5342280dc8b937a044569ad36008498925072684989a11006845c03924a4e4988903602e09e82d2720f4509b02426d09e8b520a4e41212116a6841888d3324c0cc921332894c48a907a2e49c9a907a694908b91504e4d49ad1522e4dc8b927a4f4868ad2726941c9a80126e4d29b91626c0d80b934a2648c8a53426c0dc9b527a444501a1120284529a904a4a49ab814606d1c093511a4d4969011506048202506a4741819c050c805aba510a2f45c0b9340064520014720b1549a90620941692013a4e0da9a816a4b1d48b91724b4de93536a694dc9b127a4a4929b13626c45c9b826a4909c9381020c0d413d35a4d4888a1360e80deb250426749c91550aac00a23936a2a09e9982726b112aa5702ae0dc8197328e192ba964a2e59a9b837a48498aa1112af5d48b935a2c51a88963a2641e9b93522d0d099935a4f496839342684d81b93726d48c92534aec05c9b917a4d4921b924acc4d093901a2948a9255206c1dc23544acd4c6831178a00c220916a2751493c3526f4da22555ace55c3316628445c92d512af45cb2d17249452b29152ee5541bd052095d8bb15704d48e13d078680509b937a4f4d29b50622d4d893027a0f40a91516a4d5d8a25262a94888ad26aaa1909a84720841281037a0e1de83864aac59c89d46a6e112ba5262a9404ab9252ee49693544a2f5dc3397606f4862b535aaa41e8b927a2e41a8a12622749c83d2520b4d09983726e49c93124a284980b12726b40e90106a6c5181b06684f55293d11a0c0d08a1262894889191504d044315148a8452231008ac41011544a05544b3d03ac955e335348e855e039730e741ca05502c750613d1320245a9305480b15692d522494182210724801e9340626a05a9b8342074d883d1620d4d8a300724d49780504e214883a00306f11a92c06a4a1189a01420150a83403a000d822824aa959a8bd47a221988a446288442899658e64869bd46a891d02ac6722c486a34400a059c88162a0e49a9a06422f0900bd22a0b452811760a408f0070182d40a8b10604e05792d10a0c0541307404e5d0a11312c84903b10306c41a905040ef54c33114a84402a0100a4d1 7644 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH33 : gridH33.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R033
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need33 : Fin 14 → ℕ := ![143, 275, 891, 1, 1, 189, 6400, 1, 27, 1, 1, 22275, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base33 : Fin 14 → ℕ := ![143, 29700, 17820, 1, 1, 3780, 6400, 1, 540, 1, 1, 89100, 41580, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels33 : Panels := ⟨1, 540, 812700, [], addDigits 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 9148 0x0, [(0xffffffffffffffffb4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ffffffffffffffffffa00000000, [1505, 1506, 1507, 1508, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522]), (0x4b7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa0000000000000000005ffffffff, [1506, 1507, 1508, 1509, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs33 :
    Inputs 5443200000 840 394 1080000 2609913 0 1 need33 base33 gridL33 gridH33 panels33 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows33 : panels33.ok gridL33.out gridH33.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected33 : Needed14_33 :=
  bands doneL33 doneH33 inputs33 rows33
    (xs := needed14_33) (by decide +kernel)

end SunCheck14
end

-- Raster14R034
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL34 : Grid := ⟨13, 1092, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 27, 29, 31, 34, 39, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 99, 107, 111, 119, 125, 127, 134, 139, 159, 167, 174, 188, 191, 199, 223, 224, 242, 251, 255, 269, 279, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 479, 503, 511, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079]), [(0, [0, 1001]), (13, [0, 143, 286, 429, 572, 715, 858, 1001]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 34, 35, 39, 41, 49, 53, 62, 74, 80, 83, 89, 134, 174, 383]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 26, 27, 29, 31, 34, 39, 44, 53, 55, 59, 62, 63, 79, 80, 89, 107, 111, 127, 134, 143, 159, 161, 179, 188, 191, 209, 215, 223, 242, 255, 279, 319, 323, 359, 383, 404, 419, 447, 566, 575, 629, 639]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 41, 44, 47, 53, 55, 59, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 119, 125, 127, 134, 139, 159, 161, 167, 179, 188, 191, 209, 223, 242, 269, 279, 287, 314, 323, 359, 377, 383, 404, 419, 447, 485, 511, 559, 566, 639, 719, 755, 809, 839, 863, 895, 944, 971, 1007, 1023])], addDigits 0x2000000002000000000000000000000000000080082881082080002fc0000000000000001fc7fdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000080000080000000000000000000000000000000000030cf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdffffffffffffffffffffffffffff7ff7d77ef7df7fffd03fffffffffffffffe0380200000020000000000000020000000000800022820000000000000010cf3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdffffffffffffffffffffffffffff7ff7d77ef7df7fffd03fffffffffffffffe0380200000020000000000000020000000000000022020000000000000010cf3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffff7fffdd7dffffffffffffffef32c00000002000000000000000000000002000000000000000000000000000000000000000000000000002000000000000002000000000080002282000000000000000002000000002000000000000000000000000000080082881082080002fc0000000000000001fc7fdffffffdffffffffffffffdffffffffffffffddfdfffffffffffffffffdffffffffdfffffffffffffffffffffffdffff7ff7d77ef7df7fffd03fffffffffffffffe03802 3288 0x10cd3fffffffdfffffffffffffffffffffffdffff7ff7d77ef7df7fffd03fffffffffffffffe03802000000000000ffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffcf30800000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL34 : gridL34.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH34 : Grid := ⟨11, 1711, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 209, 220, 297, 319, 341, 374, 385, 429, 451, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), [(10, [0, 165, 495, 990, 1155]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265, 1485]), (6, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 203, 217, 273, 329, 413, 833]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 639]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447])], subDigits 0x80000408502040d110122c1989b0848303ecdb3970871b94fe4d30098681c14f1e8d4dec454fb7dff7475611aec67bbc0bb1144efb53ef5ecc3bafffff8d7f572f94f3c0d5db04465dc1907b5b25f57fffff75deffab7ffefbb6bf2bbb7e6ffbdfc9aeafdfbfedefcfef5ffffff775ab41fdbf655ffd59fd7f7ffffffde9faffffff3dfbf2f7a3ff7ff5967fbafffffeff9bedd7ffeedd7bf5ff53fffdff7f77bf5fffffffdf7fbdfbfffeff7bddfdeff7ffddff9fbf7ffffffdffd7ffffbfffffff26bffffffffffffffffffffffffbfdf7fffffaffffffffffffffeffffffffffffffffff57ffffffeff7fefffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 15400 0x200000000000000000000000020008000000000018000000000000000000000000880000000000000000000000000000000000000000000000000080000040000000000000000000008000000000000000004a00000000000000000000000020028000000200001020020800004a02000008080088000000000000228800000010002000024408928c100202080e022a63018886130c202be02101eb0d34a19128741e08fef2840a0d2a221e54a8012428db56812bc26a9ba99a9563b1aec7ac46edda544ea76e3fed5edf1f977ffee9dbb7cefdf7ddebf7f9ffbfdfff2add6fbe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH34 : gridH34.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R034
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need34 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27, 6400, 7, 27, 1, 1, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base34 : Fin 14 → ℕ := ![1001, 29700, 17820, 1, 1, 540, 6400, 3780, 540, 1, 1, 89100, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels34 : Panels := ⟨1, 540, 923940, [], subDigits 0x4 19824 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x10cd3fffffffdfffffffcf30800000000000000000000000000000000000000000000000000000000000000000000, [1711, 1712, 1717, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1733, 1734, 1735]), (0xfffffffffdffffffffff7fffdd7dffffffffffffffef30c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1711, 1717, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1727, 1729, 1730, 1731, 1733, 1734, 1735]), (0x200000000200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1711, 1718, 1719, 1720, 1721, 1723, 1724, 1725, 1726, 1728, 1730, 1731, 1733, 1734, 1735, 1736]), (0x200000000000000220200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1711, 1718, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1733, 1734, 1735]), (0x30cf7fffffffffffdffff7ff7d77ef7df7fffd03fffffffffffffffe03802000000000000, [1712, 1717, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735]), (0x8000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1717, 1718, 1720, 1721, 1722, 1723, 1724, 1725, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735]), (0x80082881082080002fc0000000000000001fc7fdffffffdfffff, [1718, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1728, 1730, 1731, 1732, 1733, 1734, 1735, 1736]), (0x200000000000000000000000000000000000000000000000000200000, [1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs34 :
    Inputs 5443200000 840 154 1080000 1190485 0 1 need34 base34 gridL34 gridH34 panels34 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows34 : panels34.ok gridL34.out gridH34.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected34 : Needed14_34 :=
  bands doneL34 doneH34 inputs34 rows34
    (xs := needed14_34) (by decide +kernel)

end SunCheck14
end

-- Raster14R036
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL36 : Grid := ⟨10, 1256, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 242, 255, 269, 279, 314, 323, 335, 349, 359, 399, 404, 431, 447, 479, 503, 524, 539, 559, 566, 647, 671, 674, 699, 755, 809, 839, 944, 1151]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 4, 6, 7, 8, 9, 15, 17, 19, 23, 24, 27, 31, 34, 39, 74, 111, 174, 255, 399, 447, 511, 524, 559, 639, 699, 799, 839, 895, 971, 1214]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 55, 59, 62, 71, 74, 79, 80, 89, 95, 99, 104, 107, 119, 125, 134, 143, 149, 161, 167, 174, 179, 199, 215, 223, 224, 239, 251, 269, 279, 319, 349, 359, 399, 404, 431, 539, 559, 566, 755, 767, 839, 959]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 71, 80, 83, 95, 104, 107, 119, 125, 134, 143, 159, 161, 167, 179, 188, 209, 215, 223, 239, 242, 251, 255, 269, 314, 323, 359, 377, 383, 404, 431, 447, 485, 503, 511, 539, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214])], subDigits 0x924924924924924924924924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137f37ffffffff7ffffffffffffdfdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffff7fffff7dfffffdf7fffff7fffffffffdfffffdffec80c8000000000000000000000000000000000000000000000000000000000000000000000000000000000001 10260 0x137f38000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL36 : gridL36.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH36 : Grid := ⟨12, 1591, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529]), [(1, [0, 165, 495, 990, 1155]), (12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (11, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265, 1485]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 441, 497, 665, 889, 1001, 1337]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559])], subDigits 0x401001000400012a0c5419b490c92e1a0d368548b5820c6c324c0583c0b804271021102d12892297481900100b80a449205e795a90aee8124c649bd93ce6db3cfe79bddfddfef7eedfc7df6fd7cd3dfffd37f7fc3dabffe5fe5ddffe7fb7eeffedfdfbf7fff7ffffdfffffffffbffffffffe5ffcbffffffffdffffffb7bfffff9f7ffffbfffefffff7ffd9fdfbefffffeffffffffeffffffffffffffedffffedff7fff5dffffbfffff3ffffffbffffffefffffffbfffffdfffffffb5ffffffffffff7ffffbfff3fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 15164 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000008000201000040000080002000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000002000000000000000000000000000000000000000002000000000000000000000000000002000000400040040000001000000000400000010000000241000000100000040000000040000000000006400100020000001080000400020040004000060400100080224001440001402502080002105001900200001100000a01052401024c0000000007265004020004981301200001000001000014001460315544000c205450404010440000084800010404030107053011010011041800604013048c0105100030510c110044300813031003d404d97076c01160c5355a4c1442454575911951144504914134582767454754cd5334764d31062d50964564505a411c1c520a92000816bf7455bc5ec6621561760520114b641acd36910d94e956fdb751c53f7f7ff1556534db78655dad96d57fd5dd7d574e7d56f86cd5d77e7f5ad4e7efa546d53b7dffddbf5fdd7edfed5fefe67dff7fe7dbf7f7ddff75fbdff77fdd9ff7f55fdf7e971f75f7fb15dbcdfb7fff7ff7ff7fbfff77fbfe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH36 : gridH36.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R036
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need36 : Fin 14 → ℕ := ![143, 11, 22275, 1, 7, 27, 1, 6400, 27, 1, 1, 6237, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base36 : Fin 14 → ℕ := ![143, 5940, 89100, 1, 3780, 540, 1, 6400, 540, 1, 1, 6237, 29700, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels36 : Panels := ⟨1, 540, 859140, [], subDigits 0x1 19924 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x8000008200000208000008000000000200000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609]), (0xfffff7fffff7dfffffdf7fffff7fffffffffdfffffdffec80c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610]), (0x8000000000000202000000000000000000080000000000000000000000000000000000200000, [1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609]), (0x137f37ffffffff7ffffffffffffdfdfffffffffffffffffff7ffffffffffffffff6db6db6db6db6db6db4db6db, [1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1611]), (0x924924924924924924924924, [1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1611, 1614])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs36 :
    Inputs 5443200000 840 73 1080000 1679975 0 1 need36 base36 gridL36 gridH36 panels36 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows36 : panels36.ok gridL36.out gridH36.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected36 : Needed14_36 :=
  bands doneL36 doneH36 inputs36 rows36
    (xs := needed14_36) (by decide +kernel)

end SunCheck14
end


open SunRows SunBands SunCheck14
theorem orient {a b d : ℕ} (h : Run 14 5443200000 (5443200000/d) a b)
    (dv : 5443200000/d ∣ 5443200000) :
    ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → Hit 14 5443200000 z := by
  intro x lo hi z e
  rcases e with e|e
  · exact h x lo hi z e
  · exact (h x lo hi).reflect (by decide) dv e z (Nat.ModEq.refl _)
theorem item1_0 : Run 14 5443200000 (5443200000/6) 393616471 400262551 :=
  selected1 (needed14_1[0]) (List.getElem_mem _)
theorem item2_0 : Run 14 5443200000 (5443200000/6) 132594549 142815669 :=
  selected2 (needed14_2[0]) (List.getElem_mem _)
theorem item3_0 : Run 14 5443200000 (5443200000/6) 245984470 256205590 :=
  selected3 (needed14_3[0]) (List.getElem_mem _)
theorem item4_0 : Run 14 5443200000 (5443200000/6) 116519976 126559016 :=
  selected4 (needed14_4[0]) (List.getElem_mem _)
theorem item5_0 : Run 14 5443200000 (5443200000/6) 30365681 37857101 :=
  selected5 (needed14_5[0]) (List.getElem_mem _)
theorem item5_1 : Run 14 5443200000 (5443200000/6) 30175061 30230681 :=
  selected5 (needed14_5[1]) (List.getElem_mem _)
theorem item5_2 : Run 14 5443200000 (5443200000/6) 30269561 30313841 :=
  selected5 (needed14_5[2]) (List.getElem_mem _)
theorem item5_3 : Run 14 5443200000 (5443200000/6) 30326261 30365141 :=
  selected5 (needed14_5[3]) (List.getElem_mem _)
theorem item5_4 : Run 14 5443200000 (5443200000/6) 30242561 30268481 :=
  selected5 (needed14_5[4]) (List.getElem_mem _)
theorem item6_0 : Run 14 5443200000 (5443200000/6) 143858562 151222542 :=
  selected6 (needed14_6[0]) (List.getElem_mem _)
theorem item7_0 : Run 14 5443200000 (5443200000/6) 288619053 296133153 :=
  selected7 (needed14_7[0]) (List.getElem_mem _)
theorem item8_0 : Run 14 5443200000 (5443200000/6) 401795494 409486174 :=
  selected8 (needed14_8[0]) (List.getElem_mem _)
theorem item9_0 : Run 14 5443200000 (5443200000/6) 350743161 358157901 :=
  selected9 (needed14_9[0]) (List.getElem_mem _)
theorem item10_0 : Run 14 5443200000 (5443200000/6) 262227819 272398539 :=
  selected10 (needed14_10[0]) (List.getElem_mem _)
theorem item11_0 : Run 14 5443200000 (5443200000/6) 375648652 385822732 :=
  selected11 (needed14_11[0]) (List.getElem_mem _)
theorem item12_0 : Run 14 5443200000 (5443200000/6) 236113568 246576608 :=
  selected12 (needed14_12[0]) (List.getElem_mem _)
theorem item13_0 : Run 14 5443200000 (5443200000/6) 106852696 114317116 :=
  selected13 (needed14_13[0]) (List.getElem_mem _)
theorem item14_0 : Run 14 5443200000 (5443200000/6) 220218137 227779757 :=
  selected14 (needed14_14[0]) (List.getElem_mem _)
theorem item14_1 : Run 14 5443200000 (5443200000/6) 227828357 227933657 :=
  selected14 (needed14_14[1]) (List.getElem_mem _)
theorem item14_2 : Run 14 5443200000 (5443200000/6) 227936897 228003317 :=
  selected14 (needed14_14[2]) (List.getElem_mem _)
theorem item15_0 : Run 14 5443200000 (5443200000/6) 92616061 100980121 :=
  selected15 (needed14_15[0]) (List.getElem_mem _)
theorem item16_0 : Run 14 5443200000 (5443200000/6) 162991757 169123457 :=
  selected16 (needed14_16[0]) (List.getElem_mem _)
theorem item17_0 : Run 14 5443200000 (5443200000/6) 276153078 282485658 :=
  selected17 (needed14_17[0]) (List.getElem_mem _)
theorem item19_0 : Run 14 5443200000 (5443200000/6) 84762334 94752874 :=
  selected19 (needed14_19[0]) (List.getElem_mem _)
theorem item20_0 : Run 14 5443200000 (5443200000/6) 268926502 276800782 :=
  selected20 (needed14_20[0]) (List.getElem_mem _)
theorem item21_0 : Run 14 5443200000 (5443200000/6) 216315541 221672981 :=
  selected21 (needed14_21[0]) (List.getElem_mem _)
theorem item22_0 : Run 14 5443200000 (5443200000/6) 345885096 351241896 :=
  selected22 (needed14_22[0]) (List.getElem_mem _)
theorem item23_0 : Run 14 5443200000 (5443200000/6) 446189591 450687791 :=
  selected23 (needed14_23[0]) (List.getElem_mem _)
theorem item24_0 : Run 14 5443200000 (5443200000/6) 35292397 45576697 :=
  selected24 (needed14_24[0]) (List.getElem_mem _)
theorem item25_0 : Run 14 5443200000 (5443200000/6) 314723449 322217569 :=
  selected25 (needed14_25[0]) (List.getElem_mem _)
theorem item26_0 : Run 14 5443200000 (5443200000/6) 185560951 192425971 :=
  selected26 (needed14_26[0]) (List.getElem_mem _)
theorem item27_0 : Run 14 5443200000 (5443200000/6) 64908145 72489745 :=
  selected27 (needed14_27[0]) (List.getElem_mem _)
theorem item28_0 : Run 14 5443200000 (5443200000/6) 55205129 64847369 :=
  selected28 (needed14_28[0]) (List.getElem_mem _)
theorem item29_0 : Run 14 5443200000 (5443200000/6) 367177731 374507151 :=
  selected29 (needed14_29[0]) (List.getElem_mem _)
theorem item30_0 : Run 14 5443200000 (5443200000/6) 194934878 203386078 :=
  selected30 (needed14_30[0]) (List.getElem_mem _)
theorem item31_0 : Run 14 5443200000 (5443200000/6) 417391225 427985485 :=
  selected31 (needed14_31[0]) (List.getElem_mem _)
theorem item32_0 : Run 14 5443200000 (5443200000/6) 211469669 219856869 :=
  selected32 (needed14_32[0]) (List.getElem_mem _)
theorem item33_0 : Run 14 5443200000 (5443200000/6) 433070913 437167893 :=
  selected33 (needed14_33[0]) (List.getElem_mem _)
theorem item34_0 : Run 14 5443200000 (5443200000/6) 168714145 178216525 :=
  selected34 (needed14_34[0]) (List.getElem_mem _)
theorem item36_0 : Run 14 5443200000 (5443200000/6) 81669635 91278935 :=
  selected36 (needed14_36[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1.H1 := by
  exact ⟨⟨⟨⟨⟨orient (d := 6) item1_0 (by decide),orient (d := 6) item2_0 (by decide)⟩,⟨orient (d := 6) item3_0 (by decide),⟨orient (d := 6) item4_0 (by decide),orient (d := 6) item5_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item5_1 (by decide),orient (d := 6) item5_2 (by decide)⟩,⟨orient (d := 6) item5_3 (by decide),⟨orient (d := 6) item5_4 (by decide),orient (d := 6) item6_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item7_0 (by decide),orient (d := 6) item8_0 (by decide)⟩,⟨orient (d := 6) item9_0 (by decide),⟨orient (d := 6) item10_0 (by decide),orient (d := 6) item11_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item12_0 (by decide),orient (d := 6) item13_0 (by decide)⟩,⟨orient (d := 6) item14_0 (by decide),⟨orient (d := 6) item14_1 (by decide),orient (d := 6) item14_2 (by decide)⟩⟩⟩⟩⟩,⟨⟨⟨⟨orient (d := 6) item15_0 (by decide),orient (d := 6) item16_0 (by decide)⟩,⟨orient (d := 6) item17_0 (by decide),⟨orient (d := 6) item19_0 (by decide),orient (d := 6) item20_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item21_0 (by decide),orient (d := 6) item22_0 (by decide)⟩,⟨orient (d := 6) item23_0 (by decide),⟨orient (d := 6) item24_0 (by decide),orient (d := 6) item25_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item26_0 (by decide),orient (d := 6) item27_0 (by decide)⟩,⟨orient (d := 6) item28_0 (by decide),⟨orient (d := 6) item29_0 (by decide),orient (d := 6) item30_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item31_0 (by decide),orient (d := 6) item32_0 (by decide)⟩,⟨orient (d := 6) item33_0 (by decide),⟨orient (d := 6) item34_0 (by decide),orient (d := 6) item36_0 (by decide)⟩⟩⟩⟩⟩⟩
