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

-- Raster14R038
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL38 : Grid := ⟨10, 1421, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349, 1399]), [(10, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1133, 1151, 1259, 1279, 1343]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 899, 944, 959, 1007, 1049, 1119, 1133, 1151, 1199, 1259, 1343, 1399])], addDigits 0x8002280000008000002000000208000001200000200000080208002288218400080000000000080002000080202 12884 0x20000000080000000000000000000000000000000004800000000020004000000000000000000820000800000020880000800020000000000000020000008000800000800000020000004000800000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000200000000800000208000008001008000000240200204800000008203881000a4820100800004800b000281208000800208a400000000002010808888002080040000000000000000208800000200000000020000000000000600020000001001000000000000000010000001000000000000000000000000001000000800000000800000000000000000000000000000020000000000000000000000801000000000000004000000000000004000000004000000000a00000000000000000000000000200004181110ba976d39e884133589740499108a49269000600210108100100144158a6028d094005c4f4427a4300a442a05682485054007542031ba11a40420f34240510d601000008000000000244000008000000000040000000000000000000000000000040000000000000040000000000000000000000000000000200008200200200000000000200200000000000000000000000020000000002000080000000008000a0000000800000002000020080000000000080000100020000800020020020800000000000000400820028030000020000200020808004000004200820020020000000800020820080800002028062800020820020120802820022100022828000000010000000000000000002000000000000000000000000000000000200000000000000000000008000000000000000000000000008000000000000000000000000000000000000800000000000000000000001008002048000000000120000000040100000004000000100080020008840004d0a0000000000000000000000000000002010002402012000000000080200020000000000000200800008000009000000000001000000400000001001021000000000000000010000000008000001020000000000000021008000020000000158434c46454892c61531cc4064817946c365a4d04de797c9edcf50b4cd74bac24586562e60b4812081504b87650ad50085d168d20dc8218d4c44cc49f1ce0495372cd002010000082906808a808001200440008041800008000000000000000000844040000081000000002002e200000440a102022000002120010002a2000081000024010202000000210000000002400000000000000000000300000000000000000002010000000000000100800000000000000080000000000000000000010000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000080000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000800000000000000000000000000000000020a00800080004000000000000000080000000200000000000000000002000020020800000000000020000120a0000080002000210003402002002200000002000000101002010100000081020002002080000102082000000000000000000088002000802081000000000002008010020200200002010210000000000203220000000000000101010000100000001001004000000000100000000001000000000000000000000001010000400104000000000000010100000001000000010000000100000100000000010001400000000000000000000001001000010001000000000000000000100400080100100005000000110101100401000011000000000000100100000100010010010004004000000100100010000550040504400504400100110004005140004005000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL38 : gridL38.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH38 : Grid := ⟨10, 1833, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 165, 209, 297, 341, 374, 385, 429, 451, 484, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1375, 1397, 1529, 1573]), [(0, [0, 33, 99, 198, 495, 627, 1023, 1122, 1287]), (9, [0, 33, 99, 132, 198, 297, 429, 495, 891]), (3, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115, 1275]), (8, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 205]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 203, 273, 329, 413, 441]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 255])], subDigits 0x3f8 17520 0x4000000000000080000000000400200000000000200000240880655820040120088224c002050050214873ffffffb8f4295000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH38 : gridH38.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R038
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need38 : Fin 14 → ℕ := ![25025, 11264, 891, 1, 1, 675, 1, 7, 27, 1024, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base38 : Fin 14 → ℕ := ![25025, 11264, 17820, 1, 1, 2700, 1, 3780, 540, 1024, 2700, 17820, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels38 : Panels := ⟨1, 540, 1983903, [], subDigits 0x4 21204 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x400800800028000000880808802008000008000000000000800800000800080000000020020000000800800000002a00202822002820000800880020028a00020028, [3674, 3690]), (0x80000000000000000000000000000080080000000000000000000080000080000000000002000000000000000000000000, [3674, 3693]), (0x8000000000000000000000000000000000, [3675, 3684]), (0x808000200082000000000000008080000000800000008000000080000080000000008000a000000000000000000000000008000080008000000000000000000802, [3675, 3690]), (0x10400000000000010000080100000000010001080000000000011000000000000000808000000800000008000000000000000800000000000000000000000000000, [3676, 3677]), (0x8000000000000000000000000000000080000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000, [3676, 3681]), (0x8000000000000000000000000000000000000020000000000000000000000000000000000000000, [3676, 3691]), (0x40000001000000000000000000000001000100000000000000000000000000000000008000000000000000000000000000000000000000000, [3676, 3692]), (0x4000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3676, 3697]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3677, 3684]), (0x10000000000000000000000010400000400000000000012010010000000000010000000000010080000000400100010010400000010410000000000000000000440010, [3677, 3693]), (0x400000000000000000000000000000000000000000000000000000000, [3678, 3681]), (0x100000040000000000000000000000000000100000000000000000000000, [3678, 3687]), (0x1000, [3678, 3691]), (0x10000000000000000000000000000400000000000000000000000000000000010400000000002000000000000000040000000000000000000000000000000, [3678, 3693]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000, [3679, 3681]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3679, 3684]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3679, 3687]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3680, 3684]), (0x100000000000000000000000000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000000000000, [3681, 3684]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3681, 3687]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3681, 3689]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3681, 3690]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000, [3682, 3684]), (0x200000000000000000000000000000000000000000000000000000000000008000100000108000000000000000800000000000, [3682, 3687]), (0x4000000000000000000000004000000000000000000000000000000001000000000000000000, [3682, 3688]), (0x800004148340454000008002200040004000040000000000000000000220200000408000000010013100000220500101000000001000000150000000000012008001, [3682, 3690]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3682, 3693]), (0x100000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3682, 3697]), (0x800000000000000000000100, [3682, 3698]), (0xac21a62322a449630a98e6203240bca361b2d26826f3cbe4f6e7a85a66ba5d6122c32b17305a409040a825c3b2856a8042e8b46906e410c6a6226624f8e7024a9b96680, [3683]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3684, 3687]), (0x100000000000000000000000000000000000000000000000000000000000000000000, [3684, 3690]), (0x400000000000000000001004000000000000000000000000000002000000000008008000000000000000080000000000000000000000000000000008000000000000000, [3684, 3692]), (0x100000000000000100000000100000000, [3684, 3698]), (0x100000000000000000000000000000000000000000000000000000, [3685, 3687]), (0x80400102400000000001000000002000000000000000000004001000400000268000000000000000000000000000000010080012000010000000000, [3685, 3690]), (0x200000000000000000042000000400000000000000000000000000000000000000010080000000000, [3685, 3693]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3686, 3687]), (0x400000000000000000000000000400000000000000000000000000000000000040000000, [3686, 3693]), (0x1000000000000000000000001000000001000000000000000000000, [3687, 3688]), (0x20000001401800000000010001000400000000200001001000000000000000041000040000000002000001001001000040040000000001000400000000000000000000, [3687, 3690]), (0x4000000000000000000000000000000000000000000000000000000000000000000, [3687, 3693]), (0x40000000000000000000000000000000000000040000001000000040001000000000000001000000000040000000000001000000000040000000000000000000000, [3687, 3695]), (0x1000000000000000000000000000000000000000, [3687, 3696]), (0x1000000000000000, [3688, 3689]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3688, 3691]), (0x40000000000040000000000000000000000000004000000000000040000000000000000000000000, [3688, 3693]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3688, 3694]), (0x20000040000000000200000000000000000000000000000200000000000000200000000000000000000000000000000000040001001000000000, [3689, 3690]), (0x8000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3689, 3697]), (0x20000000000000020000000000000000000000000000000000000000000000000, [3690, 3691]), (0x1000000000000000000000041000000000000040000000000000000000000000000000400000000000000000000000200000000000000000000000000, [3690, 3695]), (0x4000000000004000000000000000000000000000000000040000000040, [3690, 3698]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3691, 3695]), (0x4000000000000000000000000000000, [3691, 3696]), (0x4000000000, [3692, 3693]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3692, 3695]), (0x4, [3692, 3698]), (0x4000000, [3693, 3698])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs38 :
    Inputs 5443200000 840 175 1080000 396572 3 2 need38 base38 gridL38 gridH38 panels38 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows38 : panels38.ok gridL38.out gridH38.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected38 : Needed14_38 :=
  bands doneL38 doneH38 inputs38 rows38
    (xs := needed14_38) (by decide +kernel)

end SunCheck14
end

-- Raster14R040
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL40 : Grid := ⟨13, 959, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 755, 767, 799, 809, 863, 899, 944]), [(0, [0, 143, 286, 429, 572, 715, 858]), (13, [0, 143, 286, 429, 572, 715, 858]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 599, 629, 639, 647, 674, 699, 799]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 566, 575, 599, 629, 639, 671, 674, 719, 767, 799, 809, 863])], addDigits 0x400000010010002643000e804c800024800009909800244844141c0500c0a896002084802486924096402820ca02240808b04a0824002080124092010108412882480a024248000841301020008100800000210c2000000011000000100020000200000000000000000000000020000000000018000000010008000000400000200610008009000a400400482002000000002008282000002084480000002c059c6d144049a7d3c9ac7b707783777f587d7c544547f3d9953143e350c515576157df7147d96965966135d55f153918f75749255758745d558d936d14df553ed71d1155c19597df759e0285db3366c3700000892a2000200001800908000000000000282020040002028800800a0000880000022800000800020000802004430080800080020022003020002000204000402c023c4008008001483004400000080600008400000010030000320008200304010002800000200002210a0102000820000c0240102000040001000000240008000201012208045100080900000000000000004008000001091180c8101008239a41b096480c0000048102240880020001820a000002208a20002238080108a80008200200002808c2038020008000002080a103a2a808000080820082c00020a082040002200200080320cc08108a239263bcb6480c00100481203008800b0283820a200802228822212232280008a8010c1a0200802908ca032080c08200280690a1a3aba822402c80c22082800820a2a0082820200a208c4b00cc093c8fffff76f5dfffdffffcfff6f5ffffffffffffd7effffffff7ff7ffffbfdffff7ffffffff7fffff7fffdffff7ffffbfcf77f7ffffff7ffdfffcfdffbffffdfbfffbff3fde7bff7fffffebfcffbffeffffffbf7fdf7d7ffffeffcffffcdffffdf7ffbffffef5ffffff7fffddef3fefdfff7fffffbfdbdefdffffdfffefffffffff7fffff5fef7dfd7fbfefff3f7fffffffffffffff7fffffffffff7fe7fbffffff7ddffbe5f5ffffffffefbfffffff7fffdfbfeffedfffff7d5fffffef9fddfff77dffff3f7bffffffffdfffeffffff7df7ffffffdefeddd7fbefdff7ffffffffffffffdff7bff5fffffef7ee5f7fffebf5bc6dfe46a9a7f3c9beff784e93775f587b5c747567f7d99d33c9c3dccc55566957df77659f6b4db6617dd45f357dd9fff5cf3df6da51575bec976d74f67c7ed75d1d55fdbdb5dff5be4eec7ffa76ebfffe4dfee9a127b3edfeff79cddb7fdff6fbdb3cf66fdfd8bf37d9d6dfcef55bfff7fefbbdbeebfbf7e3fff6fff7fbdbfff5cf7f7efd5bf7f3aeffe7f6fffeffdf5d3f7ffdbdffdffdffeefe5ff8f7fffffffffffdffffffffff7fffffffffffffffffffdffffbfffffdf7ff7ff7fffff7fffffddffdffffffffbfffffdffbbeff7fffff7ff7fffdf7dffffbdfffffbfffbfdbfdcbfffdff7fffb7dfdbb7ffff77ddff9f535fffffffeffbf7ffeff7fffdfdfefffddfffffddfffffffdfddffff7dffff7e7ffffffdeffb7ffffffbf7dffdff9e7df7cf4dffdbfdbffbfdefdbfffffdfdff7d7dfffffdf73b7ff37efc37820104902a010200200840608008000800001211010042c4a408c08860220a0082000020000042820120008000804c308801008a0080820282028142809200020c244223a02020080005820248410040a23820099f6c80834000009810c08008b84a68a8b280803228030040b30aa0d1ea0208ad8629014498e8222804282e4080220ca280d0ea0a402480689080181002082a8280042208240a102a041901400403200924c984c02028086222080a02204a4cb3bb0282760c80e38ac1300a48008000c5a430406011a00080008840308821000000186020431201828000b4020c24600124200000000d1208407081000412042220810443243048612608000a4040041209020244a4c2418202382a804080100004114b248140009a08a04270888108a892ea00a0433601c0301804128e2e48812424a200a415931840a19000202808328124000104100081140080005000300100004080804000104004a0080000000000412 332 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL40 : gridL40.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH40 : Grid := ⟨11, 1424, (8, [0, 7, 14, 21, 35, 49, 56, 77, 119, 161, 182, 245, 371, 497, 560, 749, 1127]), [(11, [0, 176, 352, 528, 704]), (3, [0, 16, 48, 64, 160, 208, 496, 640]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715]), (4, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (7, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (5, [0, 5, 10, 25, 30, 40, 65, 85, 100, 130, 205, 265, 310, 400, 625, 805, 940])], addDigits 0x20122a353e4647d760138ca8341a9524a80eb690cc31830f0b4241b2de42aa5a5544216de9deece179bd36ab0264578bd5022a8ec2ec1908e236ba295aca5ce0f6529b2f1d27ce2ea1dbe79912ab43127ab0964e19c4a10e8a122bdf0b81795b5be1dfaf87f89596993513ff65aae2b97a4a3360519bd2f4997f39729bdf48dae393eadb06699dcec1ffe9ec4e6f9a11aa4f0ae378fb17330f4fd363eb3fd4f3799766edfbaeb6dd2bb88bf8adfbefd8f37caf1d4583fbad5668a13b4bef0db9a8f3ff7840beff169bb8b60f78bf8f3f6f634fb22c6ffc4f5fbdeb99f527549db7ed3a7fdfeaaad9e2283f1e49fde36df7565f2fbdeb6a45ac1fb4a163f95eefa2f139fc3fdf3fd11fea3f3dbebcc8f4aafddfb1bf7cf5bf4fcea32ab3557dfe7fbfa52f557457edc3d7be3f67d3d3cba3ee3db937b7eef3ecb7ddfabb37dfa8ffeef6f3bebfb16e972f79f8f0b9e73feefdf951bf3aaf2ebfff3797f7f75e9f3c18bffd3319fdfddfaf7fb7bcd3a0d7b3ef59ff3f1fde7f6f71dfeea9db6fde8ee7a9f7977ef399ef66d3f3d9fbf3b5dd4bebbdfbafff9ffdfddaa3fffb453f241784ffdee7fce6daff93df7e7fbb1f6bf0ffed5faba7ffeb93e6dac8b7f72fb6c4e3dbfbdcca53939febc6ba6cfadcd9aba97f6ff1d9bb777fae5a25e0ff56ba377f7bbf5927d17fef7e7f3f2b8736975ab4fe3b364fcd619fc6effaebdb6f217ff783a6dee3bf2be39b9f75ce7afd5df7c7b75da8f4b378b6936f52b471ecf7f9743f6fd725f2f3f93d3c7b6fba8bf2b04b797ce6ae25ba65ff5f0b7cfdfa0c8fcdf3a963a63aadbdbcebf763ff49f73faecaf6d6faedbeb41db7b2fef37bf5ee55b5ef93f18fd1549dee372a120deecb70a49f18ab9d752beaadea3fabbb08ebef9bfaf6b2041 6132 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH40 : gridH40.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R040
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need40 : Fin 14 → ℕ := ![143, 275, 6237, 1, 1024, 27, 25, 1, 27, 7, 1, 22275, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base40 : Fin 14 → ℕ := ![143, 35200, 6237, 1, 5120, 17280, 3200, 1, 17280, 4480, 1, 22275, 56320, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels40 : Panels := ⟨1, 640, 911360, [], addDigits 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 7572 0x0, [(0x1000000000000000000000000000000000000000000002000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1427, 1429, 1430, 1433, 1435, 1438]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1428, 1429, 1430, 1431, 1432, 1442]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1429, 1430, 1431, 1432, 1433, 1435, 1436]), (0x40000000400000040000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1429, 1430, 1431, 1433, 1434, 1435, 1442]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1429, 1430, 1433, 1435, 1438, 1440]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1429, 1430, 1438, 1439, 1441, 1442]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1430, 1431, 1434, 1435, 1436, 1437, 1439]), (0x1000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1426, 1428, 1429, 1430, 1431, 1432, 1442]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1426, 1429, 1430, 1431, 1434, 1439, 1442]), (0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1429, 1430, 1431, 1433, 1434, 1435, 1436]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1429, 1430, 1431, 1433, 1434, 1435, 1440]), (0x8000001240000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1429, 1430, 1433, 1434, 1435, 1436, 1438]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1430, 1431, 1432, 1433, 1434, 1439, 1442]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1430, 1431, 1433, 1436, 1439, 1441]), (0x20000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1430, 1431, 1434, 1435, 1436, 1437, 1438]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1428, 1429, 1430, 1431, 1432, 1434, 1435, 1440]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1428, 1429, 1430, 1434, 1436, 1437, 1439, 1441]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1428, 1429, 1431, 1432, 1433, 1434, 1435, 1439]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1428, 1430, 1431, 1434, 1435, 1436, 1437, 1438]), (0x40000000000000040200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1429, 1430, 1431, 1432, 1433, 1434, 1435, 1442]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1429, 1430, 1431, 1432, 1433, 1434, 1439]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1429, 1430, 1432, 1435, 1436, 1438, 1440]), (0x8000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1427, 1428, 1429, 1430, 1431, 1432, 1442]), (0x100000000000, [1425, 1426, 1427, 1429, 1430, 1433, 1434, 1435, 1438]), (0x400000000000000000000000000000000000000400000000000000000000000000000000000000400000000000000000000000000000000000000800000000, [1425, 1426, 1427, 1429, 1430, 1435, 1438, 1440]), (0x10000200000600008000000000010010002440400408000000a00000000000000400001000080008000000001000000000000000001000000000208240000202000000001000000000000, [1425, 1426, 1428, 1429, 1430, 1433, 1434, 1435, 1442]), (0x100800000000000000020000000000000004004001000000000004020040000000, [1425, 1426, 1428, 1429, 1431, 1432, 1433, 1434, 1439]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1428, 1429, 1432, 1433, 1434, 1439]), (0x200000000000000000000000000000000000200000000000000000000200000000000000000000000000000000000000000000, [1425, 1426, 1428, 1430, 1431, 1434, 1436, 1439]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1431, 1432, 1433, 1438, 1442]), (0x400000000000000000000000000000200000000000000000000010000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1431, 1433, 1434, 1435, 1442]), (0x2000000000400000000000000000000000400000200000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000200000, [1425, 1426, 1429, 1430, 1432, 1433, 1434, 1435, 1440]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1432, 1433, 1435, 1440]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1432, 1433, 1437, 1438, 1440]), (0x800000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1432, 1435, 1438, 1440]), (0x40000008000200000000000000000000000080000200000000008000000000000000000000000000000000000000080000000000000000000000000000000000000000000000008000, [1425, 1426, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x100000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1433, 1435, 1438, 1440]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1433, 1435, 1438, 1442]), (0x10000000000000000000000040000000000000000000000, [1425, 1426, 1429, 1430, 1434, 1438, 1439, 1442]), (0x2000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1431, 1432, 1433, 1434, 1435, 1439]), (0x40000000000000000000000000000000000, [1425, 1426, 1431, 1432, 1433, 1434, 1437, 1439, 1442]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1428, 1429, 1430, 1431, 1433, 1435]), (0x800000000000400000000000000000000000000000000000000000, [1425, 1427, 1428, 1429, 1431, 1432, 1433, 1440]), (0x20000000000000000000, [1425, 1427, 1428, 1429, 1431, 1434, 1435, 1437, 1440]), (0x10000, [1425, 1427, 1428, 1430, 1431, 1432, 1433, 1434, 1438]), (0x8000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1428, 1430, 1431, 1432, 1433, 1435, 1442]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1428, 1430, 1431, 1434, 1435, 1436, 1439]), (0x2000000000000000000000000000000000000000000080080400000000000010400000000002000000000000080400000002400000000001000000080000400000400000000000000, [1425, 1427, 1429, 1430, 1431, 1433, 1434, 1435, 1442]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1429, 1430, 1431, 1433, 1434, 1437, 1439]), (0x2000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1429, 1430, 1431, 1433, 1435, 1438, 1442]), (0x10000000000000000000000000000000000000000000000002000002000000000000000000000080000000000000000000080000000000000000000000000002080800000002002000000000000000, [1425, 1427, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x400000000002400000000000000000000000001000000000000000000000000000000000000000, [1425, 1427, 1429, 1430, 1433, 1434, 1435, 1438, 1442]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1428, 1429, 1430, 1431, 1433, 1435, 1438, 1440]), (0x800000000000000000000000000000000000000000000000000000000, [1425, 1428, 1429, 1432, 1433, 1434, 1435, 1436, 1437, 1439]), (0x40000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1428, 1430, 1431, 1432, 1434, 1435, 1436, 1437]), (0x10000000000000000000000000000000000000, [1425, 1428, 1430, 1431, 1433, 1434, 1435, 1440, 1442]), (0x800000000000, [1425, 1428, 1431, 1432, 1435, 1436, 1437, 1438, 1439]), (0x2008000000000000000000000000000000000000, [1425, 1429, 1430, 1431, 1433, 1434, 1435, 1436, 1437]), (0x80000000002080000000000000002000000000000000000000080000000000000008000000000001000, [1425, 1429, 1430, 1431, 1433, 1434, 1435, 1436, 1442]), (0x80000010010000000000, [1425, 1429, 1430, 1431, 1434, 1438, 1439, 1442]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1429, 1430, 1432, 1433, 1434, 1435, 1436, 1440]), (0x80000000000000000000000000000000000000000000000000000000000000, [1425, 1429, 1430, 1433, 1434, 1435, 1436, 1438, 1442]), (0x10000000000000000010020080000000000000000000000000000000000000001000000000, [1425, 1429, 1430, 1435, 1436, 1437, 1438, 1440]), (0x200000000000000000000000000000000000000000000000000000, [1425, 1430, 1432, 1433, 1434, 1435, 1436, 1437, 1439]), (0x800000, [1425, 1431, 1432, 1433, 1434, 1435, 1436, 1437, 1438]), (0x20000000000000000000000000000, [1425, 1431, 1433, 1434, 1435, 1436, 1437, 1439]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1428, 1429, 1430, 1431, 1439, 1442]), (0x8000000000000000000000000000000000000000, [1426, 1427, 1428, 1429, 1430, 1433, 1435, 1438, 1441]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1430, 1431, 1432, 1433, 1435, 1438]), (0x80000000080000000000000000000000000000000000000000000000800000000000000000000000000000000000000002000000000000000000000000000, [1426, 1427, 1429, 1430, 1431, 1433, 1434, 1435, 1436]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1430, 1431, 1433, 1434, 1439, 1442]), (0x80000000000000000000000004000100000100000000000000040000000040000004000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1430, 1432, 1433, 1434, 1435, 1440]), (0x200100408080000000000000000000000820800000200800000001000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x4000000000000000000000000020000000000000000000000000000000000000000000000000000000000000020000000004000000000000000100000000000000000000000000000100000, [1426, 1427, 1429, 1430, 1433, 1434, 1435, 1440]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1431, 1432, 1433, 1435, 1436, 1437]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1430, 1431, 1432, 1433, 1435, 1436, 1439]), (0x10000000010000000000000000000000000000000000000000000000000000000000000000008000000000000, [1426, 1427, 1430, 1431, 1433, 1434, 1435, 1436, 1441]), (0x800000000000000000000000020000000200000020000000000000000000000800000000000000000000000000000000000102000000000000000000000000000000000000000000000000100, [1426, 1427, 1430, 1431, 1434, 1435, 1436, 1437, 1438]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1430, 1431, 1434, 1436, 1439, 1441]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000, [1426, 1428, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x800000000000000000000000000000000800800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000, [1426, 1428, 1429, 1431, 1432, 1433, 1434, 1435, 1439]), (0x800000000000000000000000000000000000, [1426, 1429, 1430, 1431, 1432, 1433, 1434, 1435, 1442]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1429, 1430, 1431, 1433, 1434, 1435, 1436, 1437]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1429, 1430, 1432, 1435, 1436, 1438, 1442]), (0x20000000000000000000000000000220000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1429, 1430, 1433, 1435, 1436, 1438, 1440]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1429, 1430, 1433, 1435, 1438, 1440, 1441]), (0x200000000000000000000000000000000000, [1426, 1430, 1431, 1433, 1434, 1435, 1436, 1437, 1441]), (0x2000080000000000000000000000000000000000000000000, [1427, 1428, 1429, 1430, 1431, 1433, 1434, 1435, 1436]), (0x80000000000000000000000000000000000000, [1427, 1428, 1429, 1430, 1431, 1433, 1434, 1435, 1440]), (0x200000000000000000000004000000000000000000000000000000000000000002000000080000000000000000, [1427, 1428, 1429, 1431, 1432, 1433, 1434, 1435, 1439]), (0x200000000, [1427, 1428, 1429, 1432, 1434, 1435, 1437, 1442]), (0x200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000200000000000000000000000000000000000000000000000000000000, [1427, 1428, 1430, 1431, 1432, 1434, 1435, 1436, 1437]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000, [1427, 1428, 1430, 1431, 1432, 1436, 1439, 1441]), (0x8000000000000000000000000000000000000000000000000000, [1427, 1428, 1430, 1431, 1433, 1434, 1435, 1436, 1441]), (0x8000000000000000000000000000000000000000000000000000000020000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1428, 1430, 1431, 1434, 1435, 1436, 1437, 1438]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000040, [1427, 1428, 1430, 1431, 1434, 1435, 1436, 1441]), (0x200000000000000000000000000000000000000000000000000, [1427, 1428, 1430, 1431, 1436, 1437, 1439, 1442]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1428, 1431, 1432, 1435, 1436, 1437, 1438, 1439]), (0x80000000000000000082020000000000000000000000800000000080000080000000000000000000000002000000000, [1427, 1429, 1430, 1431, 1433, 1434, 1435, 1436, 1437]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1429, 1430, 1431, 1433, 1434, 1435, 1437, 1440]), (0x10000000400000080080000008000008008000000001004010000001200208080208000008000200040020000000040000000008000000200000000000000000000000000002000000080000, [1427, 1429, 1430, 1431, 1433, 1434, 1435, 1442]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1429, 1430, 1431, 1433, 1434, 1436, 1437, 1439]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1429, 1430, 1432, 1433, 1434, 1435, 1436, 1440]), (0x40000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000, [1427, 1429, 1430, 1433, 1434, 1435, 1437, 1442]), (0x4000000, [1427, 1431, 1432, 1433, 1435, 1436, 1437, 1438, 1439]), (0x8000000200000000008000000000000200000000000008000000000000000000000000008000000000000000000000000000000000000000000002000000000000000000000000000000000000, [1428, 1429, 1430, 1431, 1432, 1433, 1434, 1439]), (0x20000000000000000000000000, [1428, 1429, 1431, 1433, 1434, 1437, 1439, 1442]), (0x800000000000000000000000000000000000000000000000, [1428, 1429, 1432, 1433, 1434, 1435, 1437, 1441]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1428, 1430, 1431, 1432, 1433, 1434, 1435, 1436, 1437]), (0x8000000, [1428, 1430, 1431, 1432, 1434, 1435, 1436, 1437, 1438]), (0x598451440012793c9ac7b704483775f507958144447d3d0953141c250c415526157de7105986941966135d45f153918f755492556505055518c936114d6543ed71d1155c19595df759e02845b3066c37, [1429, 1430, 1431, 1432, 1433, 1434, 1435, 1440]), (0x8000000000000000000000000000000008000000000000000000000000000, [1429, 1430, 1431, 1432, 1433, 1434, 1439, 1442]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1429, 1430, 1431, 1432, 1433, 1435, 1437, 1440]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1429, 1430, 1431, 1432, 1433, 1435, 1438, 1440]), (0x8000000000000000000000000000000000000000000, [1429, 1430, 1431, 1433, 1434, 1435, 1436, 1437, 1442]), (0x20000000800000000000020000000000000000020000000000000000000000000000000000000000000000400000000000000000000000, [1429, 1431, 1432, 1433, 1434, 1435, 1437, 1439]), (0x20000000000010000000100000000200000000000000000000000000000000000000000000000008000000400000200610008001000200040040200000000000000028200000200448000000280, [1430, 1431, 1432, 1433, 1434, 1435, 1436, 1441]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000, [1430, 1432, 1433, 1434, 1435, 1436, 1438, 1441]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000008, [1431, 1432, 1433, 1434, 1435, 1436, 1437, 1442])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs40 :
    Inputs 5443200000 840 124 1080000 1275058 0 1 need40 base40 gridL40 gridH40 panels40 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows40 : panels40.ok gridL40.out gridH40.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected40 : Needed14_40 :=
  bands doneL40 doneH40 inputs40 rows40
    (xs := needed14_40) (by decide +kernel)

end SunCheck14
end

-- Raster14R042
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL42 : Grid := ⟨11, 969, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 139, 143, 149, 159, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 255, 279, 299, 314, 323, 349, 377, 419, 449, 479, 485, 503, 524, 575]), [(11, [0, 143, 286, 429, 572, 715, 858]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 869, 880, 913]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 95, 99, 104, 125, 127, 149, 167, 188, 224, 279, 431, 511, 599, 863, 895]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 95, 99, 104, 111, 125, 127, 134, 139, 143, 149, 159, 167, 174, 179, 188, 191, 215, 223, 224, 255, 287, 299, 314, 335, 359, 377, 383, 399, 447, 449, 479])], subDigits 0x4049249a6db2da692cb2d9fe9aef2ebe6bffbfff3effffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 9180 0x4049249a6db2da692cb2d9fe9aef2ebe6bffbfff3effffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfb6db65964d2596d36d26017511d141d4004004c1400040000000000000000000000000000000000000000440441551000115555f55d8000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL42 : gridL42.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH42 : Grid := ⟨11, 1672, (2, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711, 999, 1143, 1251, 1431]), [(6, [0, 128, 256, 384, 896, 1280]), (11, [0, 99, 297, 396, 594, 693, 891]), (5, [0, 15, 45, 90, 105, 195, 225, 405, 465, 825, 945]), (8, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567, 999, 1143]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 441, 497, 665, 889, 1001, 1337])], addDigits 0x120824120020004020904024920824920924800120800804904020900120120920120820924924820924020924120804804904924920920920124920124824124900924924820924920824904920900120920120920004924824804824020920120124924124820924800924920920920804924820824924924924024924924924900920920024924024124024924824920920824920904924904920904920900924924924824924924920904824904920924924924924924924124824920124924824924924924924924920924924924824924804924824924924924904924924924924924924924920904924924124924924924124924924824924824924924924924924924924924920904924924924924924924920924920924924924924924924924924924924924924924924924924924924924924824924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924920924924924924924924904924924924924924924924924924924924924924924924924924924924924924904924924924924924924924924924924924924924924924924924924924924924924904924924924924924920924824924924924924924924924924924924924924924924924924924924924924924924924924924924924924920904924124920924924924924924924924904924124924924924124924924924924924924924924924924924924924924924924924924904924924924924124924924924924924924924124924924924924924924924924924924924924920924924924924824924924924924924924924924924924924904924924924920924924924824924924924920920924924924924924924924924904924924924924824924924924924924924924924924904924920924924924924924924924924924924924924124924924924824924924904924924924924924924924924924924924924924924924924920924924924924824924924924924924924924924924924924920924924920924924824924924924924924924924924924924924924924924924924924924924920924924920924924924924924924824924924924904904924924804924920924924924924924924924924924924924920924924824924924924924924920924924124924924924920924924924924920924924924924924824920924924924920924804924924924924924924924924924924920924924924924924924924924924924924124824124924924924924124924924124924924924824824924924924924924924904924924924924924924924924924924924924924824924924924924924924924924924924924920920924924904824824924024924924924924924924924824924924924924924924924924924824924104124904924924924904920924924824904824824920924924924924920920924924124924924924924804924824924920924924904124924824120824124924924920924924924924924124924924924920820824924904924924900824900824904124920124924024924924924804120924120820924920820904820900824124920824924904924924124920124924824924924824924900924120924924820904924824104824120820020804100124120924920824824924824904920900920924020924800820904924920804924100924804820920024920120824120924920124900804920820024124124904820004104920004824024804 3328 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH42 : gridH42.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R042
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need42 : Fin 14 → ℕ := ![34749, 275, 11, 243, 7, 1, 2025, 256, 1, 243, 1, 1925, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base42 : Fin 14 → ℕ := ![34749, 29700, 11, 4860, 3780, 1, 8100, 34560, 1, 4860, 1, 1925, 53460, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels42 : Panels := ⟨1, 540, 904818, [], subDigits 0x1 15372 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffbaaaa82a8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1675, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [1676, 1677, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1693, 1694]), (0x400000400000002000, [1676, 1678, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1694]), (0x101249269a6cb69a4324b67fa2bb8baf8affeffecfafffeffffffffffffffffffffffffffffffffbfffffbfeefeef8abb, [1676, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694]), (0x455557d575fffffffffffffffffffffffffefedb6d964934965b4d349805944345065001000304000100000000000000000000000000000000000000000000000000, [1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693]), (0x1000000000800000400400010000001001000000000000000000000000000000000000000000001101105544, [1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs42 :
    Inputs 5443200000 840 129 1080000 1058259 2 1 need42 base42 gridL42 gridH42 panels42 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows42 : panels42.ok gridL42.out gridH42.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected42 : Needed14_42 :=
  bands doneL42 doneH42 inputs42 rows42
    (xs := needed14_42) (by decide +kernel)

end SunCheck14
end

-- Raster14R044
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL44 : Grid := ⟨7, 1195, (0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 39, 41, 44, 49, 53, 55, 62, 63, 69, 74, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 503, 511, 524, 559, 566, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 80, 95, 139, 149, 159, 167, 188, 191, 209, 215, 255, 279, 349, 399, 404, 447, 449, 485, 524, 559, 566, 639, 671, 674, 699, 767, 799, 809, 839, 863, 899, 944, 959, 971, 1007, 1049]), (3, [0, 1, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 139, 149, 159, 161, 167, 174, 188, 199, 224, 255, 269, 279, 299, 319, 323, 359, 377, 399, 404, 447, 449, 479, 524, 539, 559, 599, 639, 809, 839, 863, 895, 899, 959, 1007, 1079]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 111, 119, 125, 127, 134, 143, 149, 159, 174, 188, 191, 199, 215, 224, 255, 269, 279, 287, 314, 319, 323, 335, 349, 377, 383, 399, 404, 447, 449, 479, 503, 524, 539, 559, 575, 629, 639, 671, 674, 699, 719, 755, 767, 799, 809, 863, 895, 899, 959, 1007, 1079, 1119, 1133])], addDigits 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000007ffffffffffffffffffffffdfffffffffffffffffffeffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffff8000000000000000000000020000000000000000000000000000000000100000000000000000000000000000000000000000000000000000020000000000000000000007fffffffffffffffffffffedfffffffffffffffffdffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff8000000100000000000000120000000000000000020100000000000020000000000000800000000000000000000000000000000000020000020000000000000000000007ffffffeffffffffffffffeffffffffffffffffffdfeffffffffffffdfefffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff8000000000000000000000020000000000000000000000000000000000100000000000000000000000000000000000000000000000000000020000000000000000000007ffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff8 2892 0x100000100000000100000000100000004000100100000000000000000000000000800000000000000000000000004000000000020000000000000020000000000000000000100100496fffffffdffffeffffffffffffffeffffffffffffffefffffffffff7fffffffffffffffffffffffffbffffffffffdfffffdffffffffdffffffffffff8000100000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000007fffefffffeffffffffeffffffffffffffffbfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffeffeffb69000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL44 : gridL44.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH44 : Grid := ⟨13, 1566, (4, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 287, 335, 383, 447, 575]), [(11, [0, 33, 99, 132, 198, 231, 297]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 319, 374]), (8, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 279, 447])], subDigits 0x69813cf8fdfdfffefffffebf3ff9afbfbffffffffffffffff 19760 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000001000000002000000001000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000001000202022022022220002004000000000020000120020201000022000022012020010092002002320212000000002022000003012820825614086822222e361314365b2e0057351e023122ab31237577121337b3a1473351772313351e1b03322f25373b1d337f17563b7d3b2334567740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH44 : gridH44.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R044
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need44 : Fin 14 → ℕ := ![143, 11264, 6237, 1, 5, 27, 1, 1, 27, 35840, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base44 : Fin 14 → ℕ := ![77220, 11264, 6237, 1, 540, 540, 1, 1, 540, 35840, 1, 17820, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels44 : Panels := ⟨1, 540, 3585, [], subDigits 0x8 19968 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffdffdffdff6d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 7, 12, 14, 15, 17, 19]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000, [7, 8, 13, 15, 16, 18, 20]), (0x92dfffdffdbffffdfffffff7fffdbfdffffffffffffbfdffffffffffeffffffffffffffffffffffffff7ffffffffffbfffffbffffffffbffffffffffff, [7, 9, 12, 14, 15, 17, 19]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 12, 14, 16, 17, 19]), (0x20000000000000000004000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 12, 14, 16, 19]), (0x20000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000004000000000000, [7, 10, 12, 14, 15, 17, 19]), (0x20000000000000000000000000100000000000000000000000000000000000004000000000000000000000000000, [7, 10, 12, 14, 16, 17]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 12, 13, 14, 17, 18, 19]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [8, 10, 12, 14, 15, 17, 19]), (0x20000000020000000000000000800020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 14, 15, 17, 19])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs44 :
    Inputs 5443200000 840 271 1080000 1626664 3 0 need44 base44 gridL44 gridH44 panels44 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows44 : panels44.ok gridL44.out gridH44.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected44 : Needed14_44 :=
  bands doneL44 doneH44 inputs44 rows44
    (xs := needed14_44) (by decide +kernel)

end SunCheck14
end

-- Raster14R045
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL45 : Grid := ⟨8, 1059, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 20, 24, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 55, 62, 63, 69, 89, 111, 134, 139, 149, 159, 174, 179, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959]), [(6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 24, 39, 47, 62, 63, 174]), (3, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 133, 161, 168, 182, 273, 308, 329, 518, 693]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 880, 979, 1045]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 104, 111, 119, 127, 139, 143, 159, 179, 215, 242, 377])], subDigits 0xa01557faefffffffffffebbaaaaaa8000000004 7600 0xa01557faefffffffffffebbaaaaaa80000000040000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL45 : gridL45.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH45 : Grid := ⟨12, 1549, (2, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711, 999, 1143, 1251]), [(6, [0, 128, 256, 384, 896, 1280]), (12, [0, 143, 286, 429, 572, 715, 858, 1001]), (5, [0, 15, 45, 90, 105, 195, 225, 405, 465, 825, 945]), (10, [0, 55, 110, 165, 275, 330, 385, 605, 715, 825, 1100, 1265]), (8, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567, 999, 1143]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265, 1485])], addDigits 0x498a4ad220828826c238a402ba2c82348022286d02024bae8c0374812a2a88280213282383400210ed12874a222898624ab2208a328586a022220a8583440f2a68a420c413aa6a2bec812628d82ad2880a60e088b22c89802488aa88aa308982b43a20e4832a182aaa9f922091328af62a0880608222c8320638061650228e226284103c83820fa20003908e2fa2488ba7e8a202502b82caa4dc202ea092228a2369a2a600906a5032aaa2b2a8b03208220ec92038ab228b8b6c192880932b6c100a4a188aba3460f2248a2288082c47aa2ee00b6a950a27080a8d862a0312e8b4116882088eae928f2868ab0c620a0f3a3aa9a9a0091b84cea2a8a0262fb0a00f28ebe538678a2822ae28700360baa0fa8820e1bae890a60cb0aea8d0218334288868a922b868aa28a02e9ae22e0da2a816a82a20a2bba02008003edab2825a2aa82aeba2a50bbbb6a092ac288aaaa3c08d086a0aea801a2c8ba86288af28b2a36880ac94a620b2a28ae0b208a3aa6aa3a872b6b808fa824a2bc3ee8b2a203092ec2a8b2a8263eba2e844aaca5f50a8088a0a2a054000228a2122926fa0aa08a242582ea20ba22c0940a8026e8a230480a28ea2a80ea62880a2e08220a8222aa8a428888a4ba1e00e020bc8e8a9ab10bab220020a00a020281008d282b08aba492a0208a6e088e28a8832088ac8028203b28238820a8af22ca22aaa0363ab4560aaa6acaa8281a20b29aae488b228203f882ca00222a979410a00a0aa0808824202828a20223824228b842c18e40848224a3022880a4288806c8a0b08ba02029a01882e0baa2818b0a008048020a4830e02e800a4962aa89002a726e4222c0888bb02622800280043248a88a8a86e88944a20a31a8480c0a20028802809a2a0292a8a6022289628a81c80a00a2380911000100c82ea882208d2b22a22802e2c8a8018b82220a80a008020008c2c004e0280010860802a0080a82c1243b88462a08002c8a0ac884a02a102c88082ea80216f8e8008a002001220002180aa02a29b880238222b4020400800b02d289086a0220820b8820280280060800807a0b88200a4030a80a00a020210a22002008a4208ca082020923a0b3080013064222890202d20020020026800800b00888020883c220228008241a4e00c82910420128800c802800c0b004c0a00002c0802408c8020902908a0938a829240220a0e000041a20020480aa0280130800b840512008200801300600b884802608280822022a2000c002881320488200820380802002020280aa040020084000c80020a0100a0b2 5432 0x4000000000000000200000000000200000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH45 : gridH45.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R045
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need45 : Fin 14 → ℕ := ![34749, 275, 11, 243, 1, 7, 2025, 256, 1, 243, 1, 275, 18711, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base45 : Fin 14 → ℕ := ![34749, 29700, 11, 4860, 1, 7, 8100, 34560, 1, 4860, 1, 29700, 18711, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels45 : Panels := ⟨1, 540, 838578, [], addDigits 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 8596 0x0, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7faaa014400000000000511555555fffffffff, [1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566]), (0x280555febbfffffffffffaeeaaaaaa000000000, [1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs45 :
    Inputs 5443200000 840 9 1080000 1933711 2 1 need45 base45 gridL45 gridH45 panels45 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows45 : panels45.ok gridL45.out gridH45.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected45 : Needed14_45 :=
  bands doneL45 doneH45 inputs45 rows45
    (xs := needed14_45) (by decide +kernel)

end SunCheck14
end

-- Raster14R046
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL46 : Grid := ⟨6, 1228, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 89, 95, 99, 104, 111, 119, 125, 127, 134, 143, 149, 159, 174, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 349, 359, 377, 383, 399, 419, 431, 447, 449, 479, 503, 511, 524, 539, 559, 575, 599, 629, 639, 671, 674, 699, 719, 755, 767, 799, 839, 863, 899, 944, 959, 1007, 1023, 1049]), [(0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 55, 62, 63, 69, 74, 79, 80, 83, 89, 99, 104, 119, 125, 134, 149, 159, 161, 174, 179, 188, 199, 224, 242, 269, 314, 319, 349, 383, 399, 404, 419, 449, 524, 566, 674, 944]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 74, 79, 80, 83, 95, 99, 104, 111, 125, 127, 134, 139, 149, 159, 174, 188, 199, 209, 223, 224, 251, 255, 279, 299, 314, 319, 323, 349, 383, 399, 404, 431, 447, 479, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 755, 767, 799, 809, 839, 863, 895, 944, 959, 1007, 1079, 1119, 1133, 1151, 1199])], addDigits 0x400000000000000000000000000100000000000000000000000000000100414000000004000000000100400500000000000000000000000000000400000000014000000000000400400100010000000400400400000004400000400000010400000000100000000000400000000000000000004000400000000000000000000000000000000000000000000000000000000000000400000000000000000400000000000000000000000400100000000000000000000000010eeffeffffffffebeffedbbebbfbbfbffffffffffffffffffffbffbfffefffffffffefffffffbffeffbfbafbeffeffffbeffffbeefefffffffffffefffffeffffbffbfffefffffefbfebbfffffeffbc0000000000000400010000400000000000010000000000000000000000000000000000000000000010000000004000100100004000000000000004000004000000000000000000000100000004000fffeffbebfebfffffbbfffefeffeffbffaffbffbfffffffffffbfffffffffffafbfffffffebfffffffffffbbffbffefbfebffffefbffbffbffffbffbbffeffbffffbfefbffffbbffefbefbfffeffbc0000400000000100000000000000104000000010000000004000100000000000000000000004000000000100000000100000000004000000000000000000000000000000000010000500004000000114000000000000100024404404400004004000104000100004000010100000000010104000400000404500100000000100004000000000010100000000400004000000100000102040401440aa91400000000001 1908 0x40000000000000001000000004000000000000000000040000000000000000001001000000040001100000000000001005244045044000001004000000000000044000001000001040100000004001000045041000000001040040000000000000040000000000040040001000041040005040000004112ffea0000412dfbfeb6efeefeefffbefbeefffbeffffbffbefffffbfbfffffffffbfbefffebffbfefeebbfbffffffefbeffeffbffffffffbfbfffffffeffffaffeffffbfffffbe7eeeffaafd55aaaa00057fffffb480⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL46 : gridL46.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH46 : Grid := ⟨12, 1399, (5, [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 15, 19, 23, 29, 31, 39, 47, 59, 63, 79, 95, 119, 127, 159, 191, 239, 255, 319, 383, 479, 511, 639]), [(4, [0, 27, 81, 189, 405, 837]), (0, [0, 143, 286, 429, 572, 715, 1001]), (10, [0, 27, 81, 108, 189, 243, 405, 513, 837, 1053]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045, 1309]), (12, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045]), (9, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 26, 31, 35, 47, 53, 63, 71, 95, 107, 127, 143, 191, 215, 255, 287, 383, 431, 511, 575, 767])], subDigits 0xb2ffffb6ffbfbffff7f6efffffffffffffffffbffdf6fbafbfffffbffff7dfffbfffffffbffffffffffffffbefbffbffdfeffffffffffffbeffffffff7ffffffeffffefbffbfffffffffffffffeffffffffffffffffffffffffffffff 14860 0x40000000000000004040000100000000000000000000000000004000000000000109000000004180100201800942080000000400800008005008404c20811000050088410001c0310100000000000000000800000000002204000080000000000000020000000000000000000000000000000080000000000004000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000004000000000000000000000000000000000000000200000100000400811002040002100030000122000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH46 : gridH46.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R046
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need46 : Fin 14 → ℕ := ![143, 2673, 11, 1, 1215, 7, 1, 20736, 1, 5, 243, 11, 77, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base46 : Fin 14 → ℕ := ![90090, 2673, 11, 1, 17010, 630, 1, 20736, 1, 630, 17010, 6930, 6930, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels46 : Panels := ⟨1, 630, 2456, [], subDigits 0x8 15600 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3, 4, 11]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3, 6, 11]), (0x2a80014faffaed200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3, 9, 11]), (0x10500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3, 11, 13]), (0x100000000000000000000000000000000000000000000000000000000000000000000000, [4, 5, 8]), (0x4000000000000000000000000010000000000004100000000000000000000000000000000000000000000000000100000000000000000000000100000004100000000, [4, 5, 11]), (0x4000000000000000000000000000004000, [4, 6, 10]), (0x400000000100000000000000100000000000000000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000400000000000, [4, 8, 9]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000, [4, 8, 11]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000004000000000004000000000000004000000000000000000000000000000000000000, [4, 9, 10]), (0x112fbaa00000128fbeeb6efaebeebeebeebeeffebeffffbffbeefeffbfbffffebeffbfbeffaebffbfefeebaebfebffbefbaffefbbebfeffefbfbefbeeffebfefaffeffbebfffeebe7aaebeaafd15aa, [4, 9, 11]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [4, 10, 12]), (0x4000000000000100000000004010010000000000000000000000000000010000000000500000000000010010004000400000010010010000000110000010000000410000000004000000000000, [4, 11, 13]), (0x4000000000000000000000000000000000000000000000000000000000000000100000000000000, [5, 6, 9]), (0x4400000000000004000910110110000000000000000000000100000004000000000400000010000000114004000000004000100000000000000000000000000100000004000004000010000000000, [5, 7, 9]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 9, 12]), (0x10000000000000000010000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000, [5, 10, 11]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 11, 13]), (0x10, [5, 12, 13]), (0x100000000000000000000000000, [5, 12, 14]), (0x100000000000000000000000000000000000000000000000000100000000000, [6, 8, 10]), (0x400000000000000000000000000000000000000000000000000000, [6, 12, 14]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 10]), (0x10000000000000000000000000000010010000410000400000000040000000000000410000000000000000000000000000000000000000040400000001000000000000000000008100005102aa45, [7, 9, 11]), (0x4000000000000000004000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000004000000, [8, 9, 11]), (0x400000000000000000000000000000000000000000400000000000000000000000000000, [9, 11, 12])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs46 :
    Inputs 5443200000 840 401 1080000 1005951 2 0 need46 base46 gridL46 gridH46 panels46 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows46 : panels46.ok gridL46.out gridH46.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected46 : Needed14_46 :=
  bands doneL46 doneH46 inputs46 rows46
    (xs := needed14_46) (by decide +kernel)

end SunCheck14
end

-- Raster14R047
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL47 : Grid := ⟨5, 1238, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 44, 53, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 111, 127, 134, 139, 161, 174, 179, 188, 199, 215, 223, 224, 239, 242, 255, 279, 314, 319, 335, 349, 399, 404, 431, 447, 485, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 44, 53, 55, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 127, 134, 139, 159, 174, 179, 188, 199, 209, 223, 224, 239, 255, 279, 299, 314, 319, 335, 349, 399, 447, 479, 524, 559, 575, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 959, 1007, 1023, 1049, 1079, 1119, 1151, 1199]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 55, 59, 62, 63, 69, 74, 79, 80, 83, 95, 99, 104, 111, 119, 125, 127, 134, 143, 159, 167, 174, 188, 209, 215, 223, 224, 255, 279, 287, 299, 314, 319, 323, 349, 399, 404, 447, 479, 503, 524, 539, 559, 566, 575, 639, 647, 674, 699, 719, 799, 839, 863, 895, 944, 1007, 1049, 1079, 1133]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 71, 74, 79, 83, 89, 99, 104, 107, 111, 119, 127, 134, 159, 167, 174, 188, 191, 199, 215, 223, 224, 251, 255, 269, 279, 287, 314, 319, 359, 383, 399, 419, 431, 447, 503, 511, 524, 539, 559, 575, 629, 639, 671, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 1007, 1023, 1049, 1151, 1199])], subDigits 0x6fdffffffffffffffffffdffd7dff7fffffddfff7fd77d7dd7fffff7dfffffdfffdf7fffdfffffffffffffdfffdfdf7fffff7dffffffff7dfffffd7dffdd7fffffffffffffffffffff5df7ffff77de4000000000200000000000008000000080088002002208000000000000000000008200000000000000002000003f7dffffffffffffffffffffffffffff7dffffffffffffffffffffff7ffffffdfffffdffffffffffffffffffdfff7dff7ffdfffffffffffff7dd7fffff7dfffffdf7fffffffdfffffffffffffdfffdfffffffff7dfffffffffdfffffd7ffffdf7ffff7fff7fffffffffff7df7fffff7fffffdffffffdfffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffdfffffffffffdfffffc00000000208000000000800000a0000082000020002000000000002882000022000000800000080000000002000000000020000000802080000000000020000020800000000800000000000820001 3260 0x80000000000000000000000000000000000000000000000000000000003f7dfffffdf7fffff7fdf7fffff5f7ff75fffffffffffffffff7fffd77dfffffdf7ffdffffffffffffffffffffff7dff7ffdffdffffffdfff7dd7fffff7ffffffffffdfffffdfffffffffffffffffdfdf7fffff7dfffffffffdfffffd7fffdd7fffffffffffffffffffff7df7ffff77ffff7dfffffffffffffffff7ffdf7fdfff7ffffffffffffdf75fffffdf7fffff7dffffffff5fffffffffffff7fff7f7dffffffffffffffffffffffffffff7ddffffdfffdffffffffffff7ffffffdfffffdff7fffffffffffffffdfff7dff7ffffffffdfffdf7f7dd77ffff7dd7fd7ddffffffffdfffffffff7fffdfffdfffffff108200000200020000028000228800008000800000020000a20800008800008220000020000000000800208020008008008200020208a20000208a00a08a00800000a0000000020020800080820003c0000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL47 : gridL47.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH47 : Grid := ⟨12, 1389, (3, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 26, 31, 35, 47, 53, 63, 71, 95, 107, 127, 143, 191, 215, 255, 287, 383, 431, 511, 575, 767, 863]), [(8, [0, 27, 81, 189, 405, 837]), (12, [0, 143, 286, 429, 572, 715, 1001, 1144]), (2, [0, 27, 81, 108, 189, 243, 405, 513, 837, 1053]), (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045, 1309]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045, 1177])], addDigits 0x318630ca7d4fa9f736e79c739e72ce59c3b9772ee7dcfb9e73ce718ab1d63ac758fb1f636e75cdb9c73ce79cf39c71ce3bc7b9d73ee7dcf19ff1ee7dc7f9ff3ee7dcfb9f73de7fc5b9f736e7dcf99d737c7fcff9ff3fe67cff9ff3ee6fcfb9b734e6fcf79ff37e7fcff9ff3ee7dcff9ff3fe7fcff9ff3eefdddb9f737effdffbdf77effdd7bff7de7f0df9df3de7f4ffb9fffef3dffbf77fef3dffbef7defbdff9ff3de77eff9ff5fef7ffffffff6ffdffffff7efffd5fffffffffffbdf75ef7df7fffffef7df7bf7ffeffddfbefffffffffbff5ffffffffffdfffffdffffffff7ffffff7feffdefbdf7fcffddfbdf7ffffff7ffffffffdffdffffff7f7ffffffffdffffffffffffffffffffffffdfffdf7fffffffffffffffdfff7feffddfbdf7fffffdffff77fffdf7dfffffffdffffffffffddfffff7ffffffffff7ffffffffff7fffffffbfffffffffffff7fffddfffff7ffffdffff77fffff7ffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffbffffdfffff7feffffffff5fefff7ffff5fefdd7fff7fffffdfffff7dfdfffffff7ffffffffff7ffffffffff7ffffffffff7ffffdffffffffdfdfffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffff7ffffffffffffffffffdfffff7fffffff7ffffffffffffffffffffffffff7ffffffff7dfffdffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffffefff7fffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7ffffffff7ffffffffff7fffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffffffffffffffffff7fffffffffff7ffff7ff7ffffffffffdffffffffffffffffffffffff7ffffddff7fffffffffff77ffffffffff7fffffffdff7fb7fff7fffffffffffffffffff7fffffffffdffffffffffffffffffffffdfffffffffdfffff7fffffdfffdffffffffbfff7fffffdffff7fffffffff7fffffffffff7ffff7dfff7ffffffffff37ffffdffff7ffffffffffff7fdfddfffffffff7d77ffffffddfffff7f7ffdf7ff3fffdd5bff7fffffdfffff7ff7ff7bfd73ffffffffd7f7ffffffff7777fffdfff777ff7dddff7f7ef5ddffdfd77f5dddbfff7ffdd5dfff57ffdddfb5f7f5f5f5bfd75ff67dfff7717fdf5dbfd773ff7f5f7d737d77f1fbd75bdf5d4f7df7fcfdd5db55bb775d733d7d7ff7d97c775f73754d3d73edf7f76e57135f5d7bdd65fef75d9fff57625c63ddf965f15572dfd5f75c59bd71dd45df89d7d77b6d1 1464 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH47 : gridH47.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R047
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need47 : Fin 14 → ℕ := ![34749, 11, 11, 243, 35, 1, 20736, 1, 1, 1215, 1, 77, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base47 : Fin 14 → ℕ := ![34749, 6930, 6930, 17010, 630, 1, 20736, 1, 1, 17010, 1, 6930, 2673, 90090]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels47 : Panels := ⟨1, 630, 881260, [], subDigits 0x8 16420 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x3f7dfffc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1398, 1403, 1405, 1406, 1407]), (0x2000000000000000000000000000000000000000000000000, [1399, 1400, 1402, 1403, 1404, 1406]), (0x2000000000800000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1402, 1403, 1405, 1406]), (0x3bdf7fffff7fdf7fffff5f7ff75dffffdfffdfffffff7fffd77dffffddf79000000000000000000000002000000000002000000802000000000000000000000080000000000000000000000, [1399, 1403, 1405, 1406, 1407]), (0x6fdf77fffff7fffffffffdffd7dff7ffdffddfdf7fd77d7dd77ffff7dd7fd7dd7fdf7fffd7ffffffff7ff7dfffd, [1399, 1403, 1405, 1406, 1408]), (0x820000000000000000000000000000820000000000000000000000000000000000020000000000000000000000820080000000000000000822800000800000000000000002000000000000000002, [1400, 1401, 1402, 1403, 1405]), (0x20000000000000000000000002000000000000000000000000000000000020000020000000000000000000000020000, [1400, 1401, 1403, 1404, 1405]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1400, 1402, 1403, 1404, 1405]), (0x2000020002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000, [1400, 1403, 1404, 1406, 1407]), (0x80000000000000000000000000000000020000000000080000002802802000000000000000000800000000, [1400, 1403, 1405, 1406, 1408]), (0x208000000000800000a0000080000000000000000000002082000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1401, 1402, 1403, 1404, 1406]), (0x20000000000000000000000000000000000000000000000000000000000, [1401, 1402, 1404, 1405, 1407, 1408]), (0x800000000000000000000000000, [1401, 1403, 1404, 1405, 1408]), (0x800000000000000000000000000000000000000000000000000000000000000000000800000000000000000, [1401, 1403, 1404, 1406, 1408]), (0x800000000000000000000000000000000080000000000000000000000000000000000000000000000000020000000000000000000000000000002000000000000000000000000, [1402, 1403, 1405, 1406, 1407]), (0x800000000000000000000000000000000000000000000000000, [1403, 1404, 1405, 1406, 1407]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000800000, [1403, 1404, 1406, 1407, 1408])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs47 :
    Inputs 5443200000 840 66 1080000 1631352 5 1 need47 base47 gridL47 gridH47 panels47 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows47 : panels47.ok gridL47.out gridH47.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected47 : Needed14_47 :=
  bands doneL47 doneH47 inputs47 rows47
    (xs := needed14_47) (by decide +kernel)

end SunCheck14
end

-- Raster14R048
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL48 : Grid := ⟨5, 1238, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 44, 53, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 111, 127, 134, 139, 161, 174, 179, 188, 199, 215, 223, 224, 239, 242, 255, 279, 314, 319, 335, 349, 399, 404, 431, 447, 485, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 44, 53, 55, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 127, 134, 139, 159, 174, 179, 188, 199, 209, 223, 224, 239, 255, 279, 299, 314, 319, 335, 349, 399, 447, 479, 524, 559, 575, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 959, 1007, 1023, 1049, 1079, 1119, 1151, 1199]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 55, 59, 62, 63, 69, 74, 79, 80, 83, 95, 99, 104, 111, 119, 125, 127, 134, 143, 159, 167, 174, 188, 209, 215, 223, 224, 255, 279, 287, 299, 314, 319, 323, 349, 399, 404, 447, 479, 503, 524, 539, 559, 566, 575, 639, 647, 674, 699, 719, 799, 839, 863, 895, 944, 1007, 1049, 1079, 1133]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 71, 74, 79, 83, 89, 99, 104, 107, 111, 119, 127, 134, 159, 167, 174, 188, 191, 199, 215, 223, 224, 251, 255, 269, 279, 287, 314, 319, 359, 383, 399, 419, 431, 447, 503, 511, 524, 539, 559, 575, 629, 639, 671, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 1007, 1023, 1049, 1151, 1199])], subDigits 0x6fdffffffffffffffffffdffd7dff7fffffddfff7fd77d7dd7fffff7dfffffdfffdf7fffdfffffffffffffdfffdfdf7fffff7dffffffff7dfffffd7dffdd7fffffffffffffffffffff5df7ffff77de4000000000200000000000008000000080088002002208000000000000000000008200000000000000002000003f7dffffffffffffffffffffffffffff7dffffffffffffffffffffff7ffffffdfffffdffffffffffffffffffdfff7dff7ffdfffffffffffff7dd7fffff7dfffffdf7fffffffdfffffffffffffdfffdfffffffff7dfffffffffdfffffd7ffffdf7ffff7fff7fffffffffff7df7fffff7fffffdffffffdfffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffdfffffffffffdfffffc00000000208000000000800000a0000082000020002000000000002882000022000000800000080000000002000000000020000000802080000000000020000020800000000800000000000820001 3260 0x80000000000000000000000000000000000000000000000000000000003f7dfffffdf7fffff7fdf7fffff5f7ff75fffffffffffffffff7fffd77dfffffdf7ffdffffffffffffffffffffff7dff7ffdffdffffffdfff7dd7fffff7ffffffffffdfffffdfffffffffffffffffdfdf7fffff7dfffffffffdfffffd7fffdd7fffffffffffffffffffff7df7ffff77ffff7dfffffffffffffffff7ffdf7fdfff7ffffffffffffdf75fffffdf7fffff7dffffffff5fffffffffffff7fff7f7dffffffffffffffffffffffffffff7ddffffdfffdffffffffffff7ffffffdfffffdff7fffffffffffffffdfff7dff7ffffffffdfffdf7f7dd77ffff7dd7fd7ddffffffffdfffffffff7fffdfffdfffffff108200000200020000028000228800008000800000020000a20800008800008220000020000000000800208020008008008200020208a20000208a00a08a00800000a0000000020020800080820003c0000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL48 : gridL48.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH48 : Grid := ⟨12, 1389, (3, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 26, 31, 35, 47, 53, 63, 71, 95, 107, 127, 143, 191, 215, 255, 287, 383, 431, 511, 575, 767, 863]), [(8, [0, 27, 81, 189, 405, 837]), (12, [0, 143, 286, 429, 572, 715, 1001, 1144]), (2, [0, 27, 81, 108, 189, 243, 405, 513, 837, 1053]), (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045, 1309]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045, 1177])], addDigits 0x318630ca7d4fa9f736e79c739e72ce59c3b9772ee7dcfb9e73ce718ab1d63ac758fb1f636e75cdb9c73ce79cf39c71ce3bc7b9d73ee7dcf19ff1ee7dc7f9ff3ee7dcfb9f73de7fc5b9f736e7dcf99d737c7fcff9ff3fe67cff9ff3ee6fcfb9b734e6fcf79ff37e7fcff9ff3ee7dcff9ff3fe7fcff9ff3eefdddb9f737effdffbdf77effdd7bff7de7f0df9df3de7f4ffb9fffef3dffbf77fef3dffbef7defbdff9ff3de77eff9ff5fef7ffffffff6ffdffffff7efffd5fffffffffffbdf75ef7df7fffffef7df7bf7ffeffddfbefffffffffbff5ffffffffffdfffffdffffffff7ffffff7feffdefbdf7fcffddfbdf7ffffff7ffffffffdffdffffff7f7ffffffffdffffffffffffffffffffffffdfffdf7fffffffffffffffdfff7feffddfbdf7fffffdffff77fffdf7dfffffffdffffffffffddfffff7ffffffffff7ffffffffff7fffffffbfffffffffffff7fffddfffff7ffffdffff77fffff7ffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffbffffdfffff7feffffffff5fefff7ffff5fefdd7fff7fffffdfffff7dfdfffffff7ffffffffff7ffffffffff7ffffffffff7ffffdffffffffdfdfffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffff7ffffffffffffffffffdfffff7fffffff7ffffffffffffffffffffffffff7ffffffff7dfffdffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffffefff7fffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7ffffffff7ffffffffff7fffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffffffffffffffffff7fffffffffff7ffff7ff7ffffffffffdffffffffffffffffffffffff7ffffddff7fffffffffff77ffffffffff7fffffffdff7fb7fff7fffffffffffffffffff7fffffffffdffffffffffffffffffffffdfffffffffdfffff7fffffdfffdffffffffbfff7fffffdffff7fffffffff7fffffffffff7ffff7dfff7ffffffffff37ffffdffff7ffffffffffff7fdfddfffffffff7d77ffffffddfffff7f7ffdf7ff3fffdd5bff7fffffdfffff7ff7ff7bfd73ffffffffd7f7ffffffff7777fffdfff777ff7dddff7f7ef5ddffdfd77f5dddbfff7ffdd5dfff57ffdddfb5f7f5f5f5bfd75ff67dfff7717fdf5dbfd773ff7f5f7d737d77f1fbd75bdf5d4f7df7fcfdd5db55bb775d733d7d7ff7d97c775f73754d3d73edf7f76e57135f5d7bdd65fef75d9fff57625c63ddf965f15572dfd5f75c59bd71dd45df89d7d77b6d1 1464 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH48 : gridH48.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R048
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need48 : Fin 14 → ℕ := ![34749, 11, 77, 243, 5, 1, 20736, 1, 1, 8505, 1, 11, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base48 : Fin 14 → ℕ := ![34749, 6930, 6930, 17010, 630, 1, 20736, 1, 1, 17010, 1, 6930, 2673, 90090]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels48 : Panels := ⟨1, 630, 881260, [], subDigits 0x8 16420 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x3f7dfffc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1398, 1403, 1405, 1406, 1407]), (0x2000000000000000000000000000000000000000000000000, [1399, 1400, 1402, 1403, 1404, 1406]), (0x2000000000800000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1402, 1403, 1405, 1406]), (0x3bdf7fffff7fdf7fffff5f7ff75dffffdfffdfffffff7fffd77dffffddf79000000000000000000000002000000000002000000802000000000000000000000080000000000000000000000, [1399, 1403, 1405, 1406, 1407]), (0x6fdf77fffff7fffffffffdffd7dff7ffdffddfdf7fd77d7dd77ffff7dd7fd7dd7fdf7fffd7ffffffff7ff7dfffd, [1399, 1403, 1405, 1406, 1408]), (0x820000000000000000000000000000820000000000000000000000000000000000020000000000000000000000820080000000000000000822800000800000000000000002000000000000000002, [1400, 1401, 1402, 1403, 1405]), (0x20000000000000000000000002000000000000000000000000000000000020000020000000000000000000000020000, [1400, 1401, 1403, 1404, 1405]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1400, 1402, 1403, 1404, 1405]), (0x2000020002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000, [1400, 1403, 1404, 1406, 1407]), (0x80000000000000000000000000000000020000000000080000002802802000000000000000000800000000, [1400, 1403, 1405, 1406, 1408]), (0x208000000000800000a0000080000000000000000000002082000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1401, 1402, 1403, 1404, 1406]), (0x20000000000000000000000000000000000000000000000000000000000, [1401, 1402, 1404, 1405, 1407, 1408]), (0x800000000000000000000000000, [1401, 1403, 1404, 1405, 1408]), (0x800000000000000000000000000000000000000000000000000000000000000000000800000000000000000, [1401, 1403, 1404, 1406, 1408]), (0x800000000000000000000000000000000080000000000000000000000000000000000000000000000000020000000000000000000000000000002000000000000000000000000, [1402, 1403, 1405, 1406, 1407]), (0x800000000000000000000000000000000000000000000000000, [1403, 1404, 1405, 1406, 1407]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000800000, [1403, 1404, 1406, 1407, 1408])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs48 :
    Inputs 5443200000 840 306 1080000 1631352 5 1 need48 base48 gridL48 gridH48 panels48 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows48 : panels48.ok gridL48.out gridH48.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected48 : Needed14_48 :=
  bands doneL48 doneH48 inputs48 rows48
    (xs := needed14_48) (by decide +kernel)

end SunCheck14
end

-- Raster14R050
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL50 : Grid := ⟨6, 1103, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 447, 479, 485, 503, 511, 524, 559, 566, 599, 671, 674, 944]), [(0, [0, 143, 286, 429, 572, 715, 858]), (6, [0, 1, 2, 4, 5, 9, 17, 19, 31, 125, 209, 223, 255, 323, 359, 377, 447, 503, 559, 566, 599, 639, 647, 699, 719, 767, 799, 809, 839, 863]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 451, 517, 539, 583, 605, 649, 693, 759, 869]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 24, 26, 27, 31, 34, 35, 41, 44, 47, 49, 53, 55, 62, 63, 71, 74, 79, 89, 104, 107, 111, 119, 125, 139, 143, 149, 159, 167, 174, 179, 188, 191, 209, 215, 239, 269, 279, 314, 335, 349, 383, 399, 419, 503, 559, 629, 674, 699, 839, 944, 959, 1049])], subDigits 0x1 5760 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL50 : gridL50.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH50 : Grid := ⟨8, 1548, (8, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 165, 187, 209, 220, 253, 264, 286, 297, 319, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1089, 1144, 1177, 1221, 1309, 1375]), [(0, [0, 135, 405, 810, 945]), (3, [0, 144, 216, 864, 1224]), (6, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729]), (4, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 168, 203, 273, 329, 343, 413, 518, 553, 693, 833]), (5, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 130, 135, 175, 205, 235, 265, 275, 310, 355, 415, 535, 625]), (7, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 264, 297, 319, 374, 385, 429, 451, 484, 539, 605, 649, 682, 759, 781, 814, 913, 979, 1144, 1309, 1375])], subDigits 0x6060a0e04808040f17090d088283a3c333180950104c69260b2f8f8508cded35f071353c9c2e9e8a2527b7a3b1d3f0e2fc76ba902e74cbce97d7d7dd91f5b2fa79b31b4bfed36f6797c307ed2de4f87bf5fdcd3d9fcc2fba5ff797f1b9fffaf67ef7be7efffcefefbfeff7afe5fff9fdfdfffbfdbfbf7f7fdfef67f7f7fff7edffffffffff7fffdfcfdfbffffffff9fffffffffffffffffff7bfffdffffffffffffeffffffffdffffffffffbfffffffdfffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 10108 0x1000010000000000000100200000000000000000000000000000000008000000000000000200000002000000000c00000000000000000000000000000000000000020000000000000000000000000000000000000000000020000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004008010460040080100a0164248490923264188190921242585b0bc648c718ebac75ceb15e6bcd79ab3df37f6dedbdf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH50 : gridH50.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R050
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need50 : Fin 14 → ℕ := ![143, 18711, 11, 1, 1215, 1, 1, 20736, 7, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base50 : Fin 14 → ℕ := ![143, 18711, 11, 1, 77760, 1, 1, 20736, 4032, 2880, 15552, 6336, 6336, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels50 : Panels := ⟨1, 576, 3566592, [], subDigits 0x1 18200 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [6193, 6194, 6195, 6196, 6197, 6198, 6199, 6200, 6201])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs50 :
    Inputs 5443200000 840 41 1080000 1286100 0 4 need50 base50 gridL50 gridH50 panels50 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows50 : panels50.ok gridL50.out gridH50.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected50 : Needed14_50 :=
  bands doneL50 doneH50 inputs50 rows50
    (xs := needed14_50) (by decide +kernel)

end SunCheck14
end

-- Raster14R051
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL51 : Grid := ⟨10, 1205, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 485, 503, 511, 524, 566, 599, 629, 639, 647, 674, 839, 863, 944]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 31, 39, 47, 53, 55, 59, 503, 511, 559, 566, 699, 755, 799, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 125, 127, 134, 139, 143, 149, 167, 174, 188, 191, 209, 255, 269, 279, 287, 319, 349, 377, 399, 449, 559, 599, 629, 674, 699]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 99, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 255, 269, 279, 314, 319, 323, 349, 359, 399, 404, 449, 524, 559, 566, 575, 629, 639, 671, 699, 719, 767, 799, 809, 839, 863, 895, 944, 959, 1151])], subDigits 0x1ffffd90000000000000000000000000000009b6bfebfffe7fbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffe26e000000001fffbd900016440006fb7fe26e000000000009afbfffffffffbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffff7fffffbeff7fffffffffbffff7ffff7fffffbffbffffffffb040000000004000040000000000000000004000000000008004000040000000000000000000000000000008000004100800000000040000800008000004004000000004fbfffffffffbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffff7fffffbeff6000026ffffffff7ffffffffffbffbfffffff600400000000040000400000000000000000040000000000080040000400000000000000000000000000001d91ffffffffe000426ffffffffffffffffffffffffffffff659401400018040000400000000000000000040000000000080040000400000000000000000000000000001d91ffffffffe000426fffe9bbfff904801d91fffffffffff65ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffbffffffffffffffffffbfffffffffff7ffbffffc 7876 0x1ffffd90000000000000000000000000000009b6bfebfffe7fbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffe26e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d11ffffbeff7fffffffffa89bf7f800001d91bffbffffffffb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bfebfffe7fbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffe26e00000000000000000057640007ffffe26e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d9200000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL51 : gridL51.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH51 : Grid := ⟨11, 1613, (2, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 575, 671, 767, 895, 1007]), [(9, [0, 33, 99, 132, 198, 231, 297, 429]), (11, [0, 143, 286, 429, 715, 858, 1001, 1144, 1287]), (0, [0, 33, 231, 429, 495, 627, 891, 1023, 1122, 1287]), (6, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553]), (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 605]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639])], subDigits 0x1b7050396405aef286fe4503976c08b482bddf5fffdf6bab3effff56fffffbfffff7ff77bfffffffffdfffffffff7fffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 16584 0x1000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000004000400002000100000000800000004000000020002000000000010000000000000000000000000010000000000000000080000000000000000000000000100000200000000004000000400000000000000008000000000000000000000400100000004800000000000100800000000000000000400000000400000822000401800a520060004101200822001040104000c000a082000800020200210000020a12c101815b00020007020400632000d233a2500820e61005566a10062077a68928f3d264a491e320c4e0e360a4eb4f707056e0b3366378d05933be627e507e73f7a8b79279fedbc89ffe777fde77b3a6eb375bf3f5b7b7f3ff70fafdd73bf7f753bd7bf3336edf731d3ff733efb75331ff73b3f6ff33f95ff7bbf6ebfbff7bfdfff7ff76effff7b3dffff3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH51 : gridH51.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R051
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need51 : Fin 14 → ℕ := ![143, 78848, 891, 1, 5, 27, 1, 1, 189, 5120, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base51 : Fin 14 → ℕ := ![143, 78848, 17820, 1, 540, 540, 1, 1, 3780, 5120, 1, 17820, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels51 : Panels := ⟨1, 540, 1742040, [], subDigits 0x4 20480 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x900140001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3244, 3246]), (0x40000000004000040000000000000000004000000000008004000040000000000000000000000000000000000000000000000000000000000000000000000000000000, [3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3241, 3242, 3243, 3245]), (0x6bfebfffe7fbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffe26e00000000000000000000000000000000000000000000000, [3226, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3236, 3237, 3238, 3239, 3240, 3241, 3244, 3246, 3247]), (0x8000004100800000000000000800000000004004000000004, [3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3245]), (0x1d11ffffbeff6000026fffa89bf7f800001d91bffbfffffff60, [3227, 3228, 3229, 3230, 3231, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3246]), (0x40000000000000000000000000000000001, [3227, 3228, 3229, 3230, 3231, 3233, 3234, 3235, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3246, 3248]), (0x1fffbd90000000000000000000000000000009a, [3227, 3228, 3229, 3230, 3231, 3233, 3234, 3235, 3237, 3238, 3239, 3240, 3241, 3246, 3247, 3248]), (0x40000000008000000000000000000, [3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245]), (0x1200001040000000000000000000, [3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3246]), (0x16440006fb7fe26e0000000000000, [3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3243, 3244, 3246, 3247])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs51 :
    Inputs 5443200000 840 391 1080000 1466854 0 2 need51 base51 gridL51 gridH51 panels51 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows51 : panels51.ok gridL51.out gridH51.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected51 : Needed14_51 :=
  bands doneL51 doneH51 inputs51 rows51
    (xs := needed14_51) (by decide +kernel)

end SunCheck14
end

-- Raster14R052
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL52 : Grid := ⟨6, 1329, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1119, 1133, 1151, 1199, 1214, 1259, 1279]), [(4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 55, 63, 69, 79, 95, 99, 111, 125, 127, 139, 149, 159, 174, 188, 199, 223, 239, 255, 299, 319, 349, 377, 399, 431, 447, 479, 559, 639, 699, 755, 767, 799, 809, 895, 959, 1119, 1279]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 49, 53, 55, 62, 69, 71, 74, 80, 99, 104, 107, 111, 134, 139, 161, 174, 179, 188, 199, 224, 251, 269, 279, 314, 319, 349, 377, 404, 431, 524, 539, 559, 566, 575, 629, 639, 647, 674, 719, 755, 799, 944, 1007, 1119, 1133]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 26, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 69, 71, 79, 80, 83, 104, 107, 111, 119, 125, 127, 139, 159, 161, 167, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295])], subDigits 0x1fffffffffffffffefb7ffffffdfefbfffedffffffbfffefffffeefefffffeffffffffeebfffefbfebfffeefffffffeffefffffeffeefffbeffffffffeffeffefffffffe000000000000000100000000000000000100000000000000000010000000100000000100000000000000000000000100000000000000000100000000000000100000000000000000000000004000000000004000020000004000100000110000000000000000104000100000000010000000000000000000010000000000000000000100000001ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffff 5992 0x100000000000000000000000004000000000104000020000004000100000100000000000000000004000000000000010000000000000000000000000000000000000000000000001fffffffffffffffefffffffffffefffffeffffffffffffffffffefffffffeffffffffefffffefffffffffffffffffefffffffffffefffffeffffffffffffffefffffffffffffffffffffffeff7ffffffdfefffffeffffffffffffffffffffffffffeffffffffffffffffbfffffffffffffffefffffffffffefffffeffffffffefffffffffffffe000000000000000100000000000100000100000000000000000010000000100000000110000000000000000000000100000000000110000100000000000100100000000000000000000000100000000000000000100000000000000000000000000100000000000000000000000000000000100000000000100000100000000000000000000001fffffffffffffffffffffffffffefbffffffffffffffffffffffeffffffffffffffffeefffffffffffffeffffffffffffffffffffeeffffffffffffffffeffefffffffe000000000000000100800000020004000100000000000000000010000000100000000100000104000000000000000100000000000000000100000000100000100000001fffffffffffffffffffffffffffffbffffffffffffffffffffffefeffffffffffffffefbfffefffffffffffffffffffffffffffffffffffeffffffffffffffefffffffffffffffffffffffefb7ffffffdfefffffedffffffbfffefffffeffffffffefffffffffeffffffbfebfffeefffffffeffefffffeffeefffbeffffffffeffeffffffffffffffffffffffffffffb7ffffffdfefbffffdffffffbfffefffffeffefffffefffffffffebfffefbfebffffefffffffeffefffffeffeffffbfffffffffeffeffffffffffffffffffffffffffeffffffffffffffffff0000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL52 : gridL52.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH52 : Grid := ⟨12, 1582, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375]), [(4, [0, 35, 105, 245, 525, 1085]), (12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (9, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 625, 715, 835, 955]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119])], addDigits 0x358af26abeac6c174f703439a6951abc51522f5ae06ff72f74b5f314ba3b25c4d93dbafa6e9e5c6d575d6f39faaee7deb5d2d1af3ec9ebe3bf64b74bfd3a7b31e4dd3dbbdaae8ed77ff55d5bb7cba6aedffdd3f3cfdee97fb69f75f7eb9bbafbf9bfdd3dfefaeebfdf7bb74d6fbffba7b7dfedd3dfff76ebeff7bf65f7eb5fba7bf1eddd769effeebfdf6fff4f7fbffba7ffdffdd7dbeffeebffffff75fffffffadb7dbfdd7ffeffee9eff7ff74ffffefba7fe5ffdd7dfeffeebfffffff4fffbffbafffdfffd7ffefffebefffff75f7ffffbafffdffcd7dfefffebeff7fff5fffbfffafffffffd7ffeffeebffffff74f7fbffbafffffffd7ffffffebfdf7fff5fffbfffa7ffdfffdbfffffeeffdffff75ffffffbbffffffdd7ffffffe9fff7fff5fffb7ffaffffffdd7fbefffebfffffff7fffffffbffffffdd7ffffffebfffffff5ffffffbbfffffffd7dfffffeffffffff5fffbfffafffffffd7ffffffebfffffff7fffffffbfffffffdffbffffeffffffff5fffffffafffffffd7fffffeeffffffff7fffffffaffffffddfffffffebfffffff5fffffffafffffffdfffffffeffffffff5fffffffafffffffd7ffffffebfffffff7fffffffafffffffdfffffffeffffffff7fffffffbfffffffd7ffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffd7ffffffeffffffff5fffffffbfffffffdfffffffeffffffff5fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff5fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffafffffffdfffffffeffffffff7fffffffbfffffffd7ffffffeffffffff7fffffffbfffffffdfffffffebfffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff5fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbffffffddfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffaffffbffdfffffffefffffff77fffffffbfffffffd7ffffffeffffffff7fffffffafffffffdfffffffebfffffff7fffffffbfffffffdfffffffeffffffff7fffffffafffffffdfffffffeffffffff7ffffffbafffffffdfffffffeffffffff7fffffffafffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffafffffffdfffffffebfffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdffffffeeffffffff7fffffffbfffffffdfffffffebfffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffefffff7ff7fffffffafffffffdfffffffeffffffff7fefffffbfffffffdfffffffefffff7ff7fffffffbffffbffdfffffffeffffffff7fffffffbffffbffdfffffffeffffffff7ffff7ffbfffffffdfffffffeffffffff7ffffffbbfffffffdfffffffeffffffff7fefffffbfffffffdfffffffefffffff77fffffffbfffffffdfffffffeffffefff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdbffffffefffbefff7fefffffbbffffffdffbffffeffefffff7fffffffbfffffffdfffffffefffffff77fffffffbfffffffdffbffbeeffffffff7fffffffbfffffffdffbfdffeffffffff7ffffffbbfffffff9ffffdffeffffffb77fffffffbfffffffdfffffffeffffffff7fefffffbffffdfddfffffffeffffffff7fffffffbdfffffddfffffffeffffffff7fffffffbfffffffdffffffeefffffff77ffffefbbffff9ffdffffffeeffffffff7fefffffbffffbffdfffffffeffffe7f77fffffffaffffbffdffbb7feeffffffff5fffffffafffffefdffbfebfeffffffff5feefffbbfffffffdefbffffeffcfffff5ffffffbbfffff7fdfffffffefffffff77fffdfffbffffbfddffbcefeebfff6fff7ffcffbbbffff9ffd7ffffffefbffffff5fdfb7ffafffff7fd7fbefdeefffffff77ffefefbbff77bfddfffeffeebfefffff5fefdefbafffffffd7fde77febffbf7b77fef7efbafffffffd7fbcfbfebfffbfff7ffefefbafffeffdd77fefbc6bffffff77ffffefbafdbdafddffff77febffbef775ff5fffaaffffaffd7fb6fffe9effeff75f6fb6fbaffeddfd9fdbfdfeebfeff4f74f3ffb6bafbfdffdd3f8de7bebf7f6fb75bee3ffb2fefeefdd7fbef96ebeceebf35fbf9ffbaff2fffcd3fdc5beebeffe6f35fefbafba7de8f7c97db7e8eedf4b3be3492a1e78abeadcbcd4ff8b86eabd937f15f7fb372aedbfff4d79bcdbee9adbebc24de7bafaa2329bbdd6dbae8ee9eefe7d6492e96a2a4be9c249761e93eeaeff7d974fef55fba6ce53bdd6c80dea41fda7bd15f6232aaa3cecbf8936b4d8ae9fc953574d0f0e6086967904 2212 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH52 : gridH52.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R052
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need52 : Fin 14 → ℕ := ![3575, 11, 891, 1, 1024, 4725, 1, 1, 27, 1, 25, 891, 78848, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base52 : Fin 14 → ℕ := ![3575, 5940, 17820, 1, 1024, 18900, 1, 1, 540, 1, 2700, 17820, 78848, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels52 : Panels := ⟨1, 540, 858267, [], subDigits 0x4 18984 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1597, 1598, 1599, 1600, 1602]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1594, 1595, 1597, 1598, 1600]), (0x8000000000000000000000000000000000000000000000000000080000000000, [1590, 1591, 1593, 1594, 1595, 1599, 1600]), (0x80000000000000000000000000000, [1590, 1591, 1593, 1594, 1597, 1598, 1599, 1600]), (0xa000000000000000080000080000002000000000000000000000000, [1590, 1591, 1593, 1595, 1596, 1599, 1600]), (0x2000000000000000010000002000080000080000000000000000000000000000000008000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1595, 1596, 1600, 1601]), (0x400000010000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000080000000000000, [1590, 1591, 1595, 1596, 1597, 1599, 1600]), (0x80000000000000000000000000000000080000000000000000000000000000000000000000, [1590, 1591, 1597, 1598, 1599, 1600, 1602]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1593, 1595, 1596, 1599, 1600]), (0x2000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1593, 1595, 1596, 1600, 1601]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1594, 1595, 1596, 1600, 1601]), (0x80000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1595, 1596, 1598, 1599, 1600, 1601]), (0x80000000000000000000000, [1591, 1592, 1597, 1598, 1599, 1600, 1602]), (0x80000000000000000000000000000000000000000000000000, [1591, 1593, 1594, 1595, 1596, 1599, 1600]), (0x8000000000000000000000000000, [1591, 1593, 1594, 1595, 1599, 1600, 1601]), (0x8000000000000000080000000000000000000000000000000000000000000000000000000080000000, [1592, 1594, 1595, 1598, 1599, 1601, 1602]), (0xffffffffffffffff7dbffffffeff7dffff6ffffffdffff7fffff77f7fffff7ffffffff75ffff7dff5ffff77fffffff7ff7fffff7ff77ffdf7ffffffff7ff7ff7fffffff, [1593, 1595, 1596, 1599, 1600, 1603])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs52 :
    Inputs 5443200000 840 100 1080000 2317577 3 1 need52 base52 gridL52 gridH52 panels52 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows52 : panels52.ok gridL52.out gridH52.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected52 : Needed14_52 :=
  bands doneL52 doneH52 inputs52 rows52
    (xs := needed14_52) (by decide +kernel)

end SunCheck14
end

-- Raster14R056
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL56 : Grid := ⟨13, 1455, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 19, 20, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 199, 239, 251, 279, 287, 299, 314, 319, 335, 349, 359, 419, 479, 503, 511, 524, 539, 647]), [(0, [0, 143, 286, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 429, 484, 583, 605, 913]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 49, 53, 55, 63, 79, 99, 127]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 47, 55, 59, 62, 63, 71, 80, 83, 89, 95, 104, 111, 119, 125, 134, 188])], subDigits 0x3c70c1d7dfffffffffffffffbfffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffdffff7f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffdffff7f7f0000000c0000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000010000200008080ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc38f3e2820000000000000004000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100002000080000000000c0000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000010000200008080000080000800000000088400081048800000010088088010248e0020001020128288208b0000338c860095360020648a0a6c996da007ffd45a2bfffffeffffdf003403ffffffffffffffffffffffffffffffffffffffffc38f3e282000000000000000400000440000000002000000000000000000000000000000000000000010000200008080fffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffdffff7f7f0000000c00000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000800000800c0800000000088400081048800000010088088010248e0020001020128288208b0000338c860095360020648a0a6c996da007ffd45a2bfffffeffffdf003403f0000000000000000000000000000000000000003c70c1d7dfffffffffffffffbfffffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc38f3e282000000000000000400000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000200008000fffffff3fffffffffffffffffffffffffffffffcb8fbe292248e002000102016828824cb0000338ca60095360020648a0a6c996da007ffd45a2bffffffffffff003c0c 5404 0x20000000000000000000000000000000000000000100002000080800000800c0800000000088400081048800000010088088010248e0020001020128288208b0000338c860095360020648a0a6c996da007ffd45a2bffffffffffff003c03ffffffff40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL56 : gridL56.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH56 : Grid := ⟨7, 1542, (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 319, 447, 559, 639, 895, 1119, 1279]), [(6, [0, 128, 256, 384, 896, 1280]), (0, [0, 55, 110, 165, 275, 330, 385, 605, 935, 1100, 1265, 1485]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1287]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 497]), (5, [0, 5, 10, 15, 25, 30, 35, 55, 65, 75, 100, 115, 135, 155, 205, 235, 275, 315, 415, 475, 555, 835]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447])], subDigits 0x1488881042a812808060000a000898020840400280221000008020044889c08080440aa3c58806208a98f6a6083b3628c802e40a1208b8862384a8c0048ccae0b1d690a1c1bc32a858a31ad836fbc28ab7b1b804e9abebbfaf9a8d293932a2ddab3a8e0aead5e58f8fb66f8833e56ff99efff9d4fbaeafb9f5fffee1faefe3fd7f57a89b6b8bfbddfdbe77bbfdbfcebd9f9fb7bdff9efdfefbf3ebffbfde7ffffffbf9fffbfeffffdffbfdffffcfbbffdbffffbfbffbfffbffffffffffbffffffffffffffdfbffffffffffffffeffffffffffc 8644 0x80000008000000000000200000080000100a12080022222022a0a0aa89008ab82910ca223882f2904a2aa82c088e0248860a0a0a02a222a200002a29aa2020a20383cea1f8bdfffffeffab63d5eceaad1fcaa78a209a08881a1acda2fafd7eb307f8e8b88e0f479ff000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH56 : gridH56.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R056
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need56 : Fin 14 → ℕ := ![143, 275, 891, 1, 7, 27, 25, 256, 27, 1, 1, 155925, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base56 : Fin 14 → ℕ := ![143, 29700, 17820, 1, 3780, 540, 2700, 34560, 540, 1, 1, 155925, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels56 : Panels := ⟨1, 540, 832680, [], subDigits 0x1 11904 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1542, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1555, 1557, 1558, 1560, 1562, 1566, 1568, 1569, 1571, 1573, 1574, 1575]), (0xffff7ff3f7fffffffff77bfff7efb77ffffffefc30f36282000000000000000400000440000000000000000000000000000000000000000000000000000000000000000, [1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1555, 1559, 1560, 1566, 1567, 1568, 1570, 1571, 1572, 1573, 1574, 1575]), (0x347041d6ddb71ffdfffefdfe97d77db34ffffcc7359ff6ac9ffdf9b75f59366925ff8002ba5d4000000000000ffc3f40, [1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1556, 1559, 1567, 1568, 1570, 1571, 1572, 1573, 1574, 1575, 1576]), (0x2000000000000000000000000000000000000000000000000000080, [1543, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1556, 1558, 1560, 1562, 1567, 1568, 1569, 1571, 1573, 1574, 1575, 1576]), (0x80000800000000088400081048800000010008008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1555, 1557, 1559, 1560, 1561, 1566, 1567, 1568, 1570, 1571, 1572, 1573, 1574, 1575]), (0x80080010248e0020001020128288208b0000338c860095360020648a0a6c996da007ffd45a2bfffffeffffdf003403f, [1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1556, 1557, 1559, 1561, 1567, 1568, 1570, 1571, 1572, 1573, 1574, 1575, 1576]), (0x10000200008000, [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1556, 1560, 1562, 1563, 1567, 1568, 1569, 1571, 1573, 1574, 1575, 1576])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs56 :
    Inputs 5443200000 840 409 1080000 2062788 0 1 need56 base56 gridL56 gridH56 panels56 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows56 : panels56.ok gridL56.out gridH56.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected56 : Needed14_56 :=
  bands doneL56 doneH56 inputs56 rows56
    (xs := needed14_56) (by decide +kernel)

end SunCheck14
end

-- Raster14R057
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL57 : Grid := ⟨10, 1148, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 47, 49, 53, 55, 59, 62, 63, 74, 79, 80, 89, 95, 99, 107, 111, 119, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 287, 299, 335, 349, 377, 399, 419, 447, 449, 479, 503, 524, 566, 639, 674, 699, 755, 809, 863, 944]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 3, 4, 5, 8, 19, 31, 62, 69, 223, 314, 349, 419, 447, 503, 524, 539, 559, 629, 639, 674, 699, 719, 755, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 29, 31, 34, 35, 39, 44, 49, 53, 55, 62, 63, 69, 74, 80, 83, 89, 95, 99, 104, 107, 125, 134, 143, 159, 174, 179, 188, 199, 224, 242, 251, 314, 323, 377, 399, 404, 524, 566, 674]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 47, 53, 55, 63, 69, 71, 79, 80, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 223, 239, 242, 251, 255, 269, 287, 314, 319, 323, 335, 377, 383, 404, 419, 431, 447, 479, 511, 539, 559, 575, 647, 671, 863, 944, 1007, 1079])], subDigits 0x17dfffffffef8011fffff00080000400010000000000000000000000000400000000010100400000400400000414000000010d004000000000000000000000000000004000000000000000000000000000000000000000011011fffffffbeffeffbffffbffffebeffbfffffbffbfffffbebfffffffef2ffbfffffffffefbfffffffffefffffffbe82000000000080000000fff7ffffbfffeffefffaaeaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001177ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8712 0x17dfffffffef8011fffff00080000400010000000000000000000000000400000000010100400000400400000414000000010d00400000000000000000000000000000417dfffffffef8011fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff7ffffbfffeffefffbbebbfffffffbeffeffbffffbffffebeffbfffffbffbfffffbebfffffffef2ffbfffffffffefbfffffffffefffffffbe820000000117fffff000fff7ffffbfffeffefffaaeaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001177ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011155ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee880001000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL57 : gridL57.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH57 : Grid := ⟨12, 1446, (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119]), [(11, [0, 55, 110, 165, 275, 330, 385]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495]), (12, [0, 143, 286, 429, 572, 858, 1001, 1144, 1287]), (8, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 441, 665]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 559]), (0, [0, 11, 22, 33, 44, 66, 77, 143, 154, 165, 187, 209, 220, 253, 341, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221])], subDigits 0x200189808a800860aabf275e938a7c7bec9add1f9be3d2f9f5ee951b501f9e3fff5cffeffdfdff7fff9fcff7effdf7f7bfffffdfdfffffb5fbfdffffffffffffdffffffffffffffffffffffffffffff 16396 0x20000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000020000000000000004000000000000000000000000000000000000000000000000000000000000000000020000000040000000001004000000000000000000000000000000000000000000000000000000000000000800000000000008022400001000020000000000000000110020000002082210100c00000000002000000000080008800004000000120800400000000000000000040000000008100300040004800008844100000000000000008320480010401400000000084230000004000000000100518004405081224400020040004840040040104400804980004000025000200004860510000420038050164820824140110204340080ec4140041008165921100169069220d0100903048c14460431b234440d1430ee86b1471c1297049f5d441404468c2f47c4705611089418514040810cb00b945b2508e4429e2f1ec89057c4a793b1ca4491107a0f02c10499b13643912758095d820860e3c3015f1c1ec44931261f057179a1995bbc555fcd10d853c7770d1d994c65fbe486d96ff43b5ef7c3cb7b989223d8193cc7dc9bb0e762d7b61ad55a72cb7576f7cff46ad89954359712c4097c6078c3f7fd837d15ea3ea952c058e748e5a3dc59290290e2563ff0151655f38bfdc70b2915d8d64fd73b2d5f69b0ffed97d7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH57 : gridH57.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R057
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need57 : Fin 14 → ℕ := ![143, 11, 155925, 1, 1, 27, 1, 6400, 27, 7, 1, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base57 : Fin 14 → ℕ := ![143, 5940, 155925, 1, 1, 540, 1, 6400, 540, 3780, 1, 17820, 29700, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels57 : Panels := ⟨1, 540, 780840, [], subDigits 0x8 18488 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462]), (0x800004000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1446, 1447, 1448, 1449, 1450, 1451, 1452, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1466]), (0xfff7ffffbfffeffefffaaeaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001077ee00000, [1446, 1447, 1448, 1449, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1464]), (0x10011ff000, [1446, 1447, 1448, 1449, 1452, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1464, 1467]), (0x144000000041001000000040000040000000000000000000000000000000000000000000104000000000100000000000000000000000000000, [1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462]), (0x400000000010100400000400400000414000000010d004000000000000000000000000000004000000000000000000000, [1447, 1448, 1449, 1450, 1451, 1452, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1466]), (0x17cfffffffee800000fff, [1447, 1448, 1449, 1450, 1451, 1452, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1467]), (0x1000000000000000000, [1447, 1448, 1449, 1450, 1451, 1452, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1463, 1467]), (0x11011fffffffbeffeffbffffbffffebeffbfffffbffbfffffbebfffffffef2ffbfffffffffefbfffffffffefffffffbe82000000000080000000, [1447, 1448, 1449, 1450, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1465])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs57 :
    Inputs 5443200000 840 313 1080000 1959933 0 1 need57 base57 gridL57 gridH57 panels57 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows57 : panels57.ok gridL57.out gridH57.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected57 : Needed14_57 :=
  bands doneL57 doneH57 inputs57 rows57
    (xs := needed14_57) (by decide +kernel)

end SunCheck14
end

-- Raster14R058
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL58 : Grid := ⟨12, 1251, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 16, 18, 19, 22, 23, 25, 26, 28, 30, 33, 34, 38, 40, 46, 48, 52, 58, 61, 62, 68, 70, 73, 78, 79, 82, 88, 94, 103, 106, 110, 118, 124, 126, 133, 138, 148, 158, 160, 166, 173, 178, 187, 190, 198, 214, 222, 223, 238, 250, 254, 268, 278, 286, 298, 313, 322, 334, 348, 358, 376, 382, 398, 403, 418, 430, 446, 448, 478, 502, 523, 558, 565, 574, 598, 628, 646, 673, 943, 958]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 319, 341, 374, 385, 451, 484, 583, 605, 649, 693]), (0, [0, 11, 22, 33, 55, 66, 77, 99, 143, 154, 220, 286, 297, 319, 341, 374, 385, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 16, 18, 19, 22, 23, 25, 26, 28, 30, 33, 34, 38, 40, 46, 48, 52, 58, 61, 62, 68, 70, 73, 78, 79, 82, 88, 94, 103, 106, 110, 118, 124, 126, 133, 138, 148, 158, 160, 166, 173, 178, 187, 190, 198, 214, 222, 223, 238, 250, 254, 268, 278, 286, 298, 313, 322, 334, 358, 376, 382, 398, 403, 446, 448, 478, 628])], addDigits 0x33800000000000630440000000008d19c32800000080218630c4000228660ce19c130670ce0843180304a1983386704a09c330270c61803086304c001002024008010020040080100202400801002004008000020040480500206000001002004008000020040080100a00404805002000008050020040080101a030048000000000000000000000000000000020000000000000000000000000000000020000000000000000000000000000000000040000000000000000000000000000020040000500a0100280500a0040280500a0040080000a01402805002004028050000040080100801400801002004008010020040080100200400801002000008010020000080001102204c0081102200409811002054088130220040080102204c088130000480980103204c0881302604c098010b20040981b0220442080903600c0d813002144098590b40600cc1803006c0c01b0320640d8180330680c03a1301640c81a0320661dc3b0340724c8181721640c89b0300f80c81f03a0605c03803e0740cc9f0360685cc1907d2020140000500a01400801000014008010020140080510200402805002014000410820144290510a010028800020040280000a4144284500a0000288000a004c284000a3fcff9ff1fe7fcff9f33fe7fcff9fe3ee7fcff9ff3fe7ecff9f33fe3fcbf9ff3be77cfe9ff3fe7fcff9ff3fe7fcfe97f3fe7f4ff9ff3be7f4be9ff3fa7fcff8ff2be7f4e600d0182340680c01a0300600c0182300600c0180140680c01a0304604c0082500e00c01a1300280c0180300600409a0300604c0080500604c0180300600c18a3704201517a1f41e8fc1f82f02e8fc0fa3f45e01d0381f43e8ec0e80f01e03d1ba0f00a0350381b00e80c1aa1f4768fc03a2742e8bd1ba3305a85d1b81f4268dd0fa2300a81d08e41c031c600e41c8301720e4180392602c45c8310520e0180300724c058028b520c45c2390602a45c4300730e4548b81630c01c8a90502e45cc305732e4188297636a5503306602c198330660c4198330660cc188030660ce198320620c419833067046188331460c419c310220cc088319620c40a8b10670c6188b112208c4883107708408ca39ce39c7d8e71ce39c738f71ce39c718e71fe39c738e71cf39c7b8e31ea39c79ce79ce3bc7b8e71ef3dc7b8f71ce394738f71ea39c73ce71ca3dc7f8f71ee38474cf31df2fe5fcb397f2fe5fcbf97f2fe5fcaf97f2ee5fcbf97f2fe5fcbf97f2fe5fca797f2fe4fcbf97f2fe5bcbf96f2fe4fcbf90f27e5fcbf97f27e4bcbf92f2fe5fcbf96f27e30c618cf18630c618c018632c618d3184318618c3386300600c118630c739de394308738c1180700640c0190300f18c21f4384601c0380384740c41d0308619c7194790ee0dc1b03706e0dc1ba3706e0dc1a83704e0dc1b83706e89d1ba3706e0ce1b03706e0cc1ba3746e8d91ba3647e84c1b8360668dd1ba174668c91ba3246e0dc0b8360268011022044088110220440881102204408a11022044088104220440881100200408811002044088100220440881182204408811022046088110220040881102300408c01da6b4de9bd35a6b4dc82d3586f4d79b905a2b4de9ad2522a41c92d37a2e4d58280722b4948390521a41e8290520341487f07a0a41480905a0b41c82d0520e40483901a 5220 0x1001000000000000000140080000400001001000008000000000000200000400400000000008000000040040000308e11c218c708e11c4184708e31c2380728e11c638c610640c0184308a31c0280710e0180180200600c21003006014438050020080188310200c4100300e20802807004620c4102210620c010830060080182210600c4108110620c010031440480082100420c4181210200c010030062044980200404c4088110604c010030060085883204220009012004048090100040482901200004009012024048000000040080903200414809012014008000020040080181202000801002004008010020040080900300400c01cff9ff31e7fcff9ff3fe7fcdf9ff2de7fcef9ff3fc7ecfe9ff3fe7bcfb9de2186f4ff8db3ee7e8fe9bf3f66fcff0f73fe0bc7b9fa3f87fc7b8bf3b62fcff9e238a6b86c1002004a000100200000801000005008011020000000000200400841040004808000032040080100240400900003080009018020040000084340040d01000104509019000000004000000040c0000020040081000000000000010004080000000060000000000000000000000000000000000080000000000000002000000000000000080000000200401401006010009000040100000120441401801002010010050000000050000240401005204410020000064040010000041c83825200008021002080040100220240880a0a2120100210140401b0480200ec088220a42000502b0060882c05b1742dc2982804612c5000a0900401981101414424000142028000320900400105104014800000000000000000002e000000000000500a3000000000181506d00000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL58 : gridL58.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH58 : Grid := ⟨9, 1592, (2, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 62, 63, 83, 111, 125, 143, 167, 191, 223, 251, 255, 383, 447, 575, 671, 895, 1007, 1151]), [(1, [0, 7, 14, 21, 28, 203, 217, 245, 273]), (0, [0, 33, 99, 132, 231, 429, 495, 627, 1023, 1122, 1287]), (9, [0, 33, 99, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (8, [0, 7, 14, 21, 28, 105, 161, 203, 217, 245, 273, 308, 329, 413, 441]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 159, 223]), (7, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 41, 47, 55, 62, 71, 83, 127, 191])], subDigits 0xc0006400b687e9bbb1ff7fffdffdf5fffffffffffffffffffe 13788 0x40184088298a8aabbbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH58 : gridH58.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R058
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need58 : Fin 14 → ℕ := ![146432, 11, 891, 7, 5, 27, 1, 1, 27648, 5, 7, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base58 : Fin 14 → ℕ := ![146432, 11, 17820, 3780, 540, 540, 2, 2, 27648, 540, 3780, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels58 : Panels := ⟨1, 540, 1720624, [], subDigits 0x8 17176 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1001000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3188, 3191, 3198, 3200, 3201, 3206, 3213]), (0x4000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3189, 3194, 3196, 3199, 3201, 3208]), (0x8000000000000100000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3189, 3196, 3198, 3199, 3200, 3205, 3208]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3190, 3196, 3199, 3201, 3208, 3209]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3190, 3197, 3199, 3201, 3208, 3209]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3191, 3194, 3200, 3201, 3204, 3206, 3213]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3191, 3196, 3198, 3200, 3201, 3207, 3208, 3209]), (0x20000000000000400800000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3191, 3197, 3202, 3203, 3204, 3206, 3212]), (0x2000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3191, 3198, 3200, 3201, 3205, 3206, 3213]), (0x200000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3193, 3194, 3197, 3199, 3200, 3205, 3206, 3208]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3195, 3201, 3203, 3206, 3208, 3213]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3188, 3199, 3200, 3202, 3208, 3210, 3212]), (0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3189, 3192, 3198, 3199, 3200, 3202, 3208]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000, [3187, 3190, 3193, 3199, 3200, 3202, 3205, 3212]), (0x10000000000000000000001000004000000000000000, [3187, 3190, 3196, 3199, 3201, 3202, 3208, 3209]), (0x1002000000010000000080000200000000002000008000000040080000200400001000000000000000000000000000400000002000000000000040000000, [3187, 3190, 3196, 3199, 3201, 3206, 3208, 3209]), (0x8000000000000100000000000000004008000000000000000000000001000004008000000000000000000000001000000000000000000000000000000000000000000, [3187, 3191, 3192, 3194, 3199, 3200, 3201, 3206]), (0x80000200000000000004008000020000080000200000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3191, 3194, 3196, 3198, 3200, 3201, 3206]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3191, 3194, 3199, 3200, 3201, 3206, 3207]), (0x20000000000000400001000000008000020040000100200400800000000008010000040080000200000001000004000000000000080000200000001000000008000, [3187, 3191, 3197, 3200, 3202, 3209, 3210]), (0x80000200000000000000008000000000000000000400000000004000000000000080000000000000000000000000000000000000000000000000000000000000000, [3187, 3191, 3198, 3200, 3201, 3206, 3210]), (0x1000000000000060000000000000000900200000008020040080000020240000801004008800010000040000020200000001000000010000040000, [3187, 3191, 3198, 3200, 3201, 3206, 3213]), (0x10000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3192, 3198, 3199, 3200, 3202, 3207, 3208, 3209]), (0x4000000000000000000000000000000000000, [3187, 3194, 3199, 3200, 3201, 3206, 3211, 3212]), (0x801000000000000000040000000000000800000000000000020040000000200000001000000008000000000000100200000000000000008000000040000100000, [3187, 3196, 3198, 3199, 3200, 3205, 3206, 3208]), (0x10000000000000000000000000010000000040000000000000000000000000000000000000, [3187, 3196, 3198, 3199, 3201, 3206, 3208]), (0x2000000000000000000100200000000000004000000000000000000000000001000000000000000000000000000000, [3187, 3196, 3198, 3199, 3202, 3204, 3206, 3208]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3188, 3189, 3197, 3199, 3201, 3203, 3208, 3209]), (0x20040000100200000800000000000010000040080100200000001000000000000020040000100000000000002004000000000040080100000000000000004000000020, [3188, 3191, 3193, 3196, 3198, 3200, 3202, 3207]), (0x1000000000010000000000100000000000000004000000000000000000000000000002000000000000000000000000000000000000000000000000000, [3188, 3191, 3194, 3196, 3198, 3200, 3201, 3206, 3207]), (0x100000000000002004000000000000000000000000000000004000000020040000000000400001000000008000020000000100200000000002004, [3188, 3191, 3194, 3200, 3201, 3203, 3206, 3213]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000, [3188, 3191, 3195, 3200, 3201, 3203, 3206, 3213]), (0x100000400000000004000000000000000100000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000, [3188, 3191, 3198, 3200, 3201, 3203, 3206, 3210]), (0x40000000000000000000000000000000000000000000400000000004000000000000080100000000800000000000010020000, [3188, 3191, 3198, 3200, 3201, 3203, 3206, 3213]), (0x400001000000000000000000000100200400000002000008000000000000, [3188, 3191, 3198, 3200, 3201, 3206, 3207, 3213]), (0x4000000000000000000000000000000000, [3188, 3193, 3199, 3200, 3205, 3206, 3207, 3212]), (0x2000000000000000000000000000, [3188, 3197, 3199, 3202, 3204, 3206, 3208, 3209]), (0x400000000004008000000000000000000400000000004000000000000000000000000000000000008000000000000000200000000000000008000000, [3189, 3191, 3196, 3198, 3200, 3202, 3207, 3208]), (0x400400000000000000000000000000000000000800000000000000000040000000000000001000000, [3190, 3193, 3199, 3200, 3203, 3205, 3212]), (0x100000000000000000000000000000080000000000800000000000000000000080, [3190, 3196, 3199, 3201, 3202, 3207, 3208, 3209]), (0x80000000000000000000010000000000000000000000000000000008000000000000000000400001000000000010000000000000000400001000000000010000, [3190, 3196, 3199, 3201, 3203, 3208, 3209]), (0x100200400000000000008000000040000100000000000000000000010000000000000000000800002004008000020000080100200000000000000008010000000080100, [3190, 3196, 3199, 3201, 3204, 3206, 3208, 3209]), (0x20000000000000000000000000000000000000000000000400000000004000010, [3190, 3199, 3200, 3201, 3203, 3208, 3209]), (0x10000040080000000400801000000000010020040000000000000800000000000010000000000000000000000002000000000000000000000000000800000000000, [3191, 3192, 3194, 3199, 3200, 3201, 3204, 3206]), (0x1002004008010000040080100200000001002004008000000040080100200000001002004008000020040080100200000801002000008010020040080100200000800, [3191, 3192, 3197, 3202, 3203, 3204, 3206, 3212]), (0x400801002004008010020040080100200400801000004008010020040080000000400801002000008010020040000100200400800000004008010020040080000200000, [3191, 3193, 3196, 3198, 3203, 3204, 3205, 3206]), (0x100000400800000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3191, 3194, 3196, 3198, 3200, 3201, 3205, 3206, 3207]), (0x4008010020040080000200400801000000008010020000000100200000800000000008000000000000000000000000000000000000000000000000000000000000000, [3191, 3194, 3196, 3199, 3200, 3201, 3204, 3206]), (0x2004008010020040000100200400800002004008000020000000100200400000002000000000000000000000000000000000000000000000000000000000000000000, [3191, 3194, 3196, 3200, 3201, 3202, 3204, 3206]), (0x800000000000010000000000000400800800000000008030000000080000200c01003002004008010020000180100200c0000100600000801000, [3191, 3194, 3200, 3201, 3204, 3206, 3213]), (0x2000000000000000000000000000000000000, [3191, 3195, 3200, 3201, 3202, 3204, 3206, 3213]), (0x400000000000000000000000000000000000000, [3191, 3196, 3197, 3202, 3203, 3204, 3206, 3212]), (0x1000000000000000000000000000000800002000000000000000080000200000800000000000000020000000000000000800002000000000000, [3191, 3196, 3198, 3200, 3201, 3202, 3207, 3208, 3209]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3191, 3196, 3198, 3201, 3203, 3206, 3208]), (0x10000000080100200000800002004000000000000080000000000001000000000000000000000100000400800002000008010020040000100000000800002000000000, [3191, 3197, 3200, 3202, 3204, 3209, 3210]), (0x40000000000000800002000000000000000080000200000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3191, 3198, 3200, 3201, 3203, 3206, 3208, 3210]), (0x20040000000000000000002000008000000000000000000400000002004008000000040, [3191, 3198, 3200, 3201, 3203, 3206, 3208, 3213]), (0x200000000000000000000000000080000000000000000000000000000000080100200400000000000008010000040080100200400000000000008, [3191, 3198, 3200, 3201, 3204, 3206, 3213]), (0x2000000000000000000000200000800000000000000020000000000000000000000000000000020000000, [3191, 3198, 3200, 3201, 3205, 3206, 3207, 3213]), (0x10000000000000000000000000000000000000000000000000000000000000, [3192, 3193, 3194, 3199, 3200, 3201, 3205, 3206, 3207]), (0x400800000000000000000000000000000000000000004000000000000000000000400001, [3192, 3195, 3197, 3201, 3202, 3203, 3205, 3207]), (0x80000000000000000000000000000000000100000400, [3192, 3197, 3199, 3202, 3204, 3206, 3208, 3209]), (0x2000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000002004000, [3193, 3194, 3199, 3200, 3203, 3205, 3206, 3211, 3212]), (0x800000000, [3193, 3194, 3199, 3200, 3205, 3206, 3207, 3212]), (0x200400000002004000010020000080000000400001002000000010000000080100000400800002004000010020040080000000400801002004000010020000080000200, [3193, 3198, 3199, 3200, 3203, 3205, 3206, 3208]), (0x800000000000000020000000000000400800000000000000020000000100000000000000000000000000040000000000000801000004000000020000000000, [3194, 3196, 3199, 3201, 3204, 3206, 3208]), (0x10000000000000000000000000000000000000000000000000000000, [3195, 3196, 3201, 3202, 3203, 3206, 3208]), (0x10000000000000000000000000004000010000000080000000000000000004000000000000080000000400000002, [3195, 3200, 3201, 3202, 3206, 3207, 3208]), (0x20000000000000000000000000000000000000, [3196, 3198, 3199, 3201, 3203, 3206, 3208])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs58 :
    Inputs 5443200000 840 256 1080000 513719 1 2 need58 base58 gridL58 gridH58 panels58 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows58 : panels58.ok gridL58.out gridH58.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected58 : Needed14_58 :=
  bands doneL58 doneH58 inputs58 rows58
    (xs := needed14_58) (by decide +kernel)

end SunCheck14
end

-- Raster14R059
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL59 : Grid := ⟨10, 1272, (0, [0, 5, 6, 10, 14, 18, 22, 23, 25, 26, 33, 38, 43, 48, 54, 61, 62, 70, 78, 79, 82, 88, 103, 110, 118, 124, 126, 138, 142, 158, 160, 173, 187, 190, 198, 222, 241, 254, 268, 286, 298, 313, 348, 376, 382, 398, 403, 418, 430, 446, 448, 484, 502, 510, 523, 538, 558, 565, 574, 598, 628, 638, 646, 670, 673, 698, 718, 754, 766, 798, 808, 838, 862, 894, 898, 943, 958, 970, 1006, 1048, 1078, 1118, 1132, 1150, 1198, 1213, 1258]), [(10, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (7, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 19, 20, 26, 27, 31, 34, 39, 41, 44, 47, 53, 79, 89, 104, 134, 149, 159, 174, 242, 255]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 63, 69, 71, 79, 80, 83, 95, 99, 107, 111, 127, 139, 143, 149, 174, 188, 255, 279, 319, 383, 399, 419, 559, 566, 599, 639]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 89, 95, 104, 111, 125, 127, 143, 159, 161, 174, 179, 188, 191, 209, 215, 224, 239, 269, 287, 299, 314, 319, 335, 377, 383, 399, 404, 431, 447, 449, 479, 503, 524, 539, 566, 575, 599, 629, 639, 699, 809, 839, 863, 959])], subDigits 0x1002 11840 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffefffffffefffffeffffff7fffffffffffffffffff7ffffffffffffff7fffffffff7ffdf7fb6da200000000000000000004c3cfffffffffec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00010000000100000100000080000000000000000000800000000000000800000000080020804925dfffffffffffffffffffb3c3000000000140000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL59 : gridL59.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH59 : Grid := ⟨11, 1512, (3, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 251, 255, 287]), [(4, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 627, 891, 1122]), (11, [0, 77, 154, 231, 308, 539, 616, 847, 1078, 1155, 1309, 1463]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 187, 319, 341, 374, 385, 429, 517, 605, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 287])], subDigits 0x401004042900121481800803120400048021414004103060004c122441630e402cf0e645556e4c032714e4198b4ac6068528522e50840102205164c945341127cdb751d7f0cdb24b71fedf3f9ffb7fbff7fdffffbf7efddd5ffffffdffd77f3effffbf7f77dfdfedeffffdf5f7bffffdfbdefffcfdefcfcfbeffeff7fffefdffff7ffffffffffffffffffffff8 15420 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000002000080000000010080002000000002000000280000000002000000000008010400000223002200410010000000240808400080280042c8863408000008001020ed63242ac220122c619280052180408252308048081800a0001008000184902000240020020321472041108025a04ec02891eed68f2bc4798c560d025bcc188c7119c6e99e9176ebb9e6dbb3afe7fdffffcfde7eaeef6efbbef2fcffbfbd6ffedeb5ef8000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH59 : gridH59.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R059
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need59 : Fin 14 → ℕ := ![146432, 11, 891, 1, 5, 189, 1, 1, 27648, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base59 : Fin 14 → ℕ := ![146432, 5940, 17820, 2, 540, 3780, 1, 1, 27648, 540, 1, 17820, 41580, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels59 : Panels := ⟨1, 540, 820299, [], subDigits 0x8 18084 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffff7fffffff7fffff7fffffbfffffffffffffffffffbffffffffffffffbfffffffffbffefbfdb6d10000000000000000000261e7fffffffff600000000000000000000, [1519, 1522, 1524, 1525, 1526, 1527, 1528, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540]), (0x800, [1521, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541]), (0x8000000080000080000040000000000000000000400000000000000400000000040010402492efffffffffffffffffffd9e180000000009fffffffffffffffff7ff, [1522, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs59 :
    Inputs 5443200000 840 16 1080000 985549 3 1 need59 base59 gridL59 gridH59 panels59 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows59 : panels59.ok gridL59.out gridH59.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected59 : Needed14_59 :=
  bands doneL59 doneH59 inputs59 rows59
    (xs := needed14_59) (by decide +kernel)

end SunCheck14
end

-- Raster14R060
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL60 : Grid := ⟨9, 945, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 485, 503, 511, 524, 566, 575, 599, 639, 647, 671, 674, 699, 719, 755, 799, 839, 863, 895]), [(0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 35, 39, 44, 47, 59, 62, 63, 69, 71, 74, 80, 89, 95, 99, 104, 111, 159, 188, 209, 224, 239, 242, 251, 269, 279, 287, 323, 335, 377, 383, 404, 447, 449, 479, 485, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 839, 863]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 399, 404, 419, 447, 449, 479, 503, 524, 539, 575, 599, 639, 647, 671, 674, 699, 719, 755, 767, 799, 863])], addDigits 0x40000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002 7672 0x7f5ffd7ffdffdfbdbf7ffbbbffffbfdbdef7fbffffdeffffd9ffffff7dfdfffffd7bdddfffffbd7dd7fffff7ff7f77fffbff7ffbf7ff5ff7ffdffd7fffffffffffffdff800000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040000040000000040000000000000000000000000000040200000000000000000000008000000000000000000000000000000000000000000002000800200204240800444000040042108040000210000260000008202000002842220000042822800000800808800040080040800a00a002002800000000000002007ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff802000800200204200800404000000242108040000210000060000008202000002802220000042822800000800800800040080040800a008002002800000000000002007fdfff7ffdffdfbdff7ffbfbffffbfdbdef7fbffffdeffffd9ffffff7dfdfffffd7fdddfffffbd7dd7fffff7ff7ff7fffbff7ffbf7ff5ff5ffdffd7fffffffffffffdffff7ffdffffffffffbfffffbfffffbfdfffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff800000000200004040800444000040242108000000210000260000008202000002842020000042822800000800808800040080040800a00a002002800000000000002007fffffffffffffffbfffffbfffffbfffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfff7ffdffdfbdff7ffbfbfffffffbdef7ffffffdefffff9ffffff7dfdfffffd7fdfdfffffbd7dd7fffff7ff7ff7fffbff7ffbf7ff5ff5ffdffd7fffffffffffffdff80a0028000002002000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL60 : gridL60.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH60 : Grid := ⟨10, 1587, (2, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 55, 63, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 575, 671, 767, 895, 1007, 1151, 1343]), [(9, [0, 33, 132, 198, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 11, 22, 33, 44, 55, 1221, 1309, 1375, 1397, 1529, 1573]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1122, 1287]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 413, 833, 1113]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 79, 111, 127]), (7, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63])], subDigits 0xaebffffffbfc8340c137fbeff7fffffbdfffbf7f6deeddfffffbfffffffffffffffffffffffffe 15516 0x20002000002000020000002000000008812000d0001001046000024202800a8244000d24248320a8000180082000244c345040400c2826a882fa64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH60 : gridH60.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R060
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need60 : Fin 14 → ℕ := ![1001, 11, 891, 1, 5, 27648, 1, 7, 27, 5, 1, 891, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base60 : Fin 14 → ℕ := ![1001, 11, 17820, 1, 540, 27648, 1, 3780, 540, 540, 1, 17820, 5940, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels60 : Panels := ⟨1, 540, 1714905, [], subDigits 0x8 19008 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x10004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3175, 3176, 3177, 3180, 3182, 3189]), (0x4001000000400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3175, 3177, 3179, 3181, 3182, 3183]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3176, 3177, 3178, 3181, 3182, 3185, 3186]), (0xfebffafffbffbf7b7efff777ffff7fb7bdeff7ffffbdffffb3fffffefbfbfffffaf7bbbfffff7afbafffffeffefeeffff7fefff7effebfebffbffaffffffffffffffbff, [3176, 3177, 3179, 3180, 3182, 3187]), (0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000, [3176, 3177, 3179, 3181, 3183, 3184]), (0x80000080000000000000000000000000000000000000000000080000000000000000000000010000000000000000000000000000000000000000000, [3176, 3178, 3180, 3182, 3183, 3184]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3176, 3178, 3182, 3183, 3184, 3190]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3176, 3178, 3182, 3183, 3185, 3190]), (0x4000080010008080000000842100000004200000c0000010404000005004040000085045000001001001000080100081001401000400500000000000000400, [3177, 3178, 3179, 3181, 3182, 3183]), (0x400000000000000000000000, [3177, 3178, 3179, 3182, 3183, 3187])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs60 :
    Inputs 5443200000 840 91 1080000 2382626 1 2 need60 base60 gridL60 gridH60 panels60 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows60 : panels60.ok gridL60.out gridH60.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected60 : Needed14_60 :=
  bands doneL60 doneH60 inputs60 rows60
    (xs := needed14_60) (by decide +kernel)

end SunCheck14
end

-- Raster14R061
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL61 : Grid := ⟨7, 1118, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 269, 279, 287, 299, 314, 319, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 755, 799, 809, 895, 944, 1049, 1079]), [(7, [0, 6, 12, 13, 14, 18, 19, 48, 54, 103, 124, 166, 187, 198, 222, 223, 241, 286, 313, 348, 403, 418, 430, 446, 448, 478, 484, 510, 523, 538, 558, 565, 628, 673, 698, 754, 766, 798, 808, 862, 894, 898, 943, 1006]), (3, [0, 1, 2, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 71, 74, 79, 80, 89, 95, 104, 107, 125, 134, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 287, 314, 319, 349, 377, 383, 404, 419, 447, 449, 524, 559, 575, 639, 647, 671, 674, 719, 767, 799, 809, 863, 1007, 1049, 1079]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 104, 107, 111, 125, 127, 139, 143, 149, 159, 161, 174, 179, 188, 191, 199, 209, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 431, 447, 449, 479, 503, 524, 566, 575, 599, 629, 639, 647, 671, 674, 699, 767, 799, 809, 863, 895, 899, 1007, 1049, 1079])], subDigits 0x200000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 3944 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffbfffdf800000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL61 : gridL61.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH61 : Grid := ⟨12, 1457, (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 575, 671, 895]), [(12, [0, 143, 286, 429, 572, 858, 1001, 1144, 1287]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1122]), (0, [0, 11, 22, 33, 44, 297, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 441, 497, 665, 889]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 220, 253, 297, 385, 429, 451]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 279])], subDigits 0x42ca13491a52660f61d8bd73a3228d18a252633b131e95b7e4d3f39578da11bff7d3eeffdbfbddbffbfffefff7fdffbfffffffffffefffffffffffffffffffffffffffffffffffffffff8 16552 0x80000000000000000000000000000000000000000400000000000000000000080000000848000000080000102380410400000880080c040400120000c0520000580240080a087a0000c000092098008400d242102c0b6274c101f2ae63437311a1784f80f8ae3e0000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH61 : gridH61.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R061
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need61 : Fin 14 → ℕ := ![146432, 11, 891, 1, 35, 27, 1, 1, 27648, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base61 : Fin 14 → ℕ := ![146432, 5940, 17820, 1, 3780, 540, 1, 1, 27648, 540, 2, 6237, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels61 : Panels := ⟨1, 540, 790144, [], subDigits 0x4 18616 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1464, 1466, 1467, 1469, 1475, 1476]), (0x4000200000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1465, 1466, 1467, 1468, 1469, 1470, 1471]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1465, 1469, 1470, 1471, 1473, 1475]), (0x40000000000000, [1465, 1467, 1468, 1469, 1470, 1471]), (0xfffdffffffffffffffffefffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff, [1469, 1470, 1471, 1472, 1473, 1475])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs61 :
    Inputs 5443200000 840 136 1080000 1429217 3 1 need61 base61 gridL61 gridH61 panels61 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows61 : panels61.ok gridL61.out gridH61.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected61 : Needed14_61 :=
  bands doneL61 doneH61 inputs61 rows61
    (xs := needed14_61) (by decide +kernel)

end SunCheck14
end

-- Raster14R062
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL62 : Grid := ⟨7, 1119, (0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 104, 107, 111, 127, 134, 139, 143, 149, 161, 167, 188, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 377, 399, 404, 447, 449, 479, 485, 511, 524, 539, 559, 566, 575, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119]), [(7, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 55, 62, 79, 89, 125, 127, 139, 149, 159, 167, 174, 188, 191, 199, 209, 223, 224, 269, 279, 287, 299, 319, 349, 359, 404, 511, 566, 639, 647, 674, 809, 863, 895, 944, 959, 971, 1007, 1049]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 79, 80, 89, 95, 99, 104, 107, 111, 125, 127, 143, 149, 159, 161, 174, 179, 188, 191, 199, 215, 223, 224, 251, 255, 269, 279, 299, 319, 323, 335, 349, 377, 383, 399, 404, 447, 449, 503, 524, 539, 559, 566, 575, 629, 639, 671, 674, 767, 799, 809, 863, 895, 1049, 1079]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 224, 239, 255, 269, 279, 287, 314, 319, 323, 349, 359, 377, 404, 419, 431, 447, 449, 479, 524, 539, 559, 575, 599, 629, 639, 647, 671, 674, 699, 755, 767, 799, 809, 863, 895, 899, 1049])], subDigits 0x7fffdffffffffffffffff77ffff7ffffffdfeffffffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffefffffffbefdfffffffff8000000000000000000008000000000000000000000000000000000000000000000000000000000008200010000000000000000000000000000000000040000000000000000200000000000000009800008000000201000000000000001000000000000000000000000000008200010000000000001000000000000001000000041020000000000000200000000000000001800008000000201000000000000001000000000000000000000000000008200010000000000001000000000000001000000041020000000007ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800020000004100000000000104000000040001000000000004000000000000000000001048dffffffdfffeffffffffffffffffffeffffffffffffffffbfffffffffffffffffffffffffffffffff67ffff7ffffffdfeffffffffffffffeffffffffffffffffffffffffffffffdffff 3856 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000001000000000000001000000001000000000000000200000000000000001000000000000000000000000000000000000000000000000000000000008200010000000000001000000000000001000000041000000000007ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff800020000004100000000800104000000040001000000000004000000000000000000001048dffffffffffffffffffffffffffffff⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL62 : gridL62.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH62 : Grid := ⟨12, 1457, (3, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 575, 671, 895]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1122]), (0, [0, 11, 429, 693, 759, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 297, 385]), (8, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 441, 497, 665, 889, 1001]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 639])], subDigits 0x2daada82cc1c47f1651eb79267ff7bff7ffff97ffdfbfdf7d8 17012 0x240000000000000000000000000000000000000000040040000000000000000000000000000000000000000000040000000000000000000000000000000000800000000000000000000000000000000000000008040000000000000000120000240040000300200021000000040430000422000400200820220001300101408308941184901a0982814440da04050505020480868f0a864a95a241a402b40006201223012000600a10005000520008140a40a000000a28029101000048000841214261400c7104804438820466140e0e02582520052c069c5a2765c3826292d830618d4b1c150f5dac4daed69a1ef86bc1bf041d5d050240ca1230a0a90a1b8d15102144014c116e941044a9d4080224480a8b4104104700826a9ae390f3042008930059b77b6d76173a3d75dbf38b9cb27be9fbdddfdde000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH62 : gridH62.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R062
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need62 : Fin 14 → ℕ := ![146432, 11, 6237, 1, 5, 27, 1, 1, 27648, 35, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base62 : Fin 14 → ℕ := ![146432, 5940, 6237, 1, 540, 540, 1, 1, 27648, 3780, 1, 17820, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels62 : Panels := ⟨1, 540, 790137, [], subDigits 0x1 18684 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffbffffff7dfffffffecffdf6fffffff3fdfdfffffffffff7dfffffffffffffffffffdf6e400000000000000000000000000000200000000000000000000000000000, [1463, 1465, 1466, 1467, 1468, 1469, 1470, 1472, 1476]), (0x100001000000040200000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1465, 1466, 1467, 1468, 1469, 1472, 1473, 1474]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1466, 1467, 1468, 1469, 1472, 1473, 1474, 1476]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1464, 1465, 1466, 1467, 1468, 1469, 1474, 1475]), (0x8000000000000, [1464, 1466, 1467, 1469, 1470, 1472, 1473, 1474, 1475]), (0x4000000000, [1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474]), (0x8200000000000208000000080002000000000008000000000000000000002091bffffefbfffdffffffffffffdfffffdffffffffdfffffff7dfbfffffffff, [1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1476]), (0x40002000000000000000000000000000000000000000000000000, [1466, 1467, 1468, 1469, 1472, 1473, 1474, 1475, 1476]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000200000000200000000000, [1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474]), (0x1000000000000000000000000000000000000000000000000000000, [1468, 1469, 1470, 1471, 1472, 1473, 1474, 1475])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs62 :
    Inputs 5443200000 840 376 1080000 1549664 3 1 need62 base62 gridL62 gridH62 panels62 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows62 : panels62.ok gridL62.out gridH62.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected62 : Needed14_62 :=
  bands doneL62 doneH62 inputs62 rows62
    (xs := needed14_62) (by decide +kernel)

end SunCheck14
end

-- Raster14R063
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL63 : Grid := ⟨8, 1074, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 74, 79, 89, 95, 99, 104, 111, 134, 139, 143, 149, 159, 167, 174, 188, 191, 199, 224, 251, 255, 287, 314, 319, 349, 377, 383, 399, 419, 431, 447, 449, 479, 503, 511, 524, 539, 559, 575, 599, 629, 639, 671, 674, 699, 719, 755, 767, 799, 895, 944]), [(0, [0, 1001]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 44, 53, 55, 62, 74, 79, 80, 104, 127, 139, 167, 199, 223, 255, 319, 323, 349, 447, 524, 559, 566, 575, 639, 674, 799, 839, 863, 944, 1007]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 24, 26, 27, 31, 34, 35, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 74, 83, 89, 99, 107, 111, 125, 127, 143, 167, 174, 188, 199, 223, 251, 255, 269, 314, 319, 349, 377, 431, 479, 511, 524, 539, 559, 629, 671, 674, 755, 799, 863, 895, 899, 944, 959, 1023]), (3, [0, 1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 17, 19, 20, 24, 26, 31, 34, 35, 39, 44, 49, 53, 62, 69, 71, 74, 80, 95, 99, 104, 111, 127, 134, 143, 159, 161, 174, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 404, 431, 449, 479, 485, 503, 511, 524, 559, 566, 639, 671, 674, 699, 809, 839, 895, 899, 944, 959, 971, 1007, 1049])], addDigits 0x8000000200000000000000000000000000000000000000000000000000000000000200000000000000000000008000000000000000000000000000000000000000000000000000200000008000000000000000800000000000000000000000000000000000200000000000000008200008000000200020a22000ff7c1c0000000000000001fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000008000000200000000000008000000000000000000000200000008000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffff7dfffffffffffffffffffffffffffffffffffdfffffff7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000008000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000008000000000008000000000000000000000000000fffdfffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffff7dfffffffffffdf7fdf5d5fff0003e3fffffffffffffffe 3272 0x200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL63 : gridL63.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH63 : Grid := ⟨11, 1512, (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 55, 62, 63, 71, 83, 95, 125, 127, 143, 167, 251, 255, 287, 335, 503, 575, 671]), [(0, [0, 99, 297, 396, 594, 693, 891, 1287]), (3, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567]), (9, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 351]), (11, [0, 11, 22, 33, 44, 55, 66, 605, 693, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 154, 165, 220, 319, 341, 374, 429, 517, 605, 693]), (10, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 154, 165, 209, 220, 253, 297, 319, 341, 374, 429, 517, 759, 869])], subDigits 0x106b14f1be339f7bce7fe53afb1deffeb6d7733f7fcffdff1fe7bfffdffbef7fff79bffdfffcf7ff7adffffffffff7ffff7ffefb7ffffffdffeffdfffffefffffffffdffffffffdf7fffdffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 15280 0x80100000000000000000000400000050020000042080110203404008010080100040080110220441002044089102210420ac1180300400c210410028041092102704e0bc1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH63 : gridH63.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R063
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need63 : Fin 14 → ℕ := ![1001, 2673, 11, 1, 1215, 1, 1, 145152, 1, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base63 : Fin 14 → ℕ := ![1001, 53460, 5940, 1, 4860, 1, 1, 145152, 1, 540, 4860, 5940, 5940, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels63 : Panels := ⟨1, 540, 816480, [], subDigits 0x8 17840 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1522, 1525, 1526]), (0xfffdfffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffff7dffff7dfffffdf7fdf5d5fff0003e3ffffffffffffdffe00000000, [1518, 1521, 1522, 1524]), (0x200000000000000000000000000000000000200000000000, [1518, 1522, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000, [1518, 1522, 1525, 1526]), (0x8000000000008000000000000000000000000000, [1519, 1520, 1521, 1522, 1524]), (0x8000000000000000000000000000000000000000000000000000000, [1519, 1522, 1523, 1525]), (0x8000000000000000000000000000000000, [1520, 1521, 1522, 1523, 1524]), (0x8000000000000000800000000000000000000000000000000000000000000000000000200000000000200020a22000ff7c1c0000000000000001ffff7fff, [1521, 1522, 1524, 1525]), (0x8000, [1522, 1523, 1524, 1525, 1527])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs63 :
    Inputs 5443200000 840 161 1080000 1742683 0 1 need63 base63 gridL63 gridH63 panels63 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows63 : panels63.ok gridL63.out gridH63.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected63 : Needed14_63 :=
  bands doneL63 doneH63 inputs63 rows63
    (xs := needed14_63) (by decide +kernel)

end SunCheck14
end

-- Raster14R064
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL64 : Grid := ⟨9, 1368, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1259, 1279, 1295, 1343, 1349]), [(8, [0, 275, 550, 825]), (9, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1119, 1151, 1214, 1259, 1279, 1295]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343])], 0x509000000240001000000010004000000800000040000010000040000000000002000000000000000000100000005000000000000040000020040000001000040100100000000000000000080000c40200402000240040000400000000000001001001000a002401407000804000010804c2060488002800048a000040000400000c00008000000000080000440c84020d000008004200a00800040008480000034bf5feefeff8cee6e7b8fef2ed12da390fbfffaff6fbfdbaff69e2d3edb7ffefbdf7ef9ff7abffdb7ef3df6fe7cebdfeff6fbfebebe3f9e86eff77fdddff5dfffffaefe7bffffef0004020400408450101010812000002800000408000010800422480880030000008400800404404000c02010800810c0009080a400c94000992080c024286908840b0102c0a020444020006490c02ca00808884009100028201014204140044c263048480c00200148081040145062a5009844000c0404020c0062002a5904044944308264184d0822420190e8001298ca24e24404c0144045eca0c8d023d87c2fc4001d0118a048480669e0080180a8caa490c68c81cc40494ca2d9c0ae00e808188428c119e870643ca8c002a84a08540fd827c42060d074bb7feafebfa8fe777b3feebff3efdf97ffeffefe6fb79fedf4b3edbedaffffff7f7ffdebfebc3cb7fe79fefaf8ffbdeff6ddfefeeebffed6efef7fdde3bfdfdbfdfefc9fffffffbfffffffffffdffffeffffff7efdbfebf8fffffbfffffffbbfff9fbf3fff7ffeb7dffffbffffbfffffafbff7fffffbffffffffffbfbebfdfbfffff7fffdff5ffffffbfff7bffffef484020080000431090043000900c834801040c044000508448014940e024080004800004008441020001c408050004201001048540c14068d000108000209a2800c040008000001461f3cdf98d967aa5e5e8667c5dffcf54cee5e852f6ecef6d19dce5f77df4eca7be68f947c883cc3cf73848e5587185384c464448b640b4721c0c62089887946152d4ecfd0849d2ab1e4edf026629724e96c3a18346a57a8338cbc3990b3ba4138184960432e81f7e8717e6ba6b2f1d48ee03fbb7e22e7a8da37a99fb91362b9b27bb877dabc20096592d2e611773ad6305400000000861809104481008880000400044000080403014099002c00c0010400040080014000200c0000801121000940108800004400100000010400420200000408000048004011a1011412001090804441100020014de08100688814c20d239241e0104c04020210224304003830001040025014a0331417204400100a10900130421700270220021402480040838810d21ab13882622031306c650248100122ba02664128321400a110641330610d8ac16532a1024160299261a41a05440a203501ea3170292830409880206052d0046129b1d1a3300160128005424b4091012202182413486207042520001200112a0852412c80120204101000102f0123000000011150200446000020080010000420890152400825020c82000822b160810827229211a0a03890302003083501b93a509130056e281520292881750419306383378738ba803170227066a07b3293b130977038862d31537435002962920020037560d102290a0000012900060b0021c104801008000200200840200120200214000408130000000000080015114004900d000000000000044004000000008000204200100009105000840040101001119008001001004200100140000000001b41000040048001001100001004009008000000000304000100185104084000000001000004040001000004000100000008000108a00a0000000120000804000c124924828040001001000000000018001200000040080020081000048008201008200200008040101008040201008000200000000001001000000008000001200040001000000000000000201200040000209000000000040000008010200010000201008040200008000000208000221000804201008220001908200a0100800020100814000990100420180006010100c00004100000000804820100804120120000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL64 : gridL64.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH64 : Grid := ⟨10, 1379, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1089]), [(7, [0, 192, 288]), (10, [0, 99, 297, 396, 594, 693, 891]), (6, [0, 25, 50, 75, 125, 150, 200, 275, 325, 425, 500, 675, 1025]), (4, [0, 3, 9, 12, 18, 21, 27, 39, 45, 57, 72, 81, 102, 117, 147, 165, 207, 237, 297, 333, 417, 522, 597, 837, 1047]), (2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 119, 133, 161, 168, 182, 203, 245, 273, 308, 343, 371, 413, 497, 518, 693, 749, 833, 938, 1043]), (9, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 119, 133, 161, 168, 182, 203, 245, 273, 308, 343, 371, 413, 497, 518, 623, 693, 833, 938, 1043, 1253])], subDigits 0x2a20c268a238a878986c585ac9aac93faa349b3e0e382e3f08269b0ecebbcfce4fd7ef59efbfd7e2ebefedffedbbfea3bafffef9ef7bfcfdfafeeaffffffabfebeffbfffffff9f7fffefffafefebfffeffffefefffffefffefeffbfbffffffffffffffbefafffbfffbfffffefffffffffffffffbfffffffffeffffffffffffffffffffffffbfefffffffefffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 8808 0x10000000000000000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000400000010000000000000000400000000000000000000000004000000000000000000000010000000000000000400000000000000000000000000000000000000000000000000010000010000010400000000000410000000000000000000010010000000090000400010000000000000000000000000000000000000000000004000480000010000000000000000000000000000000010000000000000000000010000000000000000000000000000000000000000000000000000000080000020400402002000010000000000000000000000000004000000500000000010800000010000000000010000080100000400030404000104510010210022000000020000000580180080010000184000012100400524040000000c00104000824402032000120084410110102412100082180080410c02982900404030490192c30184418902002030500402994000002020482034104004034412d36594130422010c120165201044809244934a01001148d4110422406500d961b4424dd7532d841065b4992d911b75151b1da003043059053a516d93c32db6012d56c80c7e1890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH64 : gridH64.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R064
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need64 : Fin 14 → ℕ := ![146432, 11, 22275, 7, 1, 27, 1, 25, 27648, 1, 7, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base64 : Fin 14 → ℕ := ![146432, 6336, 22275, 4032, 1, 1728, 1, 14400, 27648, 1, 4032, 57024, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels64 : Panels := ⟨1, 576, 799776, [], subDigits 0x4 13908 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1389, 1390, 1401, 1403, 1408]), (0x100000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1389, 1391, 1396, 1399, 1401]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1389, 1396, 1399, 1401, 1406]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1389, 1400, 1402, 1403, 1407]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1390, 1391, 1396, 1399, 1401]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1390, 1396, 1397, 1399, 1401]), (0x20000000000000400000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1390, 1398, 1399, 1400, 1401]), (0x10100000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1391, 1395, 1396, 1399, 1401]), (0x10000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1391, 1396, 1397, 1399, 1401]), (0x10000000000000000000800000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1392, 1396, 1397, 1399, 1401]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1392, 1397, 1399, 1400, 1401]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1392, 1399, 1400, 1401, 1402, 1403]), (0x4000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1393, 1396, 1397, 1399, 1401]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1393, 1399, 1401, 1402, 1406]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1394, 1396, 1397, 1399, 1401]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1394, 1399, 1400, 1401, 1402, 1406]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1396, 1397, 1399, 1400, 1401]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1396, 1398, 1399, 1401, 1406]), (0x4000000000400080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1397, 1398, 1399, 1400, 1401]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1398, 1399, 1400, 1401, 1402, 1403]), (0x800000000000000000000000000800000000000000100000000000, [1389, 1390, 1392, 1401, 1402, 1403]), (0x800020000000000000800000100000020100000000000000000000000000000, [1389, 1390, 1393, 1398, 1401, 1403]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1389, 1392, 1397, 1399, 1400]), (0x4000000000000000000000000000000000000000000000000000000000000, [1389, 1392, 1401, 1402, 1403, 1406]), (0x20000000000000000000000020000000000020000000000000000000001020000000000000000000000000000020000020000000000000020000000820020000000020100, [1389, 1393, 1398, 1401, 1402, 1406]), (0x20000000000000000000000000000000000000000002000000000000000000000000, [1389, 1393, 1401, 1402, 1404, 1406]), (0x4000000000000000000000020004000000100000000000000000000000001000000100000000000000000000000000000000000000000000100000000000800000000, [1389, 1394, 1399, 1401, 1402, 1406]), (0x800000000000000000000000000000000000000000000080000000000000000000000000000000000, [1389, 1398, 1401, 1402, 1403, 1406]), (0x90000080000000000000, [1389, 1399, 1400, 1401, 1402, 1406]), (0x2000000000000000000000000000000000000000, [1389, 1399, 1401, 1402, 1404, 1406]), (0x400000000000000000000000000000000, [1389, 1401, 1402, 1404, 1406, 1409]), (0x10000000000100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1391, 1393, 1398, 1401, 1403]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1391, 1394, 1399, 1402, 1404]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000, [1390, 1392, 1393, 1398, 1401, 1403]), (0x80000000100000800000000000000000000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000100000000, [1390, 1392, 1398, 1399, 1401, 1403]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1392, 1400, 1401, 1402, 1403]), (0x20000000000000000000000000000000000000000000000000000, [1390, 1393, 1397, 1398, 1401, 1403]), (0x10000000000000000000000000000000000000000, [1390, 1393, 1398, 1400, 1401]), (0x100000000000000000000000000000000000000000000000000000000000000000000, [1390, 1394, 1398, 1399, 1401, 1403]), (0x800000000000000000000000000000000000000000000000000000800000000000000000000000000000000000, [1390, 1394, 1399, 1401, 1402, 1403]), (0x400000000000000000000000000000000000000000008002000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1395, 1398, 1399, 1401, 1403]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000, [1390, 1395, 1398, 1400, 1401, 1403]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1395, 1400, 1402, 1403, 1407]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1396, 1398, 1399, 1401, 1403]), (0x2000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1398, 1399, 1400, 1401, 1402]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1398, 1399, 1401, 1402, 1403]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1398, 1401, 1403, 1404, 1408]), (0x80400004000000000000000001000000000000000000008000000000000000000020000004000000004000000000000000000000000000000000, [1390, 1399, 1400, 1401, 1402, 1403]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1400, 1401, 1402, 1403, 1404, 1405]), (0x100000000000000000010000000000000000000000000000000000000000000000000000000000000, [1391, 1392, 1394, 1399, 1402, 1404]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1392, 1394, 1401, 1402, 1405, 1406]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1392, 1395, 1401, 1402, 1405, 1406]), (0x10, [1391, 1393, 1395, 1400, 1402, 1403, 1404]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1393, 1399, 1400, 1402, 1404]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000, [1391, 1393, 1401, 1402, 1404, 1406]), (0x10000000000000000000000000000000000000000000000000000, [1391, 1394, 1395, 1396, 1399, 1401]), (0x400000000000000000000000000000000000000000000000000, [1391, 1394, 1399, 1400, 1402, 1404]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1394, 1399, 1401, 1402]), (0x20000000000000000010000000000000000010000000000000000000000020000000000100000400000000000000004000100000000010000000000000, [1391, 1394, 1399, 1401, 1402, 1406]), (0x100000800000000000000000004000000000024000000004000000000000000400800000000000000000010008010400000000000100000000000000000000000000000000000, [1391, 1395, 1399, 1401, 1402, 1406]), (0x8000000000000000000000000000000000000000000000, [1391, 1395, 1401, 1402, 1405, 1406, 1407]), (0x400000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000, [1391, 1396, 1399, 1401, 1402, 1406]), (0x800000, [1391, 1396, 1401, 1402, 1405, 1406, 1407]), (0x400000000000000000000000000000000000000000000000000000000000, [1391, 1398, 1399, 1400, 1402, 1404]), (0x800000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1399, 1401, 1402, 1403, 1406]), (0x20000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000, [1392, 1393, 1396, 1401, 1404, 1406]), (0x10000000000200000000000000200000000000000000010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000, [1392, 1394, 1395, 1399, 1401, 1402, 1406]), (0x1000000000000000000000000000008000000200000000000000000000400020000000000000000000000000000000000000000000000000000000000000000000000000000000, [1392, 1394, 1396, 1399, 1401, 1402, 1406]), (0x100000000000000000000000000000000000000000000000000000, [1392, 1394, 1397, 1399, 1401, 1402, 1406]), (0x400000000000000000000, [1392, 1394, 1397, 1399, 1401, 1406, 1408]), (0x20000000000000000000, [1392, 1394, 1397, 1401, 1402, 1405, 1406]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1392, 1394, 1399, 1400, 1401, 1402, 1406]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1392, 1394, 1401, 1403, 1405, 1406]), (0x208000000002000020000004004000000000000000040200000000000000000010000000000000000000000000400000000000000400000000000000000000010000000000080000, [1392, 1395, 1399, 1401, 1402, 1406]), (0x4000000000000000000000000000000000000000, [1392, 1396, 1400, 1402, 1403, 1407]), (0x10000000000, [1392, 1396, 1401, 1404, 1405, 1409]), (0x4, [1392, 1397, 1400, 1401, 1402, 1405, 1406]), (0x800000000000000000000000000000000000000000000000000000000, [1392, 1397, 1400, 1402, 1403, 1407]), (0x400000000000000000000000000000000000, [1392, 1397, 1400, 1403, 1405, 1407]), (0x40200008000000000000000000000000000000200000008000000000000080000100004000000000000000000000000000000000000000000000800400004000, [1392, 1399, 1401, 1402, 1403, 1406]), (0x8000000000000000000100000000000000000000000000000000000000002800000000000000002000020000000000000000000001000000000000020000000, [1393, 1394, 1396, 1401, 1404, 1406]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1394, 1397, 1398, 1399, 1402, 1404]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1394, 1400, 1401, 1402, 1405, 1407]), (0x2000000000000000000, [1393, 1395, 1396, 1400, 1402, 1403, 1407]), (0x1000000000000000000000000000000000000, [1393, 1395, 1396, 1400, 1403, 1404, 1405]), (0x100000000000000000000000000002000000000000000000000000002000000000000000, [1393, 1395, 1396, 1401, 1404, 1406]), (0x40000, [1393, 1395, 1397, 1401, 1402, 1406, 1408]), (0x100000002201000202030102020020810002038000000002000002000200130000100410032810000002110202002004002001100022030002830401000000040900020013100800, [1393, 1395, 1398, 1401, 1402, 1406]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1395, 1400, 1401, 1403, 1405, 1406, 1407]), (0x10002000000000200000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000, [1393, 1395, 1401, 1402, 1404, 1406]), (0x10000000000000000000000000000000000000100000000000000000000000000020000000001000000100100000000000000000000000000000000000000000000, [1393, 1396, 1397, 1400, 1401, 1408]), (0x1000001000000000000000000000000000000000000000000000000000000000000, [1393, 1396, 1398, 1400, 1401, 1406]), (0x810004020000800000000000000001008000008010000800000000000004000010220200000000000000020004a01210010000000008000000104014000100000000000000400, [1393, 1396, 1398, 1401, 1402, 1406]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1396, 1398, 1401, 1405, 1406]), (0x4000000, [1393, 1396, 1398, 1402, 1403, 1407, 1409]), (0x40004000000000000000000000000001000000000000000000000000000, [1393, 1396, 1400, 1401, 1404, 1406]), (0x400000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1396, 1400, 1402, 1403, 1407]), (0x4000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1396, 1401, 1402, 1404, 1406]), (0x40000000008000000000000000000000000000000000010000010000008001000000008000000000000000000000000800008000004000000000010000000000000000000000000, [1393, 1397, 1398, 1401, 1402, 1406]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1397, 1400, 1402, 1405, 1407]), (0x800000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000400000000000000000000000, [1393, 1397, 1401, 1402, 1404, 1406]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1397, 1402, 1403, 1404, 1406, 1407]), (0x180000000000000800000108004000000000000000008a000000000000000000000000000000000000000000000000000000000400000, [1393, 1398, 1399, 1401, 1402, 1406]), (0x800000000000000000000000000000000, [1393, 1398, 1400, 1401, 1402, 1406]), (0x8000000000000000000001000000000000000000000000000000000000000000000000040000000000000010000000000000000000000000000000000000, [1393, 1398, 1401, 1403, 1404, 1406]), (0x40000000000000000000000000000000000000, [1393, 1399, 1400, 1402, 1404, 1405, 1407]), (0x40000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000, [1393, 1399, 1400, 1403, 1404, 1405, 1407]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1399, 1401, 1403, 1404, 1406]), (0x40000000000000000000000000000000, [1393, 1400, 1402, 1403, 1404, 1407]), (0x1000000000400000000000000000000000002000000010000000000000000000000000000000200000000000000000000000000000000000008800000000000000000000023, [1394, 1395, 1398, 1399, 1401, 1402, 1406]), (0x200000002000000000000000000000000000000000000000000400000000000000000000200000000000000000000000000200000000000000000004000000000000000200, [1394, 1395, 1399, 1401, 1402, 1404, 1406]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1395, 1400, 1401, 1402, 1405, 1407]), (0x100000000000000000000000000000000, [1394, 1396, 1397, 1398, 1401, 1409]), (0x200000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000004000000000000000000200000000000000204000000000, [1394, 1396, 1398, 1399, 1401, 1402, 1406]), (0x1000000000000000000000000000000000000000000000000040000000000000000000000000000200000000000008, [1394, 1396, 1399, 1401, 1402, 1404, 1406]), (0x200140600000000000000000020000000800000200000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1396, 1399, 1402, 1403, 1407]), (0x8000000000400000000000000080000000000000004000000000000000000000000000000000000000000000000000000000000000000000008000, [1394, 1397, 1398, 1399, 1401, 1402, 1406]), (0x1000000000000000000000000000000000000000000000000000, [1394, 1397, 1398, 1401, 1402, 1405]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000, [1394, 1397, 1399, 1401, 1402, 1404, 1406]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1397, 1399, 1402, 1403, 1407]), (0x2000080000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1398, 1399, 1400, 1401, 1402, 1406]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1398, 1399, 1402, 1403, 1407]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000, [1394, 1398, 1401, 1403, 1405, 1406]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000, [1394, 1399, 1400, 1401, 1402, 1404, 1406]), (0x200000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000008000000000000000, [1394, 1401, 1402, 1405, 1406, 1407]), (0x40040000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1401, 1403, 1404, 1405, 1406]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1396, 1399, 1400, 1402, 1403, 1407]), (0x400000000000, [1395, 1397, 1399, 1400, 1402, 1403, 1407]), (0xc000000000000000000040000000000000000200001000000000040000600002000400200000400082400000000000200401000000200000000080200000000040000010000, [1395, 1398, 1399, 1401, 1402, 1406]), (0x10000000000000000000000000000000, [1395, 1399, 1400, 1401, 1402, 1405, 1407]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1399, 1400, 1401, 1402, 1406, 1407]), (0x8000080000000000001000000000000000400000000000000000200000080000000000040000000008000000000000000000040000000000000000000000001008001000, [1395, 1399, 1401, 1402, 1404, 1406]), (0x1080000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000, [1395, 1400, 1401, 1402, 1405, 1406, 1407]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1400, 1401, 1403, 1404, 1405, 1406]), (0x80000000, [1395, 1400, 1402, 1403, 1404, 1405, 1407]), (0x1000000000000000000000000000000000040000000000000000000000000000000000400000200000000, [1395, 1401, 1403, 1405, 1406, 1408]), (0x4000000000000000000000000000000000000000000000000000000000000000000200000000000000000, [1396, 1397, 1399, 1400, 1401, 1408]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1396, 1397, 1400, 1401, 1403, 1408]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1396, 1398, 1399, 1401, 1402, 1404, 1406]), (0x1000000200000000000000000000000, [1396, 1398, 1401, 1404, 1405, 1409]), (0x2000000000000000000000000000000000, [1396, 1399, 1400, 1402, 1403, 1407]), (0x8000000000000000000000000000000, [1396, 1399, 1401, 1404, 1405, 1409]), (0x40000000000000000000000000000000000000000, [1396, 1400, 1401, 1402, 1405, 1406, 1407]), (0x2000000000000000000000, [1396, 1400, 1402, 1403, 1405, 1407]), (0x2000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1396, 1401, 1402, 1404, 1405, 1406, 1407]), (0x10000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000, [1397, 1398, 1400, 1401, 1402, 1405]), (0x800000000000000000000000000000000000000000, [1397, 1398, 1400, 1401, 1402, 1405, 1406]), (0x80000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000, [1397, 1399, 1401, 1402, 1404, 1406]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1397, 1400, 1401, 1402, 1404, 1405, 1406]), (0x40000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000, [1397, 1401, 1402, 1404, 1405, 1406, 1407]), (0x40000000000000000000000000000000000000000000000000000000000000, [1397, 1402, 1403, 1405, 1406, 1407, 1408]), (0x400004000000044000000001080000c000100008a00000040000000000208200000008000c000000008040200008000000088000201004080000008000005004082000000000, [1398, 1399, 1401, 1402, 1403, 1406]), (0x2000000004000000080000000000000000800000000000000000000000000040080000000000000201080080080001080200000000000208040000000000009000000202040, [1398, 1401, 1402, 1403, 1405, 1406]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1400, 1401, 1402, 1403, 1406, 1407]), (0x400000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1400, 1402, 1403, 1404, 1407]), (0x2000400080000000080040000000000000000000000008000000000800000000001040000000000008000000000000080000000000000000042000000000000000000000000080, [1399, 1401, 1402, 1403, 1404, 1406]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1402, 1403, 1404, 1406, 1407]), (0x80000000000000000, [1400, 1401, 1402, 1403, 1404, 1405, 1406]), (0x8000000000000000000, [1400, 1402, 1403, 1404, 1405, 1407]), (0x80000000000000000000000000, [1400, 1403, 1404, 1405, 1407, 1408]), (0x8000000000000000000000000000000000000, [1401, 1402, 1403, 1404, 1405, 1406, 1407]), (0x40000000000000000000000, [1401, 1402, 1404, 1405, 1406, 1407, 1409]), (0x1000000000000000000, [1401, 1402, 1404, 1405, 1406, 1409]), (0x40000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000840000002000040000000, [1401, 1403, 1404, 1405, 1406, 1408])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs64 :
    Inputs 5443200000 840 88 1080000 1066368 4 1 need64 base64 gridL64 gridH64 panels64 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows64 : panels64.ok gridL64.out gridH64.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected64 : Needed14_64 :=
  bands doneL64 doneH64 inputs64 rows64
    (xs := needed14_64) (by decide +kernel)

end SunCheck14
end

-- Raster14R065
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL65 : Grid := ⟨12, 1368, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 431, 447, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 671, 699, 719, 755, 767, 809, 839, 863, 899, 944, 1049, 1079, 1119, 1133, 1199]), [(12, [0, 275, 550]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 119, 127, 134, 143, 167, 179, 188, 191, 215, 223, 242, 251, 255, 269, 279, 314, 319, 359, 404, 479, 485, 566, 719, 755, 767]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 31, 34, 35, 39, 44, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 111, 125, 127, 139, 159, 161, 179, 188, 191, 223, 255, 279, 319, 323, 335, 377, 404, 447, 479, 511, 539, 559, 629, 639, 647, 671, 767, 809, 839, 895, 944, 1023, 1119, 1279])], addDigits 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004 11312 0x40000000000000000000001000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000400400000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000baebafbebfefb3ff3fbb3b6ffbabeebbebefefefffbeffafbffbffffdbffbffffefbffffbfcbeebffbfffefbffb7efefbaefafbbefbebaff2ebaab2e820f2e9a386ea7af2aaaef630000004000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000110000000000400000000000100000000000000000000000000000000000000000000000000000000000000000000000000400000000110000000000000000000000000000000000000010000000100100000000000400000000000000000000000000000004010000000000004000000000000000000000000400004004000000000000000000000000000000000000400400000000400100000000000400000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000010100000410100010010110400100000000000000000000000000000004000000000000400000000000010000100004000000000000000000000000000000004000000000000004000000000000000000000000400000004104000000000104100000100004000000004000404100410000010000100500004000004000000010000000010004004000000004000000000000000000000000000000010002001000000000000000000000000000000000000000000100000000000000000000000000020000000000000000024010000000004000000100400004000000400000004804000800000001010104000000000000000000000400400000000000010000000000000000000000000004000000000000020000000000100000000000000000000010400004040000000010000811000445000080400400000000000000480000000000400000000000000000000000000000000000000000010000000000000000800000000004410004000c041404020a08000028100008000001804000001001000008040009000000040041000000000000000000000240000000100000040001040000001040048101045005004100041009001045059c00144c11048400001108401101000401008000000400000500100000010000000000000000000000000000000000000000000000000000000000000000000004000000000008139700064c6000850c41110840014104040000800c040c090005000400410100000000000400000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL65 : gridL65.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH65 : Grid := ⟨10, 1379, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682]), [(4, [0, 192, 288, 1152]), (10, [0, 99, 297, 396, 594, 693, 891]), (6, [0, 25, 50, 75, 125, 150, 200, 275, 325, 425, 500]), (2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 133, 168, 245, 273, 343]), (7, [0, 3, 9, 12, 18, 21, 27, 39, 45, 57, 72, 81, 102, 117, 147, 165, 207, 237, 333, 522]), (9, [0, 7, 14, 28, 35, 49, 56, 63, 77, 98, 119, 133, 161, 168, 182, 203, 245, 273, 308, 343, 371, 413, 497, 518, 623, 693, 1043])], addDigits 0x5ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7 5792 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH65 : gridH65.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R065
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need65 : Fin 14 → ℕ := ![143, 11, 22275, 7, 1, 27648, 1, 25, 27, 1, 7, 891, 275, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base65 : Fin 14 → ℕ := ![143, 6336, 22275, 4032, 1, 27648, 1, 14400, 1728, 1, 4032, 57024, 275, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels65 : Panels := ⟨1, 576, 794304, [], addDigits 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 7184 0x0, [(0x1010004000080000004000005000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1380]), (0x80400090000000400410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1381]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1382]), (0x40000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1383]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1386]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1390]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1392]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019400044c000084000011084, [1380, 1381]), (0x202000000200000080000000, [1380, 1382]), (0x44100000, [1380, 1383]), (0x80000000000000001000000000, [1380, 1384]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000200000000000000000, [1380, 1385]), (0x400000000000000, [1380, 1386]), (0x40000000000001000000000000000000000000, [1380, 1387]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1380, 1388]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000041000400080010040008000000000000000000000, [1381, 1382]), (0x10000000000000000000000000000000000000001000000000000000000, [1381, 1383]), (0x2000000000000000000000000000000400000010040000000000000000000400400000000000000000000000, [1381, 1384]), (0x10000000000000000000000000000000000000000000000000400000001000000000000400000000000400000000000000000000000000000000000000100000000000000, [1381, 1385]), (0x400000000000000000000000000000000010400000000000, [1381, 1386]), (0x10000000010000000010000000000000000000000000, [1381, 1387]), (0x400000000000000000000000000000000000000000000000000000000000000000000000, [1381, 1388]), (0x10000000000000000000000000000000000000000000000000000000000000000000, [1381, 1389]), (0x10000000000000000000000000000000, [1381, 1390]), (0x10000000000000000000000000000000000000000000000, [1381, 1392]), (0x40000000000000000000000000000000000000000000, [1381, 1393]), (0x1000000000000000000000000000000000000000000000000000, [1381, 1394]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000081000000000008, [1382, 1383]), (0x400000000000000000000080000000000000000000, [1382, 1384]), (0x40000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000, [1382, 1385]), (0x10, [1382, 1386]), (0x40000000000000000000000000000000, [1382, 1388]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1382, 1393]), (0x2000000000000000000000000000000000040000000000000000000000100000400000, [1383, 1384]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1383, 1385]), (0x1000000000000000000000000000000000000, [1383, 1387]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1384, 1385]), (0x400000000000000000000000000000000000000000000000000000000000000000000, [1384, 1388]), (0x1000000000000000000000000000000000000000000000000000000000000000000, [1384, 1389]), (0x10000000, [1384, 1390]), (0x400000000000040000000000001000010000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000, [1385, 1386]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1388]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1390]), (0x400000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1392]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1398]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1399]), (0x40000000000000000000000, [1386, 1387]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1387, 1388]), (0x1000000010000000000000000000, [1387, 1389]), (0x1000000000000000000000000000000, [1387, 1390]), (0x1000000000000000000000000000000000000000000000, [1387, 1392]), (0x40000000000000000000000000000000000000000000000000000000000010000000000040000, [1388, 1389]), (0x40000000000000000000, [1388, 1390]), (0x40000000000000000000000000000, [1388, 1396]), (0xbaebafbebfefb3ff3fbb3b6ffbabeebbebefefefffbeffafbffbffffdbffbffffefbffffbfcbeebffbfffefbffb7efefbaefafbbefbebaff2ebaab2e820f2e9a386ea7af2aaaef63, [1391]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1395]), (0x1000000, [1395, 1396])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs65 :
    Inputs 5443200000 840 403 1080000 2890365 0 1 need65 base65 gridL65 gridH65 panels65 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows65 : panels65.ok gridL65.out gridH65.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected65 : Needed14_65 :=
  bands doneL65 doneH65 inputs65 rows65
    (xs := needed14_65) (by decide +kernel)

end SunCheck14
end

-- Raster14R066
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL66 : Grid := ⟨7, 955, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 71, 74, 79, 80, 83, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 188, 191, 209, 223, 224, 242, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 431, 447, 449, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944]), [(7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 23, 24, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 63, 83, 89, 111, 127, 134, 167, 188, 215, 223, 224, 242, 251, 255, 279, 299, 377, 383, 399, 404, 447, 479, 485, 503, 511, 539, 559, 566, 639, 767, 839]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 63, 69, 71, 79, 80, 89, 95, 107, 111, 119, 127, 134, 139, 159, 161, 167, 179, 188, 209, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 539, 559, 566, 629, 639, 647, 671, 719, 767, 809, 863]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 34, 35, 39, 41, 44, 47, 55, 59, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 159, 161, 188, 191, 215, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 485, 503, 511, 539, 559, 566, 629, 639, 647, 671, 719, 755, 767, 863, 895, 944])], subDigits 0x400000000000000000000000000000000000000000000000040040000000000000001405f8000781fd00000000000431ff7ffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffebfa07fff87e02fffffffffffbce009000000000000000000000000000000000200000000000000000001000000000000000000000000000000000200000000000000000000000000000000000000000000001000000000000000000000000000000000000400000000000000001000000000000000000000000200000040040000000000000001405f8000781fd00000000000431ff6fffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffebfa07fff87e02fffffffffffbce008000000000000000000000000000000000200400000000000000000000000000000000000000000000000040240000000000000001405f8000781fd00000000000431ff7fffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffe 2356 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000040040000000000000001405f8000781fd00000000000431ff800⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL66 : gridL66.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH66 : Grid := ⟨11, 1397, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221]), [(10, [0, 165, 495, 990, 1155]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (6, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 203, 217, 273, 413, 441, 553, 833, 1113]), (5, [0, 5, 10, 15, 25, 30, 35, 55, 65, 75, 100, 115, 135, 155, 205, 235, 275, 315, 415, 475, 555, 955]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 319, 447])], subDigits 0x841cc308c06015eacb84aa08420ca82c0da2140cb439af0ad22301eb8788661952b87dd1fd4f48c52f7ccb18dfa512efd6dfe7bd6a99c56babe2798f297fff7bd77faac67effafffee5ec737bfcf32aceb5d7f779ebfff5ea2fee7aeffdafc68fbfffa9db5d8defbbef5bdfaddbfefbff7ffed6bdfffd6afa30ef6ffdfe78dfe55efbfffffffffbddfffffffeb3873b7feffbeeffebf7fffffffdfff7edffffffbbeefbdffffaffffffd7fbfffffffffabf7ffffffff7fddefffffffffffefddffffffffffffb7ffffffefffff7fffeffffffffefffffffffffeb9fffffffffffdfbfffffffefffffe7fffffffffffdfffffffbfffbfdffffffff7ff7fbfffffffefffafffffffffffffffdfffffffffffffffffffff7fffffffffffffffeff7ffffffffffdfefffffffffffffffffffffffffffbffffffffffffffffffffffffffefffffffffdfffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffffff7fffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 9084 0x40000000000000000000000000000000000000000000000008000000800000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000000040000000000000000000010000000000000000001200000000000000000000000000010000000001000000000000000000000000000404000000000000148000000000100000000000000010000000000100000004000000004000000000010000000400000001000000000001000000040000000400000001001000000000010000100040004401500000010000000148010041000540000000000000010400000000140240000810000044000100010014080000000000a25200401040005020000000000080410000000005008000000000022124000000400506200010000008948010001000151800000000002911400080044145240004014c02a8dc210281100148ce0405a220daa52404000c1115e62080c088801acc7021804208793904202871aaae77124cb8e422d473800b261202af49010ad3840dd78800868d020af11400091850955b6808d69c626f9dc214387110f79ce044c8c694abd34846b4e3577cee36b1f3c8c7bdef02264e76a5dfe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH66 : gridH66.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R066
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need66 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27648, 25, 7, 27, 1, 1, 22275, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base66 : Fin 14 → ℕ := ![1001, 29700, 17820, 1, 1, 27648, 2700, 3780, 540, 1, 1, 89100, 5940, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels66 : Panels := ⟨1, 540, 757245, [], subDigits 0x1 15732 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffdffffffffffffffffffffffffbffffff7fb7fffffffffffffffd7f40ffff0fc05fffffffffff79c0100000000000000000000000000000000000000000000, [1402, 1403, 1404, 1405, 1406, 1408, 1409, 1412]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1404, 1405, 1406, 1408, 1410, 1411, 1412]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1404, 1405, 1407, 1408, 1409, 1411, 1412]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1405, 1406, 1408, 1409, 1410, 1412]), (0x8008000000000000000280bf0000f03fa00000000000863fedfffffffffffffffffffffffffffffffffbff7ffffff, [1403, 1404, 1405, 1406, 1407, 1409, 1410, 1413]), (0x20000000000000000000000000000000000000000000, [1403, 1404, 1405, 1406, 1407, 1409, 1411, 1412, 1413]), (0x4000000000, [1403, 1404, 1405, 1406, 1408, 1409, 1410, 1412, 1413]), (0x8000000, [1404, 1405, 1406, 1407, 1408, 1410, 1411, 1414])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs66 :
    Inputs 5443200000 840 259 1080000 3205582 3 1 need66 base66 gridL66 gridH66 panels66 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows66 : panels66.ok gridL66.out gridH66.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected66 : Needed14_66 :=
  bands doneL66 doneH66 inputs66 rows66
    (xs := needed14_66) (by decide +kernel)

end SunCheck14
end

-- Raster14R067
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL67 : Grid := ⟨7, 1300, (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 143, 149, 159, 161, 167, 174, 188, 209, 215, 223, 224, 239, 251, 255, 269, 287, 299, 314, 319, 323, 349, 359, 377, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 566, 575, 599, 629, 639, 647, 674, 699, 719, 755, 767, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1259, 1279]), [(0, [0, 1, 3, 4, 5, 6, 7, 8, 11, 13, 15, 19, 20, 24, 27, 31, 34, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 79, 80, 89, 99, 111, 127, 134, 139, 149, 159, 174, 179, 188, 199, 223, 242, 251, 255, 269, 279, 287, 314, 319, 323, 349, 399, 404, 447, 511, 559, 566, 629, 639, 674, 699, 719, 767, 799, 895, 899, 944, 1119, 1133, 1199, 1259, 1279, 1295]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 39, 41, 44, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 104, 111, 119, 134, 139, 143, 149, 159, 161, 174, 188, 191, 215, 223, 224, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 449, 479, 485, 511, 524, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279])], subDigits 0x20000000000000000000a00020000800020000000808000040000000000000200000000000000000000200020000200040a08200020228200800200808268000a00000000008020000000820a20008000000000000004200200000808008200000000228200808000000200200000220000000008000000000000800020008000a080000082000002200202008008000002000000202202000000008002000000000000000282200000000002002200082002200000008000000000200008000000000088200202000000000002000000000bf5f7dfffdffd7dfffffdffff7d9ffff5fffffffffffdfffffffffdffdffffffffffdfffffdfbfffdffffffffffffffdfffdfddfdfff28000000000200008820000000000200200208000008020008800800000800028000820000000800200000200020000008000000200040a082000200202088082000080600008200000002082288000088200200000002008000002042002082082000200000080202200082975f7df7f9ffd75d77dfdffff7d97fff5ffffffffff7dfffff7fffdf5d7ffffff5ffdd7fffffb5ffdfffffdffff7fffdfffffddfddff0c82c924b2cb2c92430c964b2cb2c92cb24924b2c92492cb2d36db6d92536db6db6d249249249a49a6926924927927964926db6dffff68a08208260228a28828200808268208828008000800200800808a28028008000a00a28020204a00220200a008202202000202280288ff7f7ffffffdf7fffff7fdfff7df7fffdfffdfff77ffffffffffffff7dffbffdfffffffffffffdf7ddffdfdf7ff7dfffffdffff7fffff7ffffffffffffffffdffffffffffdffdffdf7fffffffffffffffffffffffffdffff5dffffffffffffffffdffffffffffffffffffffff7dfffffdfffffff7dffdfffffffffffffffdffffdf7dffffffffdf7fffff7dffffffdffdfdfffff7fffffdfffdffdffdffffffffff7bf5f7dffddfddfdff7ffdff7f7f9fff77f7ff7fffffffffffffffdd7fdfff7ffffffffffdfffbdffdfffff7ff7ffddfffffffdd7fff7f7fffffffffdffffffffffffffffffffdffffffff7fffdfff7fff7f7ffffbfffffffffffffdff7ffdfffffdffffffffff7ffffffffffbf5f7dfffdffd7dfffffdffff7d97fff7ffffffff7f7fffffffff7dffdffffffffffffffffffbffffffffffffffffffffffdfddfdfffffffffffffffffffffd7ffffffffffffffffffdffffffffff7ffffffffffffff7ffffffffffff8 1836 0x2000000080000000000000000000000000000000000000000000000000000009b5d34d34936f34d34d34934d349b4d3cfb4d34d3cd34dbcd249a6924d2492492692d96d96db2596dbe79edb6da65a22926b2492008a64224b2c96cb0cb2cb24b6cb24b6c924324b2492cb2cb24b2db6d965b0db6db6db6d84924924d869061a61a49279a5dd6d96db6dfffd2482c924b2cb2c92cb2c964b2cb2cb2cb24b2cb2c92c92cb2db6db6d925b6db6db6da49249249249a4926924925927964926db6e0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL67 : gridL67.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH67 : Grid := ⟨12, 1818, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 71, 79, 83, 89, 95, 104, 111, 119, 125, 139, 143, 159, 167, 179, 191, 209, 223, 239, 251, 279, 287, 314, 319, 335, 359, 419, 447, 479, 503, 559, 575, 629, 671, 719, 839, 959, 1007, 1119, 1259, 1343]), [(5, [0, 256, 384]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287, 1573]), (2, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287, 1617]), (6, [0, 25, 50, 75, 125, 150, 175, 275, 325, 375, 500, 575, 675, 1025, 1175, 1375]), (8, [0, 7, 21, 28, 49, 63, 105, 133, 168, 217, 273, 343, 441, 553, 693, 1113, 1393]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529, 1573, 1639, 1749])], addDigits 0x20400000000010004004000000000000000000000000000000000000000080020400000000000810000800000000000000000000000000000000000000000000000000000004002020800002000820000000000000000080082080000000082000020800102c020000209040800000000000001040004021000000000008200000000a00220020008008228340808a0400082002400810106002810c208800000a08000020008020008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020620a28b2a12eb2c8209e7b3ba28028a20a28ba426a82e3b9b6c9aca259e826bd2fe2da32b2aa60aaea28a6cba82acc28ae4823aa89ba2290ace29bab3aca8ba2e36db08a63aab8eab8ab28ae862eb2ba4cf2aa2ea752ed9ef7adaa9a2ab6ba68bac3b9ba9b2882592ea63a2f220a697289aaa2eebeaaebafa3ff2dbbeb298ef87abeeb2e8edbaea78b0bb6d9a8a6cbaba64a29e6b72aaaaa2caafbf8baeb2abeeb67beae7bbace29a7bbafba9e29aacbaaaadabda7cfabbeae2cbfefbfbaabacb6fb6bbeeeefb6ea7e26faefffdbacbecaafaeb3bcbeab6ebffaaebf8babaebabfbecaecf3bebeb2faafb7dbefbe9beef6fbbfbefb2cbafbaaaafb3af6bbbef2bafab6feeefadfeeb6bbaeafdaefbefb7ebaebfbbe7baff6daafbfeb6fffffbdafebeafefbf9b2ebebbeffbdbedeebaefdfbf3fbebbefa6fb6fbebffefbffafbabfbffabffeaafbbeb6fbabebbbeffbbbaafebfefbeafffebfbfeb7ffeffafaeefffffebeffffb2ebeffefbafbffbefbeffbcfefffefaefebfaffaffbfbedbefbfefeffeef6ffeffefeeeffebefabfbfebefbeabeffffff9bfafeebafb6bbeeffefbffaffaffbffecfebbefbfdbfffafffffaffaffefaeffffbeffefa6eefebfffefbefbeffafbedbefaeaffefefeafffbbffffffefbfefffaeefeffafbfffeffaffefbfeaf9fbdfefffffefbeffefbfffebfeebbffeffeffefeefffffefaffbfefffaffbfabffffbbeefbfffffefbffffffeefefbeffbfbeeeeffefbbfffffffbfffefbeffefbefbffbffffebefbffbfafbffffbbfafbefffefeffffffbfbeffffffff6fbeffabfffbeffffbfefeffbffeffeffffbffbffaffbfefffbeffeffbfffffffbfffeffeffefbffbeffefbfffaebffbffbfffffbfffffbbfffffeffffbeffffbefaefbeffefbeffeffffbfbbefbaffffbeffefbfffeffffffffbffffbfefefefffffffbbfffffbfffffbffbffffffffffffffbefbeffffffffffbfffffbefffffefbfebefbeffffbffbfffbefffbffbfffffbefbffffffffffffffffffefbffffffffbffeffbffbeeffffeffeffffffefffbffbfffefbffbeffeffffbfbffffefffffffffffbffeffffffffffffffeffeffeffefbefbfffefbffbfffeffefffffffffffbffefffffffffffefffdfffffffeffefffffefbfefeffeefeffefffffffffffffbffffffffbfffffffffffffffefbffbfffffffffffbefbfffffffffeffffbffffffeffeffffbeffffffffffffffffbffffffffffffffbfffffbfffffbfffffbfffffffffeffbfbfffffffffefffffeffffffffefbfffffbffbfefefbfffffbfffffffffffbffbffbfffffffffffffffffffffefffffffbffbfffeffffbfffefffffffffffeffafbfffefffffffbffffffffffffffffffffffffefffffbfffefefffffefffffeffffbfffeffffffffffffffffffffffffffffbbfbffffffffffffefffffefbffffffefbfffefffffffffffffffffffffffffffffffbffffffefffffffffffffbbfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffbefbffffffffffffffffffefffffffbfffffffffefffffffffffefffffeffefffffffbefbfffffffffefffffffffffffffffffffffefffffffffffffbffffffffbfffefffffeffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffeffffffffffbfffffffffffffffefffffffbfffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffbffffffefffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffbffffffffffffffbfffffbfffffffffeffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffeffffffffffffffffffffffffffffbffbfffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffefffffffbfffefffffefffffffffffffffffffffffefffeffffeffffbfffffffffefffffffffffeffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffeffefffffffffffffbffffffefffffffbffbefffffffffffffffffefbffffffeffffffffeffffffffefbefbfffefbffffffffffffffbffffffffffffffbffffdfffffffeffffffffffbfffffbffffffefbffbffffffefffffbffffbffffffffffdbfffffffffffffffffbffbeffffbfffefffffffffffefffffffffffffffeffffffffffefffffffffffefffffefffffbffefffffffffffefffffeffefffffffffffffffeffffedffefeffaffffbeffffbbdfeefffbffffffefffffeffefbffbffffcfffffffefffffeff6fbafffffffffebffbedffffedbedffff7efebf3fbffbefbedfeffffbffbfffefbffffffefbeffefbfdfffb6ffeffedbfff6efbffefbefb7ffbdfffbffbefffdfefb6bfeffffbbff7fbfdffcbbffefff7feff6ffbfbefbff9fffbdfafbf9feefadfaff63baffbfbefa7dbedfecafffefffdfeff6ff2eaefbdf9fdbedfedbfffefb3db6bb2ebebb7ebefa7dff9f2ebfdb6bf68d8fb7ab2eaad3ef96d3a9b68b7fb4ab80a6de30b29baf368d6cb69b3ba28a29bcdb6c021b28e2f369a42a29b0c3edb8c3e1c09a64b0f82583983d32d98cb68a2d901a02028 2232 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH67 : gridH67.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R067
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need67 : Fin 14 → ℕ := ![143, 1925, 891, 1, 1, 27648, 25, 1, 189, 1, 1, 22275, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base67 : Fin 14 → ℕ := ![61776, 1925, 14256, 1, 1, 27648, 10800, 1, 3024, 432, 1, 22275, 4752, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels67 : Panels := ⟨1, 432, 3900, [], subDigits 0x8 18216 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000, [9, 10, 11, 12, 13, 15, 16, 20, 25]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 13, 16, 20, 21, 25, 27]), (0x935d34d34934d34d34d34934d34934d34d34d34d34d34d34d24924924d2492492492596d96db25965965965b65865820924924920000, [9, 10, 13, 14, 15, 17, 18, 22]), (0x80400000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000, [9, 11, 12, 13, 15, 16, 17, 18, 20]), (0x400002000000002000000000000400000000000000000000000000000000000000000000000040000000000000000000000000000000, [9, 11, 12, 13, 15, 17, 18, 20, 28]), (0x80000000000000000000000000000000000000000000000000000000200008000000008049249000000000, [9, 11, 12, 14, 15, 18, 19, 22]), (0x2000000000000000000000000000000000000000000000000000, [9, 11, 12, 15, 16, 17, 18, 25, 28]), (0x8000000000000000000000000000000, [9, 11, 12, 16, 17, 18, 20, 24, 25]), (0x2000000000000000000000000000000000000000000000000000000000000000000, [9, 11, 13, 15, 18, 19, 22, 26]), (0x2000000000000000000000000000000000000000000000000000000000000000, [9, 12, 13, 15, 16, 18, 20, 23]), (0x2000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 13, 15, 18, 19, 20, 23, 28]), (0x80000000000000000000000000000000000000000000000200008008000000000000000000, [9, 13, 14, 15, 17, 18, 20, 22]), (0x200000000000000000, [9, 13, 14, 16, 18, 20, 21, 22, 23, 25]), (0x200000000000000000000000000000000000, [9, 13, 14, 18, 20, 22, 25, 27]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 13, 14, 17, 18, 20, 21]), (0x2002000000000000000000000000000, [10, 11, 12, 13, 14, 17, 18, 20, 21, 23]), (0x8080000000000000000000080000000000000000000000000000000200000000000000000000000000000000000000000000000000, [10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 28]), (0x2000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 17, 18, 21, 25]), (0x2000000080000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 17, 19, 24]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 18, 19, 21, 25]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 14, 16, 17, 18, 21, 23, 25]), (0x2000000000000, [10, 12, 13, 14, 16, 17, 18, 19, 21]), (0x2000000000, [10, 12, 13, 14, 16, 17, 18, 21, 22, 27]), (0x2000000000000000000000000000000000000000, [10, 12, 13, 14, 16, 17, 20, 21, 27]), (0x200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 12, 13, 17, 18, 19, 20, 21, 23]), (0x80000000000000000000000000000000000080080000000000000000000002, [10, 12, 14, 15, 17, 18, 19, 21, 23]), (0x80000000000000000000000000000000000000000000000000000, [10, 12, 14, 18, 19, 20, 21, 22, 25, 29]), (0x2000000000000000000000000000000000000000200000000000000, [10, 13, 14, 15, 18, 19, 21, 22, 27]), (0x8000000000000000000000000000, [10, 13, 14, 16, 18, 19, 21, 26, 27]), (0x8200000000000000000000000000000000000000000000000008000080000000000000000000000000000000000200, [11, 12, 13, 14, 15, 16, 17, 18, 19, 20]), (0x200000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 16, 17, 21, 22, 24, 26]), (0x2000000000000000000000000000000000000000000082000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 18, 19, 22, 27]), (0x400000000000000000000000000000000000000000000000, [11, 12, 13, 14, 16, 17, 18, 21, 22, 25]), (0x2000000000000000000000000000000000, [11, 12, 13, 14, 18, 19, 20, 22, 27]), (0x200000000000000000200000000000000000000000000200000000000000000000000000000000000000000000002200000, [11, 12, 13, 15, 17, 18, 19, 20, 28]), (0x80000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 15, 17, 18, 20, 21, 28]), (0x80000000000, [11, 12, 13, 16, 17, 18, 19, 22, 23, 24]), (0x80000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 16, 18, 23, 24, 25, 28]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 16, 18, 21, 22, 25]), (0x402492490c904104104944b2490492410490492412490432536514510532594516d04124904904104104104125105944104d945dd75, [11, 12, 14, 15, 17, 18, 19, 22]), (0x8000080000000000000000000000000000000000000000000, [11, 12, 14, 15, 17, 18, 19, 22, 24]), (0x200000000000000000080000000000000000000000000000000000000080000200080002000000000080000, [11, 12, 14, 15, 17, 18, 22, 25]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 17, 19, 22, 24, 26]), (0x8000000000000000000000000000000000080000000000000000, [11, 12, 14, 17, 18, 21, 25, 28]), (0x80000000000000000000000000000000000000000000000000000000000, [11, 12, 16, 17, 18, 19, 22, 24, 25]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 13, 14, 16, 17, 21, 24, 28]), (0x200000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000, [11, 13, 15, 16, 17, 18, 19, 20, 24]), (0x2000, [11, 13, 15, 16, 17, 21, 24, 28, 29]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 13, 15, 17, 19, 20, 24, 28]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 13, 16, 18, 20, 23, 24, 25]), (0x2000000000000000000000, [11, 13, 16, 20, 21, 24, 25, 26]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 15, 16, 17, 19, 20, 24, 26, 27]), (0x200000008000000000000000000000000000000000000000000000000000000, [11, 16, 17, 19, 22, 23, 24, 27, 28]), (0x8, [12, 13, 14, 18, 20, 21, 22, 25, 27]), (0x200000000, [12, 13, 15, 16, 17, 18, 19, 20, 23]), (0x200000000000008000080000000000002000000000000000002000000000000000000000080, [12, 13, 15, 16, 18, 19, 20, 21, 23, 25]), (0x8000000000000000000000000000000000000000, [12, 13, 15, 16, 19, 20, 23, 24, 25, 26]), (0x8000000000000000000000000000000000000000000000000000000000000000000, [12, 13, 16, 18, 20, 21, 25, 29]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [12, 14, 17, 18, 20, 21, 22, 25, 27]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [12, 16, 17, 18, 20, 21, 25, 27, 28])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs67 :
    Inputs 5443200000 840 139 1080000 2467246 3 0 need67 base67 gridL67 gridH67 panels67 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows67 : panels67.ok gridL67.out gridH67.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected67 : Needed14_67 :=
  bands doneL67 doneH67 inputs67 rows67
    (xs := needed14_67) (by decide +kernel)

end SunCheck14
end

-- Raster14R068
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL68 : Grid := ⟨9, 1222, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 119, 127, 134, 139, 143, 149, 159, 167, 174, 179, 188, 191, 199, 209, 223, 224, 251, 255, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 479, 503, 524, 539, 559, 566, 575, 639, 671, 674, 699, 767, 799, 863, 895]), [(0, [0, 275, 550, 825]), (9, [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 14, 17, 29, 35, 39, 74, 143, 242, 255, 335, 359, 383, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 566, 575, 629, 639, 647, 671, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 99, 104, 111, 127, 134, 139, 143, 159, 174, 199, 209, 223, 224, 242, 255, 279, 287, 299, 319, 349, 447, 511, 524, 559, 639, 699, 799, 895]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 53, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 269, 287, 314, 319, 323, 359, 377, 404, 419, 431, 447, 485, 539, 566, 575, 647, 671, 719, 863, 944, 1007, 1079])], subDigits 0x200000000023ffffff7b200000000000020e0003ff77f5df5d77f7f77f77ff77d75ffff77fffffffffffdffffffffffdf7ffffff75ffddffffffffd7fffdff7f7fffffffffdfffffdffdff7ffddf7dfff7d77ff7df77d7dfffff7fffffffffff5fffffdf7df5f7ffffff7dfffdffffff7ff4200a00200000000000200208200208008020000000200000000000020020000000000800000000208200000000000000000000008003dff5ffdf7fffffffffdffdf7dffdf7ff7fdfffffffdfffffdffffffdffdffffffffff7ff7fffffdf7df7ffffffffffffffffffff7ffc200800200000000000000208000008000000000000000000000000020020000000000800000000008000000000000000000000000003dff7ffdf7ffffffffffffdf7fffff7ff7ffffffffffffffffffffffdffdffffffffff7ffffffffdf7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00020084dffffffffffffdf1fffe00880a20a28808288088208828a00008800000000000a0000020820a080000008a0002000000800c 7416 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL68 : gridL68.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH68 : Grid := ⟨12, 1624, (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309]), [(5, [0, 256, 384, 1536]), (2, [0, 231, 693, 924, 1617]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (6, [0, 25, 50, 75, 125, 150, 175, 275, 325, 375, 500, 575, 675, 1025, 1175, 1375]), (9, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 1001, 1113, 1253, 1337]), (8, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799, 1119, 1399, 1599])], addDigits 0x208900820a000a402e82102080a18082002800184880060c088900100901024008000000000000000000020120800804004a09000a008210000800004000a8848100800028f01048030820108800884208182120008000800800a00260a20308021800a8800c828808044b088002212234242000288201081100e0200968801a0610e0668180008000308680081a0808a00aa8300a2e004a2c00880d12082418024800b02b820880b49828a1682e9209291ac0088b89a98a9860524062a2091282e85c3a1a028a822800c82490ca288cf000206022808bb080a24c0eadbca60a20800020608a0e228a2aaac374ae00286293c9c28b4990ea28a06a09849a6a12c02a80ca28921968380820a0282f027a28a08b8886a98c0aa8b0b01b2282ca388afa4e8723283a89a4aa3a88a28e8ea48bc9b08a26aab878ba28608b486d8acb6aaa8b24668a80b28960828808aa88289ba8a8a24ae092888a82f86a93cb8c9a3c2eaa88cfae8b28988b28aa8a0886eae8e26aa0c28a2ca2982ce98aef3e19ade888499a8a28f2ea6bb2ba0caa98caaac8a836982eb09a2aa20baeb2a297aaf808ba8aa09aeceb9a8aacfb2faabbeba189daa6befba8fa8aeabadaaabe9a3cb4bb68acaf1faadafdb2e9612e0eecb0cafaba87a9d62a3eac6a2b2a8f281a0868aa6b6bba9e68aecaaab2ca6aab9baca2b7a88e8aaa93cb2aeacbfd7afbff82ebbea0eaaca2caafb68b2dbacbadfafaebbbeae6b2af2f8683e8aa99a9a2ab6faa8de9aea82aabcee7aaa92ea2daac9eeaabb9abacabaa2ae6eaedefe9a9a2cbabf6ba6ebfffe0bac869b7c8bb9eab6bbaebbfaacaefba7eefbaeb6ebabba5b68f6ea6afbcbebaeeafeaabba1bfbae8be09ebeedeadbaea28b3fbee22fbbfb2ffb6eedfbabbeeeab29a2eeec878a7bbafa3fbacafd3eaf7caedaeeeaaf6af2fba8a3cbafbabbe8babbe6ae9eeeee6fadaeababbe8beaa2eafeb2caafb6aeeeb2bbaeb6bbaebe3a7ff2ef6bdafa7ffafbefbe8b2f9affedf2cfa1aeaf6daabbf9becb2bbefffeaac8e8caea6aeebafca7fbefb2eaafbbcfaeb7fb3fbe8abcebdbeafeabefbeeff9fafb2ebfa9ffefebebeecfefaefaecbbfbeeae9faffec8afb2ea6fbefbeebbfb2faefbedeaca27babbfebefa2fbebbfffe2fefbfbbefbe7fede6bdabbfff7fa3ebffeaabbcbeeb6cabfbfefebb7ffafbbfbbcbffbbceefb6ffaebfbbfda6ffe7baeb7fbedaefb6fbeeebaba8ba8beabeae2fb7de2fababfffffa3ff2fbeffe6fef9eff79befaedf3fbeefaff6eafcf2fbebbaabafbfabfeffffedbedfa9bafb6fb3ebafbbbbeffbdeadbeebbfbeebc9be9febbaebffaefbe8feeb3dbedbfdbffcebfffeefff9b6ebefbffaeebffff9beaffefefbaaf3bfabbffbffb6fbfbfffbedffffffbfffbffedbfeb6cfeebefaeeffebedbebbffb2fbbeaaffafbedfefbffbef2effefaeabebffeaefbb8aeffbcb7ebefbfdf7fbbfbefbbbfefaefb2ffffbaefe8fefbeffffebffbebfff6fb6fbeeffebeffffbefbbffefffffffb7faedffbfeffeeb3bbefb7df6ffedfeebffffffefffbfeff6ffeffffffdfeefaffaebeffffe6ffebfeffefbeebfebebbbbbeff6efeeb7fb2ffefafff6fbffffcbbfbafeeebfffefbbfbeffefbeffffbefbffbffbbfeeffefbebfeafeabebfefbefffebffbfebfff6fbaebefbe9baefbfbefa7fbbfafefffffefeffeffefbbaffbbffbfffeefeea6fffefeffefbefbefb6ffefbfffefbedbefbffbefbeff6fbfffefbfffedbffbefffdbe3fffbffaefbbefedbf8bfdfefbafbbfbffbefafffeffffbbffbfbbffffb7fbeeffefefeefbeff2ffffbefefff7fbecb6fb7ffeffffbeff7dffefefbfcfffbedf7fbffbffb2deafb6fffdffbbafefdbeefeff6fbeebafbeebeebfe8fb9bfb7fb6feeffbffeffeebfdfefbebefffbffafefefadeafbeffadbefbffbe3badbeeeffbbdbefeffbfff2fbedfeebbfbace3fbfcafabfdfefbfef6ffefaaafbffefbbbbfdbafbbaeefeedffffbdbbfbfff3bb7fbeff6efecf2f3efff9bafb6fb3bfefbafbefbedbecbbfbefb6fb6eb7936bfeff6c8699efbfdb7ab2eb3faefb6ffecaec91faefb2fa3fbfee6cfedfecafe9b9f3dbbfb6fb3ffeeffcfeeffc9ebb3ebfa96fbbee6fbede7efbebeff3dbebb6dbfffefffcfffb7fb7ddfaef6f6ff6ba7ff7dffdfedbedbefffff4dbefbadfedbeeafdbbbbbdbfff2bbebbfc76efecbfebceb3efaebbeb2ba6cfaeaadb6d36cb6ab3bb3bbe7278beeaadb6cbecb79f2ff2beab765bedf3cb65be8b7c7673a8f65f6daaefafa6db5db7ca6efabb6fa4cfefbbca3d9beb28a7f36fae4f2ee27b6aafd9cfb28a3cf2faa5fe6b6da6c8f1b8b90ab27a2d264e3e3658e8ac5fdda4b925921a2c3eeb65aec9d122eb08b37348a28e6cb65ae488fd3ebbfb6386972aea5a6eee19cba3899ab64329f6fae4b0ceec9caf3ab45b2db6f70bff4b7daa9b4936af15a67127b7ef1534cbec929b6a925909a67a0c724248a69809a09900229220b6402020cae9b0ca08940100a21228800208908224a208051218012 2408 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH68 : gridH68.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R068
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need68 : Fin 14 → ℕ := ![143, 275, 6237, 1, 1, 27648, 25, 1, 27, 7, 1, 22275, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base68 : Fin 14 → ℕ := ![61776, 275, 99792, 1, 1, 27648, 10800, 1, 432, 3024, 1, 22275, 4752, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels68 : Panels := ⟨1, 432, 1222, [], subDigits 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000001fffffffffffffffffffffffffffff000003fffffffffffffff7fffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 15132 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]), (0x20000000000000000000000020008020800202200200220a080000200000000000080000000000820000002080008000000002, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24]), (0x117fffffffff7ff7c77ff00020200082200000020000000200002000000000000000000000000000000000200000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26]), (0x80000080000000008000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25]), (0x80000000000000000000000080000000000000080000000000000000000000000000000000000080000000000000000000002000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27]), (0x80000000000000000000000200000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27]), (0x2000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27]), (0x80000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27]), (0x2000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27]), (0xf7fd7fd6c80000000000000180007ddddd77d75dfdf5dfddf7ddf5d77ff5dffffffffdffd7fffff7df7d7dffffffdd7ff77fffffdff5, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 27]), (0x80000000008, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 28]), (0x80200080000000000000082000002000000000000000000000000008008000000000200000000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 26, 27])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs68 :
    Inputs 5443200000 840 19 1080000 2639260 1 0 need68 base68 gridL68 gridH68 panels68 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows68 : panels68.ok gridL68.out gridH68.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected68 : Needed14_68 :=
  bands doneL68 doneH68 inputs68 rows68
    (xs := needed14_68) (by decide +kernel)

end SunCheck14
end

-- Raster14R069
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL69 : Grid := ⟨9, 1222, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 104, 107, 111, 127, 134, 139, 143, 149, 159, 167, 174, 179, 188, 191, 199, 209, 215, 224, 239, 251, 255, 287, 314, 319, 323, 335, 349, 383, 399, 404, 449, 479, 503, 524, 539, 559, 566, 575, 629, 639, 674, 699, 839]), [(9, [0, 275, 550, 825]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 95, 99, 104, 111, 119, 127, 139, 159, 174, 199, 223, 255, 279, 319, 383]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 111, 119, 125, 134, 159, 179, 188, 209, 215, 223, 239, 242, 255, 269, 287, 314, 359, 404, 419, 485, 503, 639, 671]), (0, [0, 1, 2, 4, 5, 6, 13, 14, 24, 31, 34, 35, 49, 53, 55, 59, 62, 63, 74, 80, 95, 104, 125, 134, 143, 161, 174, 188, 191, 209, 223, 239, 242, 251, 255, 279, 299, 314, 335, 349, 359, 377, 383, 399, 404, 431, 449, 479, 485, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214])], subDigits 0x492492490000000000000000000000000800000000000000000000000000000000000000000000000000000000000000800000000000000000004 9724 0x3ffffdffffffffffff7fdffff5ffffffffddfff7fffffffffffffffffffd7ffffffffffff7ffff7ff7fdff7f7ffff75dfdd7b6db60000000000000000000008000000200000000220008000000000000000000020000000000000800008008000080000008a2022808001ffffffffdf7dfff7fdfdff7dffff7ff7fffffffffdf7ffffff7dfdfffffffff7fffffffffff77fffdf5ff7df7ff75f7ff5d7fffff7fdfdffffffdf7dfff7fdfdf77dffffdff7fffffdfffdf7ffffff7dfdf7fffffff7fffffffffff7ffffdf5ff7df7fff5f7ffff7fffbe5b5fffc000020820008020208820000a00800000220028800000082020800000028000000000008800028a088208808a0808a2822849a4bffffffffff7dfff7fdfdff7ffffffff7fffffffffd77ffffff7dfdffffffffdffffffffffff7ffffd77f77ff77ff5f7f7ff7dd7ff7fd2690000000800008000208000000a00000000200028800000082000820000020000000000008800028a088008808a0808a2822849a49fffc000000000000000008000000200000000220008000000000000000000020000000000000800008008000080000008a2022808001fffffffffffffffffffdf7ffffffdffffffffddffdffffffff800000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL69 : gridL69.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH69 : Grid := ⟨11, 1624, (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529]), [(5, [0, 256, 384, 1536]), (11, [0, 231, 693, 924]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (7, [0, 25, 50, 75, 125, 150, 175, 275, 325, 375, 500, 575, 675, 1025, 1175, 1375]), (4, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 1001, 1113, 1253, 1337]), (8, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799, 1119, 1399, 1599])], addDigits 0x20040b140420010281081c5004214203034241240291041107000241241460053a00600103a4141443a309bc123d24108100490544844336565c88100c40923a08573914182127c51da5aa4110505db01744701655223954559e230cd55937f20d70c641443845c552ed8a05261fde6125f105a4fa8148544987d36fb41f5a45374567dd4b3adbdb0eeac5a7f11fae34ac15445deebf7e74d0fc5dedec4de76f1d99f6cc8cff75474fcdb9f335d7f1afdd5bbf3ff6add05db8d7fddfd9effeeef76dfbfb45bfec77e2fbdffffebc943fd5bdefd9fff395377baf77fdffbeadfb777d25ebd357fffe7c0ff424faa3bdf5b927f3273aeeffbdfbeefc971dd3bd07575f3a7e3f6b7f787ff9ffaf3ef1f3fef389bedfdc757f5a7fbe87e7dc7e7eeb6de6eb3f6fbbff7fffefbfffadb7dfeca77fb9fe7a7ffde7679cbdffff7fcd7fffdd7ff9267f75ffb9fb7ff7abdefdf3efdffeff5f8dedb7faf7daffe1eef7cfff779dfcffffbfdf7bfdfffbd5ffafbfe8e5fefbf5d8bda967bb7ffcedb7ceed43bfcfebf7cb5fb7778b17b2fbf2af2fdffefdef97ffdfbdef27ffdf3ffbf77efeefb7fffdbfefeedffb33ccfff67ee9fb77eaef6e9ff7f7afbedbd7f7b9ff65ffaff7773f76fff99df7fdbfeae4ff6a7f53f9e2ffae77e5ffef7ffdff667feff7fffecef6ffffa7ffebff7ff79dfedd77d5e9fbf9fffff3ff65f7d5fffbfbf0f5bffceee7ff7afdbad3feddf6feedfff7e7ff7dceff4ff5fefefcf273bbffdfdffffdeef66f3d7f9fbdffdfffe8fb6efffdfffffffefefff7fefffffeedcd5ffffffbfdeffeff7dfa5fbfff77f77b73ef9f8727f7e38fe5e7bfff77fff763ecf6d6fc3f3efffff7678febfff667fffff7fbf31bcefffff5f10fff5fbfedfddb4fffd776ef33bebefbefbb6ffffbfeee76fffdfbcc7ef6efbfff9efff67efde7dfd5df776fbffbdbf5dfdeeed9bfe1fff97bdffefe6f7dfdffa79b96bfccfbfedb6f7ffdb5fef5dcbdebfefdf7df2dfbb7fff6fbffcd7ffffffb5fd6cd976efedf73affff9cfffbeb7bfff7ffffdbbbedd557feeddb7f7dfff778efffffeddfa777f9bf23dfdbf5dfffd3ffa7ffbdaffbbf79eff6cf7bfff6ffbfb757efefffff6dfeff37fffff6eeffffff7f3ffeffcffffff7daffeff7ff6dff5dfeffcefdff9fd35beeedffdbffef6fdffffdaafef9ffffefbdffdffff3dffbcedefdfd77fefbffbffefb6ffff7d7ffbfff7dbdfedbeefefffffffffffbffff3dff5efe7bfffff7deffefbfe7fd6f7ffffefddfcb7ffffadfffffffdfffd7deffffffff7ffffffe7dddfefe7ffff7ffeffadfedfffefff7ffeffffffdffffffffffdfbfbf5ffffdfffbffdff6bff5ff7ffffffffffdffffffffffefffdffdeff7ff7fffffffffffdeffef7ffff7ffbffffffdfeefffdfffbbfffffffffeffffffffffffdffffffff3fff7fffffffffffeffbffe6fffffffffffdffffffffdfff7ffffffbdfffffbfff7f7ff4fdffffffbffffffffffbffffffffffffffffffffffffffffffffdfffff7ffefffffffffffffffb6ffff7ffffffffffffffff7fffffefdfdff76dffffffffffeffffffffffeffeffdffffedffffffffffffdfdffff7ffffffffffffffbffffffffffffeffffffef7ffffffff9fffdfff7effffffffffff7fffffffffff7ff77f7bffffffffffdb7effffffffffffffffdf9fffffe3fffdff7ffffdfffffffdfffffffedfffffe7fffffff3ffff7ffe5fb5ff3febfffcf7f7f6f7ebffefffffffffffdffffffffbddfefdffffffdbbfdffffffffffffffdff7fff7ffffffcfffffffffff7fdb7f7ffffbffff7ffbf7ffdfffb7ffbfffff3fffeffffdffe7ffffffffbffd7fff65e7df7fcf5fffefffffb7cffffd7ffeffff5fdbbefffcdfdf7f9df7ffff7f76fff5dd7efffbfffefb7fdbf9f7dffffffffdfff7ff7fffeffdffdff7fffffe6fbedfcfbb5fdff7fdfffecf7fffffff7fdebfffbbfb1fffaeeffffdff777f7b7fffdfdd76ffefb73fdd7bdffecb7fff7fbfffd7bfbfeffdbb7ffffbbfefebee7fdfbff7fbfffdeba7d79efdbeffedffffe55f857e3dffdda6eddfd2fdbd7dfef7ff3febf7e37bdefedff9a727bdcbb779fbdff6479b6bf7f8f7fdfefb1f27ed3efbd1f7f9fea7cdfddffd2ef8b5cbeaaf1f85dacd2ffad6ffffdf7f6e41bdef3f94eafb7b7a5f86e7096afaa39d9db3edda21a0d3e4bd760fff59d953772cedd2069fbdde43b6d13e887fb436a533eeeaef768125718ca463875b402db4bf327181d3a709a727b1414eb40e4d2037fd3f8207c2296de69a9c8e1a09c20522604348a0454632221506d328588916452320028231ac02017285f093600890720d8a1127819022681000644bb0000cb0004 992 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH69 : gridH69.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R069
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need69 : Fin 14 → ℕ := ![143, 11, 22275, 1, 7, 27648, 1, 25, 27, 1, 1, 6237, 275, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base69 : Fin 14 → ℕ := ![61776, 4752, 22275, 1, 3024, 27648, 1, 10800, 432, 1, 1, 99792, 275, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels69 : Panels := ⟨1, 432, 3666, [], subDigits 0x1 14552 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000000000000000000008000000020000000000000000000000000000000000000000000000000000000000000, [8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000, [8, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x2000000080000000080000000000000000000000000000000000000000000000000000000000000000000000000, [8, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x8000008000200000000200000000000000000000008000000000000000000000000000000000000000000000000000008000, [9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0xfffff7df7ffdff7f7ddf7fffd7fdffffff77ff5dffffffdf7f7df7fffff5fffffffffffddffff5d7ddf7ddfdd7dfdd75f75ed96d0000, [9, 10, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x8000000000000008000000000000000000000000000000000000002000000000000000000000008000000000000000000000000, [9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x200002000000000000000000000000000200000000800000000000000000000002000008200200200028200002000002000000, [9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x8000000000000000000000000000000000000000000000000000000, [9, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x80000000000000000000000000000, [9, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x104920000, [9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32]), (0x200000000000000000000000000000000000000000000000000000000, [9, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x200000000000000000000000000000000000000000000000000000000000000200000000000000000000, [9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]), (0x200000000000000000000800000000000000000200200002000000200008a00000365b, [11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x200000000000000000000288000000000080, [14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x20004924, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs69 :
    Inputs 5443200000 840 283 1080000 3283350 3 0 need69 base69 gridL69 gridH69 panels69 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows69 : panels69.ok gridL69.out gridH69.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected69 : Needed14_69 :=
  bands doneL69 doneH69 inputs69 rows69
    (xs := needed14_69) (by decide +kernel)

end SunCheck14
end

-- Raster14R072
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL72 : Grid := ⟨9, 1060, (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 47, 53, 59, 62, 63, 69, 71, 79, 80, 83, 89, 104, 111, 127, 134, 139, 143, 159, 161, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 575, 629, 639, 647, 719, 755, 767, 809, 839, 863, 895, 944, 959, 1023]), [(9, [0, 275, 550, 825]), (0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 34, 39, 41, 44, 47, 49, 62, 63, 69, 74, 80, 83, 89, 95, 104, 111, 125, 134, 174, 188, 199, 215, 224, 242, 314, 377, 404, 447, 485, 524, 539, 566, 629, 674, 699, 809, 863, 899, 944, 971]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 127, 149, 159, 174, 188, 199, 209, 223, 242, 255, 279, 314, 319, 639, 671]), (3, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 111, 125, 127, 139, 143, 159, 161, 174, 191, 209, 215, 223, 224, 255, 299, 319, 323, 335, 349, 359, 399, 404, 447, 479, 559, 566, 629, 639, 647, 671, 674, 699, 767, 799, 809])], subDigits 0x1 8916 0xfffefffffbffefffffffffeffffffffffffffffffffffffffffffffffffbeffbfffffffbffffffffffffffffffffffffeffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffaffbfbfffffbffbefffffffffffbfffffffffffbffffffffefffffbffefffffffffeffffffffffffffffffffffffffffffffffffbeffbfffffffbffffffffffffffffffffffffeffeffffffff000000000000000000000000000000000000000000000004000000010000000500404000004004100000000000400000000000400000000100000400100000000010000000000000000000000000000000000004100400000004000000000000000000000000100100000001000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL72 : gridL72.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH72 : Grid := ⟨12, 1513, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 253, 264, 319, 385, 429, 451, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309]), [(7, [0, 256, 384]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495]), (12, [0, 143, 286, 429, 572, 858, 1001, 1144, 1287]), (6, [0, 25, 50, 75, 125, 150, 175, 275, 325, 375, 500, 575, 675]), (8, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799, 1119])], addDigits 0x1515040501104010550451104150114515055455045114504411001455505401545154010455444105151401054551504505155541154154154555455551454515555555455545144545155441455455544545555451155554114555555555455555515051555545544555555555555555515155451555555555555555555555555555555555515555555555555555555555555555155155555155555555551555555555555555155555555545551555555555555555555555555545555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555455555555555555555555555555555555555555555545555455555555555551555555155555455555555545555555555555555555555555155551555551555555555555515555555455555555555555555554555555555555545555555555555555555515555145545555554555555551555555155555551555555554555555555555515555155155555555555555141555545544555555441555555155145555554115555555155455515545555555545551555115545515544555544055555555541555555555545441441541554541455455551154545554155551545505155551555545555455544441555045501115450041545555111145414115551515551541054514545151541501555140015544545145455110055510401415051450141155140415515151411104555555054104101555445045115555410515105501455145500445544501141405105541510504501041145115150145510505141100104141054104001010541500005415444000415401511404014454141440400150104111441551401545044000154150001014401040040010004001401000000000000000000000000000000000000000000000000000000000000000000000000040041101054004000101000514110004000100005104011 2000 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH72 : gridH72.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R072
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need72 : Fin 14 → ℕ := ![146432, 11, 155925, 1, 1, 27, 1, 25, 27648, 7, 1, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base72 : Fin 14 → ℕ := ![146432, 4752, 155925, 1, 1, 432, 1, 10800, 27648, 3024, 1, 14256, 275, 61776]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels72 : Panels := ⟨1, 432, 656796, [], subDigits 0x2 18756 0x6000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffefffffbffefffffffffeffffffffffffffffffffffffbfffffffefffbeffaffbfbffbffbffbefffffffffffbfffffeffeffbfffff, [1521, 1522, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540]), (0x4000000010000000100404000004004100000000000400000000000400000, [1521, 1524, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540]), (0x100000400100000000010000000000000000000000000000000000004100000000004000000000000000000000000100100000000, [1522, 1523, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540]), (0x400000000000000000000000000000000000000000000, [1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs72 :
    Inputs 5443200000 840 208 1080000 1605989 3 1 need72 base72 gridL72 gridH72 panels72 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows72 : panels72.ok gridL72.out gridH72.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected72 : Needed14_72 :=
  bands doneL72 doneH72 inputs72 rows72
    (xs := needed14_72) (by decide +kernel)

end SunCheck14
end

-- Raster14R074
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL74 : Grid := ⟨10, 1150, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 287, 314, 319, 323, 349, 377, 383, 404, 431, 449, 479, 503, 559, 575, 629, 639, 671, 674]), [(0, [0, 143, 286, 429, 715, 1001]), (10, [0, 10, 23, 764, 956, 1004, 1076]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 253, 264, 286, 374]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 31, 34, 35, 39, 47, 49, 55, 59, 74, 80, 104, 107, 111, 127, 134, 139, 143, 149, 161, 167, 174, 209, 215, 223, 224, 279, 287, 314, 349, 447, 449]), (7, [0, 1, 2, 3, 5, 6, 10, 12, 13, 14, 16, 19, 26, 30, 33, 34, 38, 40, 46, 48, 52, 54, 62, 82, 88, 98, 133, 158, 160, 166, 173, 178, 187, 190, 198, 208, 214, 222, 238, 254, 502, 538, 574, 628, 670, 754, 766, 798, 808, 838, 862, 894, 898, 943, 958, 1006, 1048, 1078])], subDigits 0x8 11192 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL74 : gridL74.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH74 : Grid := ⟨10, 1556, (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799, 1119, 1399]), [(10, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309, 1463]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 715, 835, 955, 1115, 1255, 1435]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 715, 835, 955, 1115, 1255, 1435])], addDigits 0x40008001005080802a408004244006832846118423280a11842100480221a01942900401482000d580a028484314e4a90b5210153d0b42c5901533465096e408075290c5298d4234dc210c4259c536241a84f36197cb0da424856152fa91b32b17d09c3d5e6ff8e27c9d6fa9f0bd8f7bfe2fed4b73f4f7fbeae3d8f53366faf7786f5ffdf7f9fb7ff6b46ded5f56dd6dfe3fdff7fbedd6ffedbfcdfdecffd7f3faff976ffdf69efffbcefc6fbffddfd37ffbbbf5fffcff9fdffdf67f7cfff6cff6f74df7fff775fff6fffefbfefe7ff6fbfff77ffd3fffdfb7fdf7deefffffff43f7deeb7bff7f7dfcfddff6fdde1f6fffffbf9ffffdfffffffffffffffbfb7fd3fdffff6d5fdffdbfff7ffcfffffffffffffffffffff7ffffdffdffffffffefffff7dfffffffffffffffdeffff7dffddfffffdfffffffdffffffffffffffff97fffdffffffffffff7ffffffffff77dffffffdffdfffefffdfffdfdfffdffff7ffffffffe7f7ffeff3fffff59ffff7fffffffffdbfffeff7ffbfbfdfffffffffedfff7fffffffffffffffffffffff7ffff7fbfffffffcffffffffdffffffbfffffffffffff7fffffffff7ff7fffffffdfffffffffffff7ff7fffffffffffffeffffdfefffffffffffffffffdff7fffffdffffffffffbfffffffdffffffffdfffffffdfffdfffffffffd7fbffffffffdffffff7fffffffffdfffffffffffff7ffdff7ff7fbfffffffdf7dbffffff7fffdffff7ffeffffff7fdfffffff7ffffffffffffffffdfffffff7fffdffffefffdfff7fdfffffffffffff7f7fdfffffffff7fdffffffffffffffffffffdffffdffffffdffff7ffff77ffeffffffffffffdfe7ffff7fbfffffffffddf7dfffffffffffffffffff7dffffbff7ffff7eff7fffffbfffdffff7dffff7fd7fffdfffdfffffffffedffff7ff7ffffdefffffffffffffdfffffff5f7ff5fffdf77ffffffdffdffffdffff7fffffffffdfdffffffffffff7ff7ffff7ff7dffdfffffffffffff7dffffffdffffffffffff7ffffffff7ffdfffffffffff65fefffffffffdffdf7dfefff77fffeff5ff7fbff77fbfdfffffff7ffffffffffffff7dffffffffffffff7fedffffffdfffffbfffffffff7fffffffb7dfefbfef77ffff7fffff7fffffffffdfffffffffbefefffeefdff7ffedffffeffffdfffffffdefff77fff7fffffdfff7f7fffffffdffffdfb7dffffffffff7ffefdffffdffdf7fefffffffffeffffbfff7d77dff7f7ff7fffdffffffffffeffffbfdffdf5ff77ffdb7ff7ffefffdbffbfdffdf7dffff7effffbdf7ffffdf7ffffffffff7dfeff3ddfffbfb7d5fff6ff6fbfffffffef7db7fb7ffb7def77fffff6ffdfdff97ffff7fff7fbeff7df7ffddbfffefffdf6d3dff6ffeff7def5ffff7f9eff7dfbfbffb7fdefdfffdff6df7ffff37df6ff4fffff6dbf5fdfffff6f7ffffde9ff7fff7ffdf7dffff6fbf7f7ef7fffdf7dbebffb7eff9ebffb7ffedf6ff6fbfebfb3fffefe7f7ffbfffeff79f6dbffbf6f6fffffe5ff5bcfded7ef6fdbffb7dbdff7df7fffcfffffffefabdf7ffdff7bfffffffffbfffbf7fdfddbefb6dfedffdfd9bfdb6bbedfbffdf7ffffe7fdfd7bdfffdfff7ff6ffb7dfefdafffdff9bffb7f3ffdfdbfcffdfeffcf7dfff9f3fb4dfbffff7fdfffbffb35fffff7ffefef7ed7ffbfffffbefffd8ed76ff6ff7ff7dbffbcfe7f97fd7dffbffffffb7fbbffffff9f7fbffffdffd775e7fbef7ffbfd7edefff6ff7f9eef7df7bf9fdfd3dd7fff6fb6637fbeddfdb7fbfffef9fe3fdb6fb7ffefb6d5bfffff4fba9f7f3efffb7dffffbdfbfe7ef7bffaf7e6ffdfffff5b7f7ff7fbf7f7dfd77bffef9fbff7fafbffdf69ee7fbfdeefff2fff7df7bfb5ff7ffff777bdf7f7efbbdf9f6fdfffffff5bee7bfdff4feef7fbefbf5ff7bcfffbf7f3fee7bdc7f7ff7eb5dfadc6f77db6f7a84f9ff7efd57e7dd3e3f6d79ff77bffbff77fefdefe74fcff9ed2b5f76b67b7f0eff75affb2edffefeeeefcf73f1ff3f7f6ae59dcfffdef2bf7a8fffffffeeffddeb5fefa3fd7a33bedeb8fab9fe9738f6fbdbaf5befe4df7ffcfdfffff3efe2bbed7b9bede6fe7ab76399bad7edec9dce3f4ac4b61a6f97e4edae5fc6e5facf4685efa77c6595ff69a65b86e6c97e20970c21db849acfacaecdb1ac5e7d63cbdd985229b2414c10c84a3c3d801492a4f9328c3506ed0a52c8a54d430a92640d1b2936298d30808a0ddd2246252180c653e632ecb506a454cb720253bd1090b084180c02cac4b5bcc392c44880e435cb40be66c245b1d9e430ea70105b38e60b8d9750360b8185399657858b29d20f2fb46230140342521807858e52145427ad623485340863420d2100e010660da4605c24050b421053494a609425693250882c414b9292841c0a0140282962c000b6080300047400825050a528021080b1084204832c20021000300822004100805040c0a100220880010812100420004210043008000080200002000000000300800080020000200802000020084010802084000002 892 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH74 : gridH74.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R074
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need74 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 193536, 1, 1, 27, 5, 1, 891, 77, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base74 : Fin 14 → ℕ := ![143, 11, 14256, 1, 2160, 193536, 1, 2, 432, 2160, 4, 14256, 33264, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels74 : Panels := ⟨1, 432, 1344421, [], subDigits 0x1 18460 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs74 :
    Inputs 5443200000 840 331 1080000 3487365 0 2 need74 base74 gridL74 gridH74 panels74 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows74 : panels74.ok gridL74.out gridH74.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected74 : Needed14_74 :=
  bands doneL74 doneH74 inputs74 rows74
    (xs := needed14_74) (by decide +kernel)

end SunCheck14
end

-- Raster14R076
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL76 : Grid := ⟨7, 1300, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 239, 255, 269, 279, 287, 319, 323, 335, 349, 383, 399, 404, 431, 447, 449, 479, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1259]), [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 35, 39, 41, 44, 53, 62, 69, 74, 80, 83, 89, 104, 134, 139, 149, 174, 188, 224, 242, 251, 269, 314, 349, 377, 404, 449, 485, 511, 524, 566, 629, 639, 674, 767, 809, 944, 1049, 1119, 1151, 1199, 1214, 1259, 1279, 1295]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 383, 404, 447, 479, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 80, 83, 95, 99, 111, 134, 143, 159, 161, 167, 174, 188, 199, 209, 223, 224, 242, 255, 269, 279, 287, 314, 319, 335, 349, 377, 399, 404, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295])], subDigits 0x15ffe0000000000007dffffffffffffbc00011c1ffffffffeffefbffffffffffffaa00000000000000079ff8bffffffeffffffeffffffffeff840000000503dffefffffffffbc10011c1ffffffebefbffbfffffffbbefbaa01041000000001079ff8bbfffffefffffbfff7fffffeff0040000000000000000000000000000000000000000000000000000000000000040040000000000000000000000000000000000000000000000000000000000000100100000000000000000000000100000000000000000040001000000000000000000000000000000000001100000040000000000000100000050004000040100040000000000441044014500000001000000000000041000000040008000000001100000040000000000000000101010004000001041001001100000000005014540040001000000000040000000000001001000000047bfffffffbf8204010404000543efbee3f1051400101141440501511145045fffbefbffffffef860475105544145145545144140011f0000000000000001000000000000000000000000041040040000000000040040000040000000000000000000000000001001000000007bbfffffbbffffbefffffeeffefeffffffefffbfffefbafffebffbfffbfbffbefbefbfffeffeffffffeeaaebabaaabaebaaaaabfffe4840000004404004100000000000100000010000014104504000004044504104104104000100100000015551554555451555c5144001b7bfffffffaf8204000004110053efbee3e0000000000040401400400040055fffbefbffffffff860475155145555555545545551fffb840000004403dfbfefffbfebea810011c1fffffffbfffbfbfebffbfffbffba40041000000000079fb8aafaabbebaebaabaebbeaa0000eeffffffbffc200010000014157ffeee3a0000000000010001400000000015ababffbfffeffff860474050401510400000411015fee0000000000103dfbeffffbeeffac00411c1fffffffbffbafffebffbfffbfbaa00040040000000079fb8aeaaebaaaaaaaeaaabaaae000484400000050400400000011411410400000000000410050401400400040000410410400000010000001545154055155145154540001f7bfffffffbfbfffefffffffffffeffffffefffffefffbefffffffffbbefbfffeffefbffffffefffffffbafbeebefbfffefb6efeb411feefffffffefc200110000000043ffeee3a1000000410410400000000000405eaafffffffeffff8600744104015004000104110004100fffffffffffffffffffffffffffffffffffffffffff 1544 0x6abffffffbffffbeffffbffffffefefffbefffffefeffaffffbffbfbbaffafaaafeffbffbbfefffffbaefaabbebaebaeaae3baaf4100110000000100004010400010510105000510514115115514515015155554505550004000100000004015055440451455551d4140401f114000004000004000004000000001000400000004100404004004000400405554004400440000000455555555555555555555560⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL76 : gridL76.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH76 : Grid := ⟨11, 1440, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 71, 79, 83, 89, 95, 104, 111, 119, 125, 139, 143, 159, 167, 179, 191, 209, 223, 239, 251, 279, 287, 314, 319, 335, 359, 419, 447, 479, 503, 559, 575, 629, 671, 719, 839, 959, 1007, 1119, 1259, 1343]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (11, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (7, [0, 25, 50, 75, 125, 150, 175, 275, 325, 375, 500, 575, 675, 1025, 1175, 1375]), (8, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 913, 979, 1045, 1089, 1221, 1309])], subDigits 0x80070b29a0fe9c24cb289a6a9e281849e08aa6b286faa89baa3ac8ac12b22c26ea68538a2012e906862aaaea4aaab29be0a6bfa925a3a8a0a32acaa98a2a8b2fb2022eb70aaa88ab268aba22a0baaaa2aa7beceecfacaea0b088eb3249ebe6da6eb3ae28bb29fefafaa2aeecea84da3d2bfeaaae6b0f0acbae2eab62fad46fa2eb78a62bbefaeffefe0afbbaaae79ecabbebeeeefed4f93eafffbcdfa7bbfbfe8cd7ebf3f9dee7ab7bff8fedbebbfbb7be7fbbb6fce35bba6ff36dfe7e7bb7fffefef69fff0fffff7fffdffffbfe9bf767dbff77ff7bf6cfff9effebff1e7dfeffeefffffefffebf7edeeffdfffffa9cfbf7fbeefffffdffcbfeffbfffefddfffffd7dfbff7fffdffbbffffffffeffffff77f7fffffff6efff5aeffffffffffffffffeeffbfe7ff7effffffffff7fffdf7bfeeebbfdfffffffe7fffffffbfefbfbffefdffdffffbffbffffffffebffeffffffffffeffffb7ff7fbf7feffffefdfffffffbfefffffffeefdffffedfefffffffffffffffffffffff7fffff7fafbffbefbffbffffffffffefffdeffffcffbffbffffffffdfbffffffffffffffefffbfffb7fffeffffefeffeffffffffffffffffffffffbfffeffffffffefffffffffffffffffffffffffffffeffffbffffefeffffffffffffffffdfffffffffffffffffffffffffffefbf7ffffffbfffeffffffefffffffffffffeeffffffffffffffffffffffffeffdbfffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 9188 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000010000000000000000000000000000000000000000000000000000000000008000040000000000004000000000100000000000000000000000000404000000140040000000000000000000000044000200401080000000008000014020809010100010200100000000000040400100000100080000112000010e4050230015630c00015021801224404804501028400020058c0000100000004a0200000480588200506318cd40408002c2280e288046900834100004020004002243800208600080121008021a080424a0c04ac0b279500444a826af9aa7afb8eb6e4204812dfb7bb280b0e7fbcb3bdeed259492ebb5b745c9ca42f927fca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH76 : gridH76.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R076
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need76 : Fin 14 → ℕ := ![143, 11, 22275, 1, 1, 193536, 1, 25, 27, 1, 1, 891, 1925, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base76 : Fin 14 → ℕ := ![61776, 4752, 22275, 1, 1, 193536, 1, 10800, 432, 432, 1, 14256, 1925, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels76 : Panels := ⟨1, 432, 3900, [], subDigits 0x4 14904 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x840000000400000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000, [9, 10, 11, 12, 13, 15, 17, 18, 20, 28]), (0x100000000000000000000000000000000, [9, 10, 11, 12, 13, 15, 17, 19, 20, 28]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 11, 12, 13, 18, 20, 22, 29]), (0x6abfffffbaf8200000000000043efaee3a0000000000000000000000000005aaabefbbffabfef8600300000000000000000000000000, [9, 10, 12, 13, 14, 17, 19, 21, 23]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 13, 15, 17, 20, 21, 29]), (0x4004000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 14, 15, 16, 17, 21, 28, 29]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 14, 15, 18, 19, 28, 29]), (0x3dfbeefbfbeebaa800011c0efaebeeaeeaaebaeafeaeaaaabaa00000000000000079fb8aaaaaaaaaaaaaaaaa2aaaa0000, [9, 10, 12, 14, 16, 18, 21, 28, 29]), (0x100000000000000000100000000000000000000000000000000000000000000000000000000000000, [9, 11, 12, 13, 15, 17, 18, 20, 24, 28]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000, [9, 11, 12, 13, 16, 18, 20, 23, 28, 29]), (0x100000000000000000000000000000000000000000000000, [9, 11, 12, 14, 17, 18, 19, 20, 21, 24]), (0x10000000000000044100000000000000000000000000000000000000000800000000, [9, 11, 12, 16, 18, 20, 21, 25, 29]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 13, 14, 15, 16, 17, 21, 25]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 13, 14, 16, 17, 21, 23, 28, 29]), (0x4000000000000004000000000000000000000000000000000000000000000000, [9, 12, 13, 18, 20, 22, 25, 29]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 15, 16, 17, 21, 23, 28]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 15, 16, 17, 21, 23, 28, 29]), (0x10000000000000000000000010000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 15, 17, 19, 24, 26, 28, 29]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 15, 17, 19, 25, 26, 28, 29]), (0x400000400000000100510001011010401011111050000000000000000000000000000000000000000000000000, [9, 12, 14, 16, 18, 21, 23, 28, 29]), (0x100000000100000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 16, 18, 21, 24, 28, 29]), (0x4000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 16, 18, 23, 25, 28, 29]), (0x4000000000000000000000000000, [9, 12, 14, 17, 19, 21, 23, 28, 29]), (0x100000000000000000000000000000000000, [9, 12, 14, 19, 20, 23, 24, 25, 26]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 13, 14, 15, 17, 19, 23, 27]), (0x400440000000440000001000000000000000000, [10, 11, 12, 13, 14, 17, 19, 21, 23]), (0x4000000, [10, 11, 12, 14, 15, 18, 19, 28, 29]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 19, 21, 23, 28, 29]), (0x10bee0, [10, 11, 12, 17, 19, 21, 28, 29, 30]), (0x4000000000000000000000000000000000000000000, [10, 12, 13, 14, 15, 16, 18, 20, 24, 27, 28]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 12, 13, 14, 18, 19, 20, 23, 24, 25]), (0x100, [10, 12, 13, 14, 19, 21, 23, 30]), (0x100014004000004010000000, [10, 12, 13, 17, 18, 19, 20, 28, 29]), (0x100000000000000, [10, 12, 14, 15, 18, 19, 21, 28, 29]), (0x10000, [10, 12, 14, 17, 19, 21, 28, 29, 30]), (0x100000000000000000000, [10, 12, 15, 16, 18, 20, 21, 25, 28, 29]), (0x400000100000000000000000, [10, 12, 15, 17, 18, 19, 20, 28, 29]), (0x40000, [10, 12, 16, 17, 20, 21, 28, 29, 30]), (0x4000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 18, 19, 20, 22, 23]), (0x4000000000000000000000, [11, 12, 13, 16, 17, 21, 23, 25, 28, 29]), (0x100000000000, [11, 12, 13, 18, 20, 21, 22, 24, 28]), (0x4, [11, 12, 14, 15, 16, 21, 23, 24, 28, 29]), (0x4000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 17, 19, 23, 28, 29]), (0x400000000000000000000000000000040000000400040000000000000000000000001105144045145145144140001b, [11, 12, 14, 15, 19, 20, 23, 28, 29]), (0x110000000000000000000000000001000400000000000000000000000000401450000000000000000000000000000000000000000000, [11, 12, 14, 19, 21, 23, 24, 25]), (0x100000000000000000000000000000000000000000000, [11, 12, 15, 17, 19, 20, 23, 28]), (0x100000000000000000000000000000000000000000000000000000000000000000, [11, 13, 14, 15, 16, 18, 20, 22, 24]), (0x4000000000000000000000000000000000000000000000000000000000000, [12, 13, 14, 15, 16, 19, 20, 21, 22, 23]), (0x4000000000000000000000000000000000000000000000000000000000000000000, [12, 13, 14, 15, 20, 21, 22, 24, 29]), (0x4000, [12, 13, 14, 17, 19, 21, 28, 29, 30]), (0x100000000, [12, 13, 15, 16, 17, 18, 22, 24, 28, 29]), (0x4000000000000000000000000, [12, 13, 15, 16, 20, 21, 24, 29]), (0x4000000000000000000000000000000000000000, [12, 13, 15, 16, 20, 22, 24, 26, 27]), (0x4000000000000, [12, 14, 16, 19, 21, 23, 25, 29])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs76 :
    Inputs 5443200000 840 163 1080000 3183481 3 0 need76 base76 gridL76 gridH76 panels76 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows76 : panels76.ok gridL76.out gridH76.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected76 : Needed14_76 :=
  bands doneL76 doneH76 inputs76 rows76
    (xs := needed14_76) (by decide +kernel)

end SunCheck14
end

-- Raster14R077
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL77 : Grid := ⟨5, 1114, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 314, 319, 359, 383, 399, 404, 431, 447, 485, 503, 511, 575, 599, 629, 639, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 1007, 1049, 1079]), [(2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 518, 553, 560, 623, 665, 693, 749, 833, 889, 938, 1001, 1043]), (0, [0, 2, 3, 4, 5, 6, 7, 8, 12, 14, 18, 22, 23, 26, 30, 33, 34, 38, 40, 43, 54, 62, 68, 73, 98, 106, 110, 126, 138, 142, 173, 178, 187, 198, 208, 222, 223, 268, 278, 313, 318, 348, 358, 376, 398, 418, 430, 446, 448, 478, 510, 523, 538, 558, 574, 598, 628, 638, 670, 673, 698, 718, 754, 766, 798, 838, 862, 894, 898, 943, 958, 1006, 1022, 1048, 1078]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 188, 191, 199, 215, 223, 224, 239, 255, 279, 287, 314, 319, 335, 349, 383, 399, 431, 447, 449, 511, 524, 539, 575, 599, 639, 767, 863, 899, 959])], addDigits 0x4000300040000100000000000000004000004000004004000000000004001004000100000100000000000000000000000100000000000000000000004 4996 0x100000000000000800101020800000000060220000000000000001060104000000081110021a00040000000200100010022040040041a0400000000000000000000000000000000000020000000400100000000000000000100000004402000010000000000400100000100000000000000010000000000000020000000400100000000000000000100000004402000010000000000400100400000000000010000010030000100410000010080010500420500000000010800004004400100004020012100400104000420000800400120000010410502410400012480c10100430180010004010800014402000100014000410020000004400420000800430120000030410502410420812480c10400410580010804010800014402000100004020412120000870531000829524aa040442202af5ffffffffffffffffbffffffffffffffffffffefffffffbbfdffffeffffffffffbffefffffeffffffffffffffffffffffffffffffdfffffffbffefffffffffffffffffefffffffbbfdffffeffffffffffbffeffbffefffffffffefffffeffcffffeffbefffffefffffffaffbffafffffffffffffffffffbbfffffffbfdffedeffbffeffffffffffffffffffffbfffcfffbfffbeffffffff7ffefeffbdffffbfffffbef3ffffbffffffaffeffbfffefffffefffbfffbdffff7ffbffedffeffefbefafdbefbfffedbff3fffffbefe7ffefffbfffffffefbfdfffffffebfffbeffdfffff7ffefffdf7fffffdfff9fddfffffffffffffdf6f9f6fbeffffff7eeeffd65ffeb7ffffbfdffefefeffddfbffbffbe5f38facefff7d6adb55fbfbbddfd50a000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL77 : gridL77.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH77 : Grid := ⟨12, 1478, (0, [0, 22, 33, 44, 55, 66, 77, 88, 198, 209, 242, 253]), [(5, [0, 81, 216]), (3, [0, 15, 30, 180, 330]), (12, [0, 143, 286, 429, 715, 858, 1001]), (1, [0, 11, 22, 33, 44, 88, 121, 264]), (10, [0, 88, 176, 352, 616, 880, 1056, 1144])], addDigits 0x208490921040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001042484909202 12584 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH77 : gridH77.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R077
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need77 : Fin 14 → ℕ := ![243243, 11, 11, 124416, 5, 1, 81, 7, 1, 1215, 1, 5632, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base77 : Fin 14 → ℕ := ![243243, 8448, 4224, 124416, 34560, 2, 20736, 7, 1, 1215, 1, 16896, 2673, 54912]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels77 : Panels := ⟨1, 384, 770119, [], addDigits 0x3fffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffc 14600 0x0, [(0x5d6756ebab16d8a7d6cde6fe28500000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2007, 2008, 2009, 2010]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2007, 2008, 2010, 2012, 2014]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2007, 2008, 2015, 2017]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2007, 2013, 2014, 2015]), (0x20002100004002000900000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2008, 2009, 2010, 2012, 2013]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2008, 2010, 2014, 2015, 2018]), (0x80000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2010, 2012, 2013, 2014, 2019]), (0x400000010400000000010000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2007, 2008, 2009, 2010, 2017]), (0x38090800414a925402000000055a5d7edf7defb74db79f7d7fde3d375f6b2ddf597fff5decdf6d7f774ceddf4f6dd279, [2006, 2007, 2008, 2009, 2010, 2011]), (0x800000000010000000000000000000, [2006, 2007, 2008, 2009, 2015, 2016]), (0x2000000000000000000000000000000000000000000002000002000000000000000000000000000000100010800000, [2006, 2007, 2008, 2010, 2011, 2012, 2014]), (0x22000000000000000002000, [2006, 2007, 2008, 2014, 2015, 2016]), (0x100000000000000000000000000000000000000000000, [2006, 2007, 2009, 2010, 2011, 2013, 2014]), (0x2000000020000000000000000000000000002000002002000000000002000802000000000080, [2006, 2007, 2009, 2010, 2011, 2019]), (0x100000000000000000000000000000000000000000000000000000000000000000000000, [2006, 2007, 2010, 2011, 2012, 2014, 2019]), (0x800000000000000000000000000000000000000000000000, [2006, 2007, 2011, 2013, 2014, 2015, 2016]), (0x2082010002000002004000000080400080020000000082010000000000002000100000, [2006, 2008, 2009, 2010, 2011, 2012, 2013]), (0x80000000000000, [2006, 2008, 2009, 2013, 2015, 2016, 2018]), (0x800000000080000000000000000000000000000000000000000020000000000000, [2006, 2008, 2010, 2011, 2012, 2013, 2014]), (0x2000000000000000000000000000000000000000000000000000000000000000, [2006, 2010, 2011, 2012, 2013, 2014]), (0x80000000000000002000000000000000000000000000000000000080000000, [2006, 2010, 2011, 2012, 2013, 2014, 2019]), (0x100000000000000000000004000000000000000000004000000000000000000000000000000000004, [2007, 2008, 2009, 2010, 2011, 2012]), (0x80000000000000020110000000000000000820080000000040088010d00020000000100080008011020020020d02, [2007, 2008, 2009, 2010, 2011, 2017]), (0x100000000000000000000000000000000000000000000000000000000000, [2007, 2008, 2009, 2011, 2012, 2015, 2016]), (0x400080000000000000000084000020000000800000000000000000, [2007, 2009, 2010, 2011, 2012, 2013, 2014]), (0x10000000000000000000000000000000000000000000000000000000, [2008, 2009, 2010, 2011, 2012, 2013, 2017]), (0x2000000000000000000000000000000000000000000000000000, [2008, 2009, 2012, 2013, 2015, 2016, 2017, 2018]), (0x800000000000000000000000000000000000000000, [2008, 2010, 2011, 2012, 2013, 2014, 2017])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs77 :
    Inputs 5443200000 840 21 1080000 1398603 5 1 need77 base77 gridL77 gridH77 panels77 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows77 : panels77.ok gridL77.out gridH77.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected77 : Needed14_77 :=
  bands doneL77 doneH77 inputs77 rows77
    (xs := needed14_77) (by decide +kernel)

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
theorem item38_0 : Run 14 5443200000 (5443200000/6) 192907652 200847812 :=
  selected38 (needed14_38[0]) (List.getElem_mem _)
theorem item40_0 : Run 14 5443200000 (5443200000/6) 140042418 143349938 :=
  selected40 (needed14_40[0]) (List.getElem_mem _)
theorem item42_0 : Run 14 5443200000 (5443200000/6) 143083659 148679139 :=
  selected42 (needed14_42[0]) (List.getElem_mem _)
theorem item44_0 : Run 14 5443200000 (5443200000/6) 295145824 305091004 :=
  selected44 (needed14_44[0]) (List.getElem_mem _)
theorem item45_0 : Run 14 5443200000 (5443200000/6) 17697391 18859471 :=
  selected45 (needed14_45[0]) (List.getElem_mem _)
theorem item45_1 : Run 14 5443200000 (5443200000/6) 18861091 19454011 :=
  selected45 (needed14_45[1]) (List.getElem_mem _)
theorem item45_2 : Run 14 5443200000 (5443200000/6) 16297171 16469971 :=
  selected45 (needed14_45[2]) (List.getElem_mem _)
theorem item45_3 : Run 14 5443200000 (5443200000/6) 16471051 16610371 :=
  selected45 (needed14_45[3]) (List.getElem_mem _)
theorem item46_0 : Run 14 5443200000 (5443200000/6) 436127151 443915841 :=
  selected46 (needed14_46[0]) (List.getElem_mem _)
theorem item47_0 : Run 14 5443200000 (5443200000/6) 74720082 83257842 :=
  selected47 (needed14_47[0]) (List.getElem_mem _)
theorem item48_0 : Run 14 5443200000 (5443200000/6) 333920082 342457842 :=
  selected48 (needed14_48[0]) (List.getElem_mem _)
theorem item50_0 : Run 14 5443200000 (5443200000/6) 50545044 56049300 :=
  selected50 (needed14_50[0]) (List.getElem_mem _)
theorem item51_0 : Run 14 5443200000 (5443200000/6) 426014314 434807134 :=
  selected51 (needed14_51[0]) (List.getElem_mem _)
theorem item52_0 : Run 14 5443200000 (5443200000/6) 112376597 120570017 :=
  selected52 (needed14_52[0]) (List.getElem_mem _)
theorem item56_0 : Run 14 5443200000 (5443200000/6) 444675408 450210948 :=
  selected56 (needed14_56[0]) (List.getElem_mem _)
theorem item57_0 : Run 14 5443200000 (5443200000/6) 341791653 349985073 :=
  selected57 (needed14_57[0]) (List.getElem_mem _)
theorem item58_0 : Run 14 5443200000 (5443200000/6) 278903699 286270379 :=
  selected58 (needed14_58[0]) (List.getElem_mem _)
theorem item59_0 : Run 14 5443200000 (5443200000/6) 19255369 28032529 :=
  selected59 (needed14_59[0]) (List.getElem_mem _)
theorem item60_0 : Run 14 5443200000 (5443200000/6) 102781046 110928566 :=
  selected60 (needed14_60[0]) (List.getElem_mem _)
theorem item61_0 : Run 14 5443200000 (5443200000/6) 149195897 158362937 :=
  selected61 (needed14_61[0]) (List.getElem_mem _)
theorem item62_0 : Run 14 5443200000 (5443200000/6) 408565484 417719024 :=
  selected62 (needed14_62[0]) (List.getElem_mem _)
theorem item63_0 : Run 14 5443200000 (5443200000/6) 176806903 185257903 :=
  selected63 (needed14_63[0]) (List.getElem_mem _)
theorem item64_0 : Run 14 5443200000 (5443200000/6) 98104512 104118528 :=
  selected64 (needed14_64[0]) (List.getElem_mem _)
theorem item65_0 : Run 14 5443200000 (5443200000/6) 442270077 445568829 :=
  selected65 (needed14_65[0]) (List.getElem_mem _)
theorem item66_0 : Run 14 5443200000 (5443200000/6) 284001262 291420862 :=
  selected66 (needed14_66[0]) (List.getElem_mem _)
theorem item67_0 : Run 14 5443200000 (5443200000/6) 153564430 160457854 :=
  selected67 (needed14_67[0]) (List.getElem_mem _)
theorem item68_0 : Run 14 5443200000 (5443200000/6) 24202108 29697580 :=
  selected68 (needed14_68[0]) (List.getElem_mem _)
theorem item68_1 : Run 14 5443200000 (5443200000/6) 29698012 30008620 :=
  selected68 (needed14_68[1]) (List.getElem_mem _)
theorem item68_2 : Run 14 5443200000 (5443200000/6) 30015964 30181420 :=
  selected68 (needed14_68[2]) (List.getElem_mem _)
theorem item68_3 : Run 14 5443200000 (5443200000/6) 30363292 30482092 :=
  selected68 (needed14_68[3]) (List.getElem_mem _)
theorem item68_4 : Run 14 5443200000 (5443200000/6) 30181852 30247084 :=
  selected68 (needed14_68[4]) (List.getElem_mem _)
theorem item68_5 : Run 14 5443200000 (5443200000/6) 30283804 30334348 :=
  selected68 (needed14_68[5]) (List.getElem_mem _)
theorem item68_6 : Run 14 5443200000 (5443200000/6) 30247516 30274300 :=
  selected68 (needed14_68[6]) (List.getElem_mem _)
theorem item69_0 : Run 14 5443200000 (5443200000/6) 309360102 315209814 :=
  selected69 (needed14_69[0]) (List.getElem_mem _)
theorem item72_0 : Run 14 5443200000 (5443200000/6) 228039221 234349013 :=
  selected72 (needed14_72[0]) (List.getElem_mem _)
theorem item72_1 : Run 14 5443200000 (5443200000/6) 227976581 228038357 :=
  selected72 (needed14_72[1]) (List.getElem_mem _)
theorem item72_2 : Run 14 5443200000 (5443200000/6) 227768789 227786933 :=
  selected72 (needed14_72[2]) (List.getElem_mem _)
theorem item74_0 : Run 14 5443200000 (5443200000/6) 362791269 368942085 :=
  selected74 (needed14_74[0]) (List.getElem_mem _)
theorem item76_0 : Run 14 5443200000 (5443200000/6) 179436457 185662873 :=
  selected76 (needed14_76[0]) (List.getElem_mem _)
theorem item77_0 : Run 14 5443200000 (5443200000/6) 29685771 29700747 :=
  selected77 (needed14_77[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1.H2 := by
  exact ⟨⟨⟨⟨⟨orient (d := 6) item38_0 (by decide),orient (d := 6) item40_0 (by decide)⟩,⟨orient (d := 6) item42_0 (by decide),⟨orient (d := 6) item44_0 (by decide),orient (d := 6) item45_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item45_1 (by decide),orient (d := 6) item45_2 (by decide)⟩,⟨orient (d := 6) item45_3 (by decide),⟨orient (d := 6) item46_0 (by decide),orient (d := 6) item47_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item48_0 (by decide),orient (d := 6) item50_0 (by decide)⟩,⟨orient (d := 6) item51_0 (by decide),⟨orient (d := 6) item52_0 (by decide),orient (d := 6) item56_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item57_0 (by decide),orient (d := 6) item58_0 (by decide)⟩,⟨orient (d := 6) item59_0 (by decide),⟨orient (d := 6) item60_0 (by decide),orient (d := 6) item61_0 (by decide)⟩⟩⟩⟩⟩,⟨⟨⟨⟨orient (d := 6) item62_0 (by decide),orient (d := 6) item63_0 (by decide)⟩,⟨orient (d := 6) item64_0 (by decide),⟨orient (d := 6) item65_0 (by decide),orient (d := 6) item66_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item67_0 (by decide),orient (d := 6) item68_0 (by decide)⟩,⟨orient (d := 6) item68_1 (by decide),⟨orient (d := 6) item68_2 (by decide),orient (d := 6) item68_3 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item68_4 (by decide),orient (d := 6) item68_5 (by decide)⟩,⟨orient (d := 6) item68_6 (by decide),⟨orient (d := 6) item69_0 (by decide),orient (d := 6) item72_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item72_1 (by decide),orient (d := 6) item72_2 (by decide)⟩,⟨orient (d := 6) item74_0 (by decide),⟨orient (d := 6) item76_0 (by decide),orient (d := 6) item77_0 (by decide)⟩⟩⟩⟩⟩⟩
