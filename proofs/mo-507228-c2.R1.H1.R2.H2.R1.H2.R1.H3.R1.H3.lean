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

-- Raster14R078
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL78 : Grid := ⟨13, 930, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 269, 279, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 431, 447, 479, 485, 511, 539, 566, 629, 639, 647, 674, 755]), [(0, [0, 143, 286, 429, 572, 715, 858]), (13, [0, 143, 286, 429, 572, 715, 858]), (1, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 159, 174, 179, 209, 223, 255, 279, 319, 349, 447]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 69, 74, 79, 80, 83, 89, 99, 104, 107, 125, 134, 139, 143, 149, 159, 161, 174, 179, 188, 199, 209, 215, 224, 269, 287, 314, 383, 404, 419, 449, 524])], subDigits 0x20000000000200000400000004004000010000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000008000400800000020000000000084800861a04a6494c0400c9a6dbffc8e00a0040000100100010400000c040218000000001400000000000041000000000000000004000100100000020020000800000044000104da5bffffeffefffefbfffff3fbfde7ffffffffebffffffffffffbefffffffffffffffffbfffeffefffffffffdffff7ffffffbffffefba5afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 8440 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000008000400800000020000000000084800861a24a6494c0402c9a6dfffc8e00e0040000100000000400000c000210000000000400000000000000000000000000000000000000100000020021000000000044000104da6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL78 : gridL78.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH78 : Grid := ⟨10, 1347, (10, [0, 11, 22, 33, 44, 66, 88, 99, 165, 187, 220, 253, 264, 319, 341, 385, 429, 451, 484, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309]), [(1, [0, 64, 128, 192, 256, 448, 640]), (0, [0, 33, 99, 132, 198, 495, 891, 1023, 1122, 1287]), (6, [0, 7, 21, 28, 49, 63, 105, 133, 168, 217, 273]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 175, 205, 235]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 111]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315])], subDigits 0x30001218009804004484002440000221800010c000802000000000020000010000000200000484000001204854400000c40201d6092c21148317004ab505405960104d437d229836b058895dfd6da861bb56fdd1695e7eddaf6cde9ffb376bdfdef5aeff1cf773cd6b7a16dff8fb7afe57e6777afffffdff5fdfff93eff7fff6bffdff7fd7fdfd77dfd775fd7ffff7b7ffff5fdff7fddf7fffffffffffffffff7ffffffffffffffff7fffffffffffffffff7ffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff8 11592 0x40000000000000000000000000000000004000020cc611005280c18901989120e8664464d26832411011b85b89d915304c0baca711ce530ce3fdd2fcfff9ff7ffcfffe000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH78 : gridH78.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R078
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need78 : Fin 14 → ℕ := ![143, 77, 891, 512, 5, 27, 1, 1, 189, 5, 1, 456192, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base78 : Fin 14 → ℕ := ![143, 77, 14256, 13824, 2160, 432, 1, 1, 3024, 2160, 1, 456192, 4752, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels78 : Panels := ⟨1, 432, 1163808, [], subDigits 0x8 15676 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xbffffeffefffefbfffff3fbfde7ffffffffebffffffff7fffbef7ffffffdffffffffbff7a7fe79e5db59b4a3fb7d36592000370fb05a, [2695, 2696, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2712, 2713, 2715]), (0x1000100000000040008000000001000000000000041000000000000000004000100000000000000000800000000000000000, [2695, 2697, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2711, 2712, 2714, 2716]), (0x8000000800000020000000000084800861a2486494c0402c9a6dbbfc8e00200, [2695, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2712, 2713, 2715]), (0x400000c0002100000000004000000000000000000000000000000000000001000000000200000000000000001041a5, [2696, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2711, 2713, 2714, 2716]), (0x1000000000000000000000, [2696, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2712, 2713, 2715]), (0x20000000000000044000000c00, [2697, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2711, 2713, 2714, 2716]), (0x400001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2711, 2712, 2713, 2714, 2716])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs78 :
    Inputs 5443200000 840 181 1080000 5201511 0 2 need78 base78 gridL78 gridH78 panels78 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows78 : panels78.ok gridL78.out gridH78.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected78 : Needed14_78 :=
  bands doneL78 doneH78 inputs78 rows78
    (xs := needed14_78) (by decide +kernel)

end SunCheck14
end

-- Raster14R079
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL79 : Grid := ⟨12, 985, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 83, 89, 95, 99, 107, 111, 119, 125, 127, 134, 143, 149, 159, 161, 167, 174, 179, 199, 223, 224, 239, 242, 251, 255, 279, 299, 314, 319, 335, 349, 359, 377, 399, 559]), [(12, [0, 143, 286, 429, 572, 715, 858]), (0, [0, 44, 187, 374, 539, 649, 682, 759, 781, 814, 869, 880, 979]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 253, 264, 286, 297, 341]), (6, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 441, 560, 665]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 39, 41, 44, 47, 53, 55, 62, 69, 79, 80, 83, 104, 107, 119, 179])], subDigits 0x2222222000002202291238bf3e2cefffefe8000000000000000000000000000000000000000000000000000000000000000444444400000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdddddddfffffddfdd6edc740c1d310001010000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbbbbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000008 3764 0x400000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbbbbc0000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL79 : gridL79.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH79 : Grid := ⟨7, 1362, (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799, 1119]), [(1, [0, 64, 128, 192, 256, 448, 640, 768]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 715]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 75, 85, 100, 115, 135, 155, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 715, 835, 955, 1115, 1255]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799])], subDigits 0x4860140840011046001040615005004875148651407150c691793756cde5196d5099d5482100004168d552020004010406220341108300400104001508c7100705400414004241591607156141150424c94214974450c125054509cd9207a57dc73315775c5a35175755cc57b41459fc7377d77cc53197771cff57f7477dff5137d57ddf7ff7577dd77567dffe55977f55fcd41ffd515df7bfd7d7c58d355555fd7d761f45f5c755ff571dc6f75fdf5d74181d25d5c194ff752dd035c5375fff31dd5535dd317f571dd27575c73dc616ffd73ddd77fff77ddf33fe5747fd77ffe7dffff777f7fffff75f777ffff77fdff7dff7ffddfdffffffff7ff5fdffdffbfdff7fff7df7ef75fffdfdffdfffdffdffff7dfff5fff7dffdffffffffdfff7757ff7ffdddfffd7d5ff77ffdd7ff575fdd7ddd77f7f7ffff75ffd77fdf7f7f7dfdfdff3fd7dfffff5ff5dffdfd55fffdfff7f7fff7fdffffddfffd7777dffd7dffddff7ffff7ffdffffdf7fffdffdffffddf7f7dff7fffdfffff7fdffff7dfffdfffffff7f7fffdffffffffffdffdffffff5fffffffff7ffffffffffff7fffffdfffffff77ffffffffffddfffff7ffffffdfffffd7ff7fffffffffffdfffdffffffff7fffffffffffffff7dffffffffdffffffffffffffdfffffffffdfffffffffdffffffff7f7fffffffffffffdffffdfff7fffffffffffffffffffffffffffffff7dffffffffffffffffff7ffffffff8 4988 0x800000000000021080000000000008000100000000041808000400088000180428000000c0208060006010463008a221460791a711507319cf6dc275bcdf7ffbfed7fbf969fdfeb8000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH79 : gridH79.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R079
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need79 : Fin 14 → ℕ := ![1001, 11, 891, 512, 5, 27, 1, 7, 27, 5, 1, 456192, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base79 : Fin 14 → ℕ := ![1001, 11, 14256, 13824, 2160, 432, 1, 7, 432, 2160, 1, 456192, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels79 : Panels := ⟨1, 432, 1177753, [], subDigits 0x4 11968 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x88888880000000000000000000000000000000000000, [2726, 2728, 2729, 2730, 2731, 2732, 2733, 2734, 2737, 2741, 2742, 2744, 2745, 2746, 2748, 2749, 2750, 2751, 2752]), (0xffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7777777ffbbbbbbbfffffbbfbaddb8e8183a62000202, [2728, 2729, 2730, 2731, 2732, 2733, 2734, 2737, 2738, 2741, 2742, 2744, 2745, 2746, 2748, 2749, 2750, 2751]), (0x44444440000044045224717e7c59dfffdfd, [2728, 2729, 2730, 2731, 2732, 2733, 2734, 2737, 2738, 2741, 2742, 2745, 2746, 2748, 2749, 2750, 2751, 2753]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000, [2729, 2730, 2731, 2732, 2733, 2734, 2735, 2737, 2738, 2741, 2742, 2743, 2744, 2745, 2746, 2748, 2749, 2750, 2751])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs79 :
    Inputs 5443200000 840 301 1080000 5123859 1 2 need79 base79 gridL79 gridH79 panels79 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows79 : panels79.ok gridL79.out gridH79.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected79 : Needed14_79 :=
  bands doneL79 doneH79 inputs79 rows79
    (xs := needed14_79) (by decide +kernel)

end SunCheck14
end

-- Raster14R080
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL80 : Grid := ⟨6, 1057, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 251, 255, 279, 299, 314, 319, 323, 335, 349, 383, 399, 404, 419, 447, 449, 479, 524, 539, 559, 566, 599, 639, 647, 671, 674, 699, 767, 799, 809, 839, 863, 899, 1007]), [(6, [0, 1024]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 59, 62, 63, 69, 74, 79, 80, 83, 99, 111, 127, 134, 149, 159, 161, 174, 188, 209, 223, 255, 279, 314, 319, 323, 335, 383, 404, 447, 524, 566, 671, 767]), (0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 14, 15, 17, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 59, 62, 63, 69, 79, 80, 83, 89, 95, 107, 134, 143, 159, 167, 179, 188, 191, 209, 215, 223, 251, 255, 269, 279, 314, 319, 359, 383, 404, 431, 447, 479, 485, 511, 539, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 59, 62, 63, 69, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 139, 143, 159, 167, 179, 188, 209, 215, 223, 239, 255, 269, 279, 287, 314, 319, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023])], addDigits 0x8000000010000004aff 6148 0x257fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff84afffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffff6a0000040000000000000000008000008000000000000000000040040000000000000000400001ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffb500ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffeffffffffffffffffeffffffb500ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff095ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedc0000080000000000000000010000010000000000000000000080080000000000000000800003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffff7fffff7fffffffffffffffffffbffbffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffc010000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL80 : gridL80.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH80 : Grid := ⟨12, 1677, (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045, 1177, 1309, 1397, 1474, 1573]), [(8, [0, 15, 45, 105, 225, 465, 945]), (11, [0, 99, 297, 396, 693, 891, 1485]), (0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287, 1573]), (5, [0, 3, 9, 12, 21, 27, 45, 57, 93, 117, 189, 237, 381, 477, 765, 957]), (3, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 235, 265, 315, 355, 475, 535, 635, 715, 955, 1075, 1275]), (12, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045, 1177, 1309, 1397, 1474])], addDigits 0x13100080981088a00b22020204a8c80aa22120042884909228021026220a3ab0aa32226a42daab1d2200a8b32860888b29830b85ce6d2b1180943a9032466c66c11081ea6a04c2d3f2086911262225c468183f31a2a184b6ba282a9a0c33a02afeba983132c889921bace5c8b2da5a4e9fc959f2c86c8089a0b57e6aab794f0ec827d7aee6c7dcab3a3b26726e8596d230be5f318aedd7da9bba9e862ed3a9a1362b66d279b1d69ea5989165d04f66334d88ae1863120fa68e8833b71a4c625aaea7198a931b649e0a3999392f33382e9ae8e6aebdbd33b87d9c19b3f61e8e976b338a8f619adbe3deeb219a0365fecc223633eca6493be62dad469bebb66dea8eada52e28ffcf3ba1f6ca421a59383eb83ea26ad0d689a5b743ecfe7ebf929e64e6da75e25f7cd2e9b7def92cbedb659e59617fd425aedb7b97273fce0cf6f253ef8acae98ee8dd966825e05ffc87ef6deaeefd9b64ded76da7ae3b75bbdb2b936ae0effbeef0093ce73f3e978979933bb5fe5dbcbed526fa5b6fdb197fbffb3bb7d9fd9bd96f7edf6d7ffdf696f3c99b99e7ae4d33dffff79ae1ba97ff779bffa99fcbf79edbfd7e6b35dfffe7d7febd9edd76f6ffbc3efbe7dfffbf935faff7d9b3bf7faeaffb7cf4dbedf9fba9b6fd7ffbeb759eff97b7ebe5ced9fff7ffbff7f72efbeff7f3db7fffefffdebf3ff6efffefe9fffffffff7bfb4dfffbbaeffefffffbf9fcbedfbd973f7fff7dbffffff5bfffbff7bf3bddfbfffeefbffffdffffffb5f7fffcff7fdfbffffffffbefbfff7ebffbf6e7ffeffff7bf7fffeff2fffddfcff7fbfff7affdfff65fefdaebefb6fbfff7ff7ffe5ffbfffffffffffdffffb5ff7dffdfbb76fefff7ffffcfffff7ffffb7ffffdfffffbfeff7f7ddffbbfffff6ff7ddf7ff7ffffeffffffeffffbff77ffffffbd7dffffdfffdfff77ffff7ffffffffffff7ffffffbfff7fff7fffffffdfbffffffffffcfffdfdfffff7fffffdbbffefffefffbfffefdefdf7fffbfef7ffffff6fffdffd7ffeebffddfbffffffedffffbfffffffdecfeffeffffffffefffffffd7fbfffffffffffffdfffff7ffffbffffffffffbffff7fffffffffffff7ffffff7ffffffffffbdfffffdffffeff6fffffaffffffffffff7ffffefff7feffbfffffefffff7ffffffffe7fffffffffffedf7fffbffffffffb3ffff7efffffffdffffdfffffffffffffbedffffffffffffffff7fffffffffdfffffbfffeffffffffffffffffffff7fdfdffffffbefffffffffffffff7fffffffffffffffff5ffffffffffffdfffffffddfffffffffffff7fffff7ffffffffffffffffffff7fbfbfffffffffffffffffffffffff7fffffffffffffeeffffffffffefffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffd7ef7fdfffffffffffffffffffff7ffffffffffffffffffffeffbffbeffffffffff7ffedffeffffffffffffffffffffffffffffeffbcfffffffffbfffffffefffff7ff7fffffff7fbffdffff7ffff7fffdfefffef7ffbff7fff7ffffffffffeffeefbfbfffffffffffdffffeffffffffefffffefffffffffffffefffdff7ffffffffffffffffffff7f3fff7fffdfff7ffeeffff7fffffbffedffffffffef7ffffffefefffffffff5fffbffffdffcffff7ffffffffffffffffffdfffffffffff7ffffffffffffffffeeffdfbfffffffbffbfffefffffffff7fffbffffffffffffffdfffffffffffff7fffd7fff7ffff7ffbffffffffffdfefffffff7dfffff7f7efffffdfffdf7fffffeff6ffedffbfffffffffffffffffffddfffffff5dffffdbffdfdfffffffffffffffffffffffff7ffff9fffbfffffe7fffffddffdffdbffeffffdfdfffffffffffffeffeffffffffffffeffcfffffffffffff7fdeddffffffffffffffffffffffffffbfffffdffffefffffeffffffffffefdfffffffffffdffdeffffffdffffffdfffffbfdfffffffffffffbfdfffffffefffdffff6fffffffffffffeefbfdfffffdfdffdfffdf7ffdffdfffffffff97fffff7fbffffffffffffefffffffbfffffbfffefdfffffdffffffffff7ffffffffffefffffffbf6ff7fffffffffbfdffdbffffdfffdfdffff7dffdff7ffffffde7fffbffffdfffff7fbffbfdffffffefdfffffb7ffeff7dfffffffffffff77dfddfddffff7fefffffefffffffdafbffffffdffffdffffffffffffffdffffffff7eebf5dfffefffffffffff7fffdfffdffffffffffeb7ffffffdffff7ff7ffefdffff6fffd7eff7defffffffffffbfffcbbffffffdffff77fbfdffffeffff7cfffbfefffffffbff76ffddffbffffffe4fffffffffffdfffbf4fffdf5ffff27ff7fffbffdf7bfdfbff7ededfffffefffbbffeeffffeffbbfffffefeff97fefffffbfdfffffffdfbffbffaefbff7fbbffffbfdfbfbf6fffffdff7dfdffdfff977f7ffbfdffff7fffffffbefffdef9efbafffff7dfbfdfeffdff7fffff5bf6ffbbbffffffdffffbfdbeffefffffffffdfff77ff7ff9b3ffe7ffffbffbfbf7beffffffef7dfff9f7fffbffbffbbffbff7d9ffb3ffefffff7dfafbfcfedfbff6dfe4df6fffbbddbfbeffefeefdfdd7fffcbfddff9edf7fdecb79bfff3cd3dffff7ff7fffefe8df7ead8cfb3ffeedddfbffbdf7dff7dfff7ff679fd7fcfe7ffdfbf9fffffb3ff7eff5efc9bffeff7cdefbffee5f7fbe7dfddffffedaf37dfe7bf9ff79efffedbfbeefefeefbaebfddfc96c9ffff5f759fdf3ff6edfd9effddfafb6fbe7bafda49feffff7c8e5dfefbc9f4d6cd67de5367faeb2cfeffb4d2cfeef2dab99b3b2f9cedecbf517cdfef66bbad7cf8cfe5bfff6cd069fcb2cea69e54acdeeeee9ae9ae9a89f7f7b377cc89ddba493494c937d458ac9f69e6e6492b923b2a966acdfa6924a285a6b6c265bbca1632566475492d94006292416a86482c9af93c0ac84d78692592c0a4538075901180f8496496690e84665490c92282442cb2a280d2408845482410688c420074 1124 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH80 : gridH80.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R080
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need80 : Fin 14 → ℕ := ![143, 11, 456192, 25, 1, 189, 1, 1, 675, 1, 512, 891, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base80 : Fin 14 → ℕ := ![45045, 3465, 456192, 1575, 1, 945, 1, 1, 4725, 1, 512, 31185, 3465, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels80 : Panels := ⟨1, 315, 4228, [], subDigits 0x8 18276 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 29, 32]), (0x7b50000000000000000000000000000000000000000000000000000000000000000000000000000, [14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27]), (0xfffdffffffffffffffffffbfffffbffffffffffffffffff7df7dfffffffeffffffffdfffff, [14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29]), (0x800800000000000000000000000, [14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29]), (0x100000000000000, [14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 28, 29, 33]), (0x48ff00000000000000000000000000000000000000000000000000000000000000000000000000, [14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 28, 29, 32]), (0x4000004000000000000000000000000000000000000000000000, [14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]), (0x200000, [14, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 33]), (0x20000000000000000000000000000000000000000000020020000000000000000000000, [16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs80 :
    Inputs 5443200000 840 142 1080000 1399335 4 0 need80 base80 gridL80 gridH80 panels80 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows80 : panels80.ok gridL80.out gridH80.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected80 : Needed14_80 :=
  bands doneL80 doneH80 inputs80 rows80
    (xs := needed14_80) (by decide +kernel)

end SunCheck14
end

-- Raster14R081
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL81 : Grid := ⟨11, 1226, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 71, 74, 79, 83, 89, 95, 99, 107, 111, 119, 127, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 224, 239, 251, 255, 269, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 419, 431, 447, 479, 485, 503, 511, 524, 559, 566, 575, 639, 647, 671, 674, 719, 755, 767, 799, 809, 863, 895, 944, 959, 971, 1049, 1079, 1119, 1133]), [(0, [0, 11, 22, 33, 44, 154, 187, 253, 297, 374, 385, 517, 583, 605, 649, 693, 759, 781, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 19, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 62, 74, 95]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 29, 31, 34, 41, 44, 59, 62, 63, 71, 74, 79, 80, 89, 104, 134, 174, 224, 239]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 682, 693, 759, 781, 814, 869, 880, 979, 1045, 1089, 1144, 1177, 1221])], subDigits 0x137fff000000000000000010703f1fffe6ffffafbffbfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec8000ffffffffffffffffef8fc0e000190000504004000100000000000000000000000000003fd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc026fffe0000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000026fffe0000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc026fffe0000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffe00ffffffffffffffffef8fc0e00019000050400400010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000003fd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000002002db5fffffffffffffffffffffffffffffffffffffffffffffffffffec81ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec81ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd90002 3544 0x26fffe0000000000000000002002db5fffffffffffffffffffffffffffffffffffffffffffffffffd90002000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL81 : gridL81.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH81 : Grid := ⟨13, 1570, (4, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 26, 27, 35, 41, 47, 53, 55, 62, 71, 80, 83, 107, 111, 125, 143, 161, 167, 188, 215, 242, 251, 323, 335, 377, 431, 485, 503, 566, 647, 755, 971, 1007]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (5, [0, 27, 81, 108, 162, 189, 243, 351, 405, 513, 729, 918, 1053]), (8, [0, 27, 81, 108, 162, 189, 243, 351, 405, 513, 729, 918, 1053]), (3, [0, 16, 32, 48, 64, 112, 160, 208, 272, 352, 496, 640, 832, 1072]), (9, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 182, 245, 329, 371, 497, 560, 749, 1001, 1127])], addDigits 0x58001a2200001808c040044380008008002442008619a680c1a01008101a0b08134c4088410158490088786010412086a84290c2b4d01810120196034167c26908018822e90924010d3e02112c10b40052101692061602c212c46e0cc959050201404d933dd36125c218a59043d0262000904084a010219085c0b80c1195501831b6422658120c4a109519da00c209335340544a1c621036543149a0ec419434cca0dc250510438ed21bc2fac0067a0819895bac0e736a066b7459e860c4f5ec1c04f0a6137112537845308336d1436ae96dbc5a7d509e5a26990d360e7d9618ee76e24c309cef7acf502bd462205f4d9fda4fea73fb55f5e195d9ddf6fb7fdcde7d87919f4f79eb27fbc915e9e13bbb699d5f0d6b9aa5f2df5b5eda7fdf9bdb726f33ede92df9ef7128f9755df76da9a3e7c0567fbe96e96fd6d7dff6dbff5c53dc9de1fbbf7ae746af6ffa67fe7d7dbcd7fff79aff6fd64d7b5e17f4a25e7256bc1fd7cb36bbabcf7ef9e5ef3b618f5ef7f3ff5d1c53777eedcadbdbec564fdfff697d9ff9fec7b9f5fbc5e6bad8f9db7bfddfdd53ff710ff7ef7dc5df7d77dd6e8b7dbd9edfff97b9fe16db6f2a7f7fc8fe5a76fa6d7f5f6dffdbcfffdbcfc7dfe1afdfdfb7d73dcedf5fff57dffff9ebfffafd666bedb3ff6dffdffffafffcb6bb7fffdfeffb9feffefe3fefef7f7efff972fd7fe7ff6ffbeff1fd7f7ebe7bff7fdffffff3ff7edde7ffffbfbfffeff7dfbffbfffdf57c7fffefeff7dffd7fffffffffffffefbe7f9bfd7f7fff7dffd7ffff5dffefbff7defffeff5ffffffbef6ff6fefd5fdfdbdfe7fffdefd7757fefdffeffe7fdfdffdfff7ffbe39f7fefddfbfbfb7defe9ffffff3ff7ff3fddf7befffcfedf7fbf7ffffffbffebfffef9feffeff9ffefefffbdfd7fb7ffdffffff7bfebdf7feffffffd9fdfceffdfffffedfffffbfffffdfffffc75fffffffef7fddffffffeffffff7f7fffdfedddfdff7ffdffffffffffffdfd77fffffffff77fdffffdffffdffefffffff7ffffdfffffffffeffffffd7ff7feffffffffffffffffdfffffffffffdfffff7ff7fffffafffffffffffffffefffffffffffffffffdfffffffffffeffffffffffffffff7ffffdfffffffffffff7ffffeffdffbfbfffbfdfffffdfffeeffdfbffffffffbfbffbffffff7cf7effdfbffff7f7fffff3fffffefffffffffbfffdfffdfffffffffffffffffff7fffdfffdffffffffdffffffbffffffffffffffefffffffffffffffffbfffdfffffffffdffffff7fffffbffffffeffffffffdefffbffffffffffffefeffffffdfbffffffffbffffffffffffffefffffffffffffffffffffffffffdfffffdffffffbfffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffeffffff7f7fffffffffffffdfffffffffffffffffffffffffffffdf7fffffffffffffffffffbffffffffffffefffffffffff7fffff7fffffffffffddffff7ffffffff7fffffffffffffe7fffbfffffefefffffeffffffdffdffffffffffffffffffffffdfffffffffffffffbfffbffffffffbffffff7ffffffffffffffffffdfffffbfffffffffffbffffffffffffffffffffff7ffffffdfffffffefffff7ffffffffffffdfffffdfffffffffffff7fffffffffffffbfffffffffffffff7fffffff7ffffffffffbffffffffffeffffffffffffff7dfffffffffffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffbeffffffffffffffffffff7fffffffffffffffbfffff7fefffffefffffffffffffbfffeffffffffeffffffffffffffdffff7fffffffdfffffdfffffffffbffffffffff7fffffffffffffffffffffffffff7ffffffffffff7fffffffffffbfffffffffffffbfffffffffffffffff7ffffffffffffffffffbfffffffff7ffffffbfdfffdffffffffffffffbfffffbffffeffffffffffffffffffffeffffffffffffffffefffffffefffffffffff7ffffeeffffdffeff7ffffffff7bffffffffffffffffffffffffffff7ffffffffffbfffffdffffff6fffffdfffffffffffffffffffffffffffffffff7defffffffffffffbffffeffffffffffffffff7ffffeffdfffffdffffffffffff57fefdffefdfffdfdffdfff7ffbffbeffeffffffffbfffffbfffffffff7fffffdf7fefffeffffffdf7fffffffffff7ffeffffffffffffefeffffffdffb7ffbfffffffffe7ffffffffffffffdf6fffffeffffffffffbff7ffffdbf7e77fffff7fbfbf9fffffdfeffffff7f7fff5fedfdfffffffd7ffffffdf7dfdff7fffffffffffffdffffdffdffffefffff6dffffddeeffbffdfe7fffffffef7f6dfffffffeff7fffffffbfffffeffdedb7ffdf7fdff7b7dfffa5dbfffadfedffff7fffdf7ffdff7ff6ffcfffffebbdfaffbffffffdf7fff7df7ffeffffb7df7fecfbffde9b7dffdbfdffff6dffbeafbdfb6f97bffdbebf79ffcffd7cf3cdfdfbffffff6ff7fb7f7fffeff6f77ffb9eefd7ff5fb7db6be7ffefff7f7d4fff4fbfdfedf79ffdf5df7dbeaef4f6f37bff5efbfcfbedfcf9fdfd32f96ddb6db5ff7dbefb7f3fee6f2f974d86bf7d3edf4c771bfd5e9adf3f9fe7adffebbd9a2ba7cf7d27f7fdf5bafbf0daefaefb7fbffaef3ed369e7bfadf5bf7de48bfdf09dcdf4ffbf86bfff36996fe5bf6d7fdfdde5fb6fbdf37f96fdefbc925db2aff9b6d4f1f7f03b37d34bf497e967ff6b65fb2d21fc4fe0dfdfb553af54b7fd37df3e37de6befdb5d7d767b07990d0bdb41271b297c1befe59b5555d7bf64b2e5a5b2c5ed3b59fdae0c219b2d35756fa5f62727a35734be4e8c9b735c9a5de0d2592c3c2dbdbf4f2c016da0a7c9b4bec0e7b68be6b74196924e6f564b041f0b2487013737004700396d102826965904a6c14de4e2689041a0a2c92182e124208002c6c12cf002bc4601047059a084d8a736850e12094c94492cb35d0d8758241020349e10679881108a03b0920914f0c02182412dd081258769a0b0a12493240692ca84d210029044d21248021a58040258212a0224202d244c0405802d80d81130920a00028093026980c24b04104b208380040001208100002001000b0020180100003021200404302400800100101000801 1056 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH81 : gridH81.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R081
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need81 : Fin 14 → ℕ := ![143, 11, 6237, 512, 5, 27, 1, 1, 27, 35, 1, 456192, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base81 : Fin 14 → ℕ := ![45760, 11, 6237, 2560, 320, 8640, 1, 1, 8640, 2240, 1, 456192, 11, 45760]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels81 : Panels := ⟨1, 320, 1226, [], subDigits 0x8 18968 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x9bb200000000000000000000000000000000000000000000000000000000000000000000000000, [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 25, 27, 31, 33, 34, 35, 36, 37, 39, 40, 43, 44]), (0x4df8000000000000000000000000000000000000000000000000000000000000000000000000, [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 25, 27, 31, 33, 34, 35, 36, 37, 39, 40, 44, 45]), (0xff64000003ffffffffffffffff3e3402800000000000000000000000000000000000000000000000, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 27, 31, 33, 35, 36, 39, 41, 42, 43, 44]), (0x7fc000000000000000041c090000000000000000000000000000000000000000000000000, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 31, 33, 35, 36, 39, 41, 42, 44, 45]), (0x800b01000064000141001000040000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 31, 33, 35, 36, 39, 41, 42, 43, 44]), (0x6c7fff9bfffebeffeffffbffffffffffffffffffffffffffff, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 31, 33, 35, 36, 39, 41, 42, 44, 45])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs81 :
    Inputs 5443200000 840 61 1080000 5767072 1 0 need81 base81 gridL81 gridH81 panels81 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows81 : panels81.ok gridL81.out gridH81.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected81 : Needed14_81 :=
  bands doneL81 doneH81 inputs81 rows81
    (xs := needed14_81) (by decide +kernel)

end SunCheck14
end

-- Raster14R082
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL82 : Grid := ⟨6, 1117, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 104, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 191, 199, 209, 215, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 349, 377, 383, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049]), [(2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 27, 31, 34, 35, 39, 41, 49, 53, 55, 63, 69, 74, 79, 80, 83, 95, 99, 111, 127, 149, 167, 174, 223, 255, 269, 279, 287, 299, 319, 349, 399, 447, 479, 539, 559, 629, 639, 699, 799]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 95, 104, 107, 111, 125, 127, 134, 139, 149, 159, 161, 174, 179, 188, 209, 215, 223, 224, 255, 269, 279, 287, 314, 335, 349, 377, 383, 399, 404, 447, 524, 566, 671, 674, 755, 767, 944]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 314, 319, 323, 335, 377, 383, 404, 431, 447, 485, 503, 511, 539, 559, 566, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079])], subDigits 0x2fffafafbefbbfbfdffffeffffffffeffefffffffbffffffffbeffefffdffefffffffefbfffffffffffffffffffffff00014141001101008000000000000000040000000000000001040040008004000000000000000000000000000000003ffffffffffbffffdfffbffbffbefffffeffffbfffbfffeffffef9ffbfdbffffffffbfffbfffffffffffffffffed800bffffffffbfffffbffffffffffffffbfffffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffc0000000000400012000000000000000000000000000000000000400002400000000400000000000000000000000000fffffffffffffffbffffffffffffffffffffffffffffffffffffefffffeffffffffeffffffffffffffffbfffffffffd0000000010000000010010000000010010000000400000000010400000400000000410400000000000010000000400ffffffffffffffffffbffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffc00000000000000000104004004100000100004000400010000102004000000000000000400000000000000000123ffffffffffffffffffffbffffffffffffffc 2956 0x10000000010400012010000000000010000000000400000000000400002400000000410000000000000000000000000bffffffffbeffffb7fbffbffffffffbfffffffffefffffffffffffffff7ffffffffffbefffffffffffffffffffffffc0000000000400002010000000000000010000000000000000000000002000000000000000000000000000000000000ffffffffffeffffb7fbeffeffefbfffffbfffefffeffffbfffffe7feff6ffffffffefffeffffffffffffffffffb60000000000000400002010000000000000010000000000000000000000002000000000000000000000000000000000000bffffffffbeffffb7fbfffffffffffbffbffffffefffffffffffefffff6ffffffffefbefffffffffffffbffffffeffc000000000000000000000000000000000000040004000100000060040040000000040040000000000000000001280000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL82 : gridL82.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH82 : Grid := ⟨12, 1379, (9, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 179, 191, 239, 255, 287, 319, 359, 383, 479, 511, 575, 639, 719, 767, 959, 1151, 1279]), [(8, [0, 25, 75, 175, 375, 775]), (0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (2, [0, 33, 99, 132, 231, 297, 495, 627, 792]), (5, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399, 511]), (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 319, 341, 429, 539, 693, 814, 869]), (12, [0, 11, 22, 33, 44, 55, 77, 88, 99, 154, 187, 209, 253, 264, 319, 341, 385, 429, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089])], subDigits 0x10c1308019338f170ba885a8a9802a90558507282d1600c116cc1900cd76f98440bcc88a57c1310612b0578789880e9390d4943cccca5f0e90616cd24109d2cc48d07876b5ce1878c8f5fc19e5ffde9cc0dffd1d1ddab93704ff7ddfcdff0eb7e5ffdf1aedff7cbdf4fdbe9ffe3effd7dddf7db7d2af25dbfb37fa7bcffbff3fffdf3fb6db7ffd5f78fffcfffefbfe7fefffffb7efdffdfffffdf3f7df7ffffb6fbffaffdefff73fffbb7bafff9ffeefefe6dff7fffffefffcffdfb7ffedebffeffdfdfffcdffdfefffffaffddbef9ffbefffeffffff6d7effeeff7ffdfeffcfbdef7f7ffffffffffffffffffffcfefdffecfdeefdfffffdfffddfffbffffff9dfdbfffdfffdfffffdffffffffb7ffbdbfffffbbffbfffffffeff9bdfbff7ffb7fbfbb7f7ffffffdfbffbfdffffffb8ffffffdfffffbfffffffffffffffbfffffffbfffff7ffffffffffffffffffffffffffffeffffffffffbbffbf77fffffdffffffffffffffeffffffbbfbfffffdfffbfffffffffffffdffffffffefffffffffffffffffffffffffffffbf7ffffeffffffffbfe7fffffffffffffffffffbffffffffffffffbffffeffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 9896 0x8000000000000100000010001002000000000004000200000000000004000000020000020042000100000002c0000a00000901002004003002000141200100a004808010010040650180a11040c0154200c008001008104040144860602b217438740048501d20606b66b2b03550d83c5e60646b6e383c35fb7e5cffe8fe00000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH82 : gridH82.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R082
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need82 : Fin 14 → ℕ := ![143, 11, 891, 12800, 1, 189, 1, 1, 675, 1, 1, 456192, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base82 : Fin 14 → ℕ := ![54054, 4158, 12474, 12800, 1, 378, 1, 1, 9450, 378, 1, 456192, 4158, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels82 : Panels := ⟨1, 378, 4468, [], subDigits 0x1 14968 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000, [12, 13, 14, 15, 16, 17, 19, 21, 24, 26, 28]), (0x10000000010000000000000000000010000000000400000000000000000000000000010000000000000000000000000, [12, 13, 14, 16, 17, 19, 21, 22, 23, 26]), (0x10000000000, [12, 13, 14, 16, 18, 19, 21, 22, 25, 26, 28]), (0x400002000000000000000000000000000000000000000002000000000000000000000000000000000000, [12, 13, 15, 17, 19, 21, 23, 24, 25, 27]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000, [12, 13, 15, 17, 20, 22, 23, 25, 26, 28]), (0x10000000000000000000000000000000000000000000000000000000000000, [12, 13, 15, 18, 20, 22, 23, 25, 27]), (0x400400410000000000000000000000000000000000000000000040000000000000000000000, [12, 14, 15, 16, 18, 19, 20, 21, 23, 25, 28]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000, [12, 14, 16, 17, 18, 19, 21, 22, 23, 25, 26]), (0x10000000000000000000000000000000000000000000, [12, 14, 16, 18, 19, 20, 22, 23, 25, 27]), (0x5050400040400000000000000000000000000000000000400010000001000000000000000000000000000000000, [12, 14, 16, 18, 19, 21, 23, 25, 26, 27]), (0x2fffafafbefbbfbedfefbefbffbeffeffeffffbffbbfffefffbef9efbfdbfeffffffbefbbfffffffffffefffffed800, [12, 14, 16, 18, 19, 21, 23, 25, 26, 28]), (0x400, [13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 28]), (0x400000400000000400000000000000000000000000, [13, 14, 15, 16, 19, 21, 22, 24, 25, 28]), (0x400000000000000000000000, [13, 14, 16, 17, 18, 19, 21, 22, 23, 25, 26]), (0x4000400010000002004000000000000000000000000000000000123ff, [14, 15, 16, 18, 19, 20, 21, 23, 25, 28])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs82 :
    Inputs 5443200000 840 37 1080000 5262908 4 0 need82 base82 gridL82 gridH82 panels82 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows82 : panels82.ok gridL82.out gridH82.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected82 : Needed14_82 :=
  bands doneL82 doneH82 inputs82 rows82
    (xs := needed14_82) (by decide +kernel)

end SunCheck14
end

-- Raster14R083
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL83 : Grid := ⟨10, 1196, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 167, 174, 188, 191, 199, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(10, [0, 1001]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 26, 27, 34, 39, 41, 44, 53, 62, 69, 80, 89, 104, 125, 134, 139, 161, 179, 188, 242, 314, 404, 447, 485, 559, 566, 629, 719, 755, 809, 944, 971, 1119]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 104, 107, 111, 119, 125, 127, 134, 139, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 377, 383, 404, 419, 447, 485, 503, 511, 559, 566, 575, 629, 639, 647, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 251, 255, 269, 279, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 503, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 1007, 1049, 1079, 1119, 1133, 1151])], addDigits 0x1000000000004000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffefeffbfffffffffffbff3fc303f1411011 10052 0xc03cfc0ebeefeeffffffffffbffffffff7fffefffffffeeffffbfffffffbfffafffff7fffffffffffbfffffffffffbffaffbeffffbfffffaffffbfefeefffffefffffebffffffefbffffffbffbffeffb7fffbafffffbfffffffffeff040005000001101040000040000001140000000001140140000100000004000001000000041000001004800040040000000000000140001000001000000000005000100001000000040040100005000104041100145141001000140140004105845140101104104144140100144140004104101045105005104041041104001141101040000041041041000008045101001100101040101041005105000049105104efbefeffbeffffffbfefafbfefbfbffbaefbebeeffebfffbfffefefbeffbfffffefbaffefbeeffffffff6ffffeffafffffffffefefbf041000000000101004001000000004000101000000000000000000004000000008040100000001101004000000040005001008000000000001000000000000000000000000000000000000000040000001000140000000000000000000001000000001000000000000000140ebbefaffbefaefefbbffffbbefbffefbfebfffeebaefffbfffeffefbffbefffff7ffeeffffafbaebefbaffafbafbfefaffeeb2ffbefb001004000001000040001000100040004100100000100000004041041105000000040005001001000004041001044000001001001000fbfffaffbffbefeffeffeffbefffbefbefffffffbbebffbeffefbafbffbfefaeffffeffbfbeefeffaffffffebeebeefbffaebbebfeff04000100100510104410004400400404410414000504004500110500400414514900110404010114414584410114010510514c044044fbeffbfffffaefefbfffefbffffffaffbefbeffffeefffbffffebefbeefbfbfff7fbeeffffefffeffebefbafbffbfefeefffb2ffbfbbebbebeffaefbefefbeeffffeffbfbbfbaeffebeebaebffbaffeefaffafbaebaeb6fbfefafbfefeebaebb7beefeefbefaefaeb6fbaebb14410110410410104410404410400504907ce81ffffbfebaffbebbfbeefbebaebeffeffaebeebfffaefb7beebeefaeffefafbbebeebf104105104101000000001004000004004141101144140100001100004045040009041104005005141144800045040105101049004144ebbefeeffefeefefbfefffbbfffffeeb7f8717e040101004000041040140000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL83 : gridL83.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH83 : Grid := ⟨11, 1313, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144]), [(4, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 168, 203, 273, 329, 343, 413, 518, 553, 693]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221])], subDigits 0x130ac3cdcf312db2d5ce3ad8fbcb246bbd6e3fa6eef84e9fac7deeaeb5fedbfed35bffeb9def35cff6bedefad67bcd7b79adedbefffcffffcbcfbfeeffbff6bffffbdffbffef7f2fffbff6fffeff7bee73edfbfffebbdef7ffff6ffffffbfffffff7fbfffbffffffbfe7ffeffeffffffffffef7dffbfbfffffffffffffffeffffff7f7fffefffffffffffffffffeffffffffffffffffbffffffffffb7ffffffffffeffbffffffbffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9164 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000200000000000000000000800000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000200000000000000000000004044000000000000000000000000000000000000000000000000000000200040000000000000000000840008000008000800000000000000600040001004000048000004000000000000000040000000000000000000000000040001000000000400000000100000200100000800000000002000040001200100800014200100808000104000290020200080009000008140140800210068801000b0004000190002001c00026024008820020004b082148a48410844042c8430164159104520a800009390020029340159148f228c58510486042e830101964500128900020904998c348863021a40a5084c2052e10c9628e035cc824012250064e6b2c2b4c3c940012aa582103443da1b480d21a0a034d2d455687909a525b284d613394c2918b5b214fe4252dcbe693574983bba5e49c1b5b11501fb320b4f25197fa69634ae5a79e2ff2924f70e9cd2fbac19617d9a0498de7493cbcf4b6b2da306979e53876feda9b38db517dfa78e67ed9d5d7ef2fbeff95474ff9cebfaffcb5ffdef9aafffb25d57f9ddebffa0dfb5ff92fffffffffffffffffffce7ef3ffffffffffffffff7fef9ffffee7ffefbb7bfffffdffffffcfffffeffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH83 : gridH83.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R083
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need83 : Fin 14 → ℕ := ![3575, 11, 456192, 1, 1, 675, 7, 1, 27, 1, 12800, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base83 : Fin 14 → ℕ := ![3575, 4752, 456192, 1, 1, 10800, 3024, 1, 432, 1, 12800, 14256, 4752, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels83 : Panels := ⟨1, 432, 570804, [], subDigits 0x4 14776 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x40000000000000000000000000000000000000000000000000, [1321, 1322, 1323, 1325, 1333, 1337, 1345]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1323, 1326, 1327, 1331, 1332, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1323, 1328, 1333, 1344, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1324, 1328, 1332, 1335, 1344, 1345]), (0x40000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1325, 1332, 1333, 1334, 1346]), (0x4000100000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1326, 1327, 1328, 1329, 1336, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1328, 1331, 1333, 1344, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1324, 1325, 1327, 1331, 1332, 1345]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1324, 1326, 1329, 1333, 1337]), (0x1000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1327, 1329, 1333, 1344, 1345]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1327, 1336, 1344, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1328, 1333, 1334, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1329, 1336, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1336, 1344, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1332, 1333, 1336, 1344, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000, [1321, 1324, 1328, 1329, 1330, 1332, 1334, 1337]), (0x40000000000000000000000000000000000000000000000000000000, [1321, 1324, 1328, 1329, 1332, 1336, 1337]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1324, 1328, 1331, 1332, 1334, 1336, 1346]), (0x40000000000000000000000000000000000000000000000000000, [1321, 1324, 1328, 1336, 1337, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1327, 1329, 1331, 1332, 1344, 1346]), (0x40000000004000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1327, 1334, 1336, 1345, 1346]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1328, 1329, 1336, 1345, 1346]), (0xebaefaefaefaefefbbefafbbefbfbaeb2e8203e000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1329, 1332, 1336, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1329, 1333, 1334, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1332, 1334, 1336, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000000, [1321, 1326, 1328, 1330, 1333, 1337, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1326, 1328, 1333, 1336, 1344, 1346]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1324, 1325, 1327, 1336, 1344, 1345]), (0x40000000000000000, [1322, 1323, 1324, 1326, 1331, 1332, 1336]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1324, 1326, 1333, 1344, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1325, 1326, 1330, 1336, 1344, 1346]), (0x4000000000000, [1322, 1323, 1325, 1326, 1331, 1332, 1333, 1334, 1346]), (0x4000000001000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1325, 1326, 1332, 1336, 1345, 1346]), (0x4004000000000004000000000000000000, [1322, 1323, 1325, 1327, 1332, 1337, 1345]), (0x104100000100000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1325, 1327, 1336, 1344, 1345, 1346]), (0x8000100000000100000000000000001000008000000, [1322, 1323, 1326, 1327, 1331, 1332, 1336, 1345]), (0x40000000000000000000004004, [1322, 1323, 1326, 1327, 1332, 1336, 1337, 1345]), (0x1000000000000000000000000000000, [1322, 1323, 1326, 1328, 1332, 1336, 1346]), (0x40000000000000000000000000000000000000000, [1322, 1323, 1327, 1328, 1329, 1331, 1333, 1337, 1346]), (0x1000000, [1322, 1323, 1327, 1328, 1332, 1336, 1337, 1345]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1322, 1324, 1326, 1328, 1332, 1344, 1346]), (0x1000000000000000000000000000000000000000, [1322, 1324, 1326, 1333, 1336, 1337, 1346]), (0x40000000000000000000, [1322, 1324, 1332, 1333, 1334, 1337, 1345, 1346]), (0x1000000000000000000800000000000000000000000, [1322, 1325, 1326, 1327, 1334, 1335, 1345, 1346]), (0x4000000000000000000000000000000000000, [1322, 1325, 1326, 1328, 1329, 1336, 1346]), (0x40000000000000000000000000000000000000000000000000000000000000000, [1322, 1325, 1326, 1329, 1335, 1336, 1345]), (0x1000000000000000000000000000, [1322, 1325, 1330, 1331, 1332, 1333, 1335, 1337]), (0x100000000000000000000000000000000000000000000000000000000, [1322, 1326, 1327, 1329, 1334, 1335, 1345, 1346]), (0x40000000000000000000100000000000000100000000000, [1322, 1326, 1327, 1329, 1336, 1345, 1346]), (0x4000000000000000000000000, [1322, 1326, 1327, 1331, 1334, 1335, 1346]), (0x4000000000000000000000000000000000000000000000000, [1322, 1326, 1328, 1329, 1335, 1336, 1346]), (0x40, [1322, 1326, 1329, 1330, 1335, 1336, 1346]), (0x1000000000000000000, [1322, 1326, 1330, 1333, 1337, 1346, 1347]), (0x1000000000, [1322, 1326, 1331, 1332, 1336, 1346]), (0x100000040000000, [1322, 1326, 1332, 1333, 1334, 1336, 1337, 1346]), (0x100, [1322, 1332, 1333, 1334, 1335, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1324, 1327, 1329, 1336, 1344, 1345]), (0x1004000000000000000000000, [1323, 1324, 1327, 1332, 1334, 1336, 1337]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1324, 1332, 1333, 1334, 1336, 1344, 1345]), (0x40000000000000000000000000000, [1323, 1325, 1326, 1327, 1336, 1337, 1345]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1325, 1326, 1336, 1344, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1325, 1327, 1329, 1336, 1344, 1345]), (0x8038e80ebaebeebaffaebafbeebaebaeb6fbeefaebaebaebaeba7baebaebaefaefaeb2ebaebb, [1323, 1325, 1327, 1329, 1336, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000, [1323, 1325, 1327, 1332, 1336, 1337, 1345]), (0x100000000, [1323, 1325, 1332, 1334, 1336, 1345, 1346]), (0x40000040000000000000000001000000000000000000000000000000000000000000000000000000000000000000, [1323, 1326, 1327, 1335, 1336, 1344, 1345]), (0x40000000000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1332, 1333, 1335, 1336, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000, [1324, 1325, 1327, 1329, 1332, 1344, 1345]), (0x40000000000000000000000000000000, [1324, 1325, 1327, 1332, 1334, 1336, 1337, 1345]), (0x100000000000000000000000000000000000000000100000000000000000000000000000000000, [1324, 1325, 1329, 1332, 1336, 1345, 1346]), (0x1000000000100000, [1324, 1325, 1329, 1333, 1336, 1337, 1345, 1346]), (0x4000000, [1324, 1326, 1334, 1336, 1337, 1346, 1347]), (0x4000000000000000000000000000000000000000000000000000000000, [1324, 1327, 1328, 1336, 1337, 1345, 1346]), (0x1000000000000000000000000000000000, [1324, 1328, 1335, 1336, 1337, 1345, 1346]), (0x40100000000000000000000000000000000, [1325, 1326, 1329, 1336, 1337, 1345, 1346]), (0x1000000000000000000004000000000001000, [1325, 1327, 1328, 1329, 1333, 1337, 1345, 1346]), (0x40000000000000000000000000000000000000000000, [1325, 1327, 1329, 1332, 1336, 1345, 1346]), (0x1000004000000105100000000000000004000000100100000004000040000, [1325, 1329, 1332, 1336, 1345, 1346]), (0x40000000000000000000000, [1326, 1327, 1328, 1329, 1334, 1336, 1337, 1346]), (0x40000000000000000000000000000000000000000000000000000000000000, [1326, 1330, 1333, 1335, 1337, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000, [1327, 1329, 1333, 1334, 1336, 1337, 1345, 1346]), (0x1000000000000000000000, [1327, 1332, 1333, 1334, 1336, 1337, 1345, 1346])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs83 :
    Inputs 5443200000 840 190 1080000 1347612 3 1 need83 base83 gridL83 gridH83 panels83 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows83 : panels83.ok gridL83.out gridH83.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected83 : Needed14_83 :=
  bands doneL83 doneH83 inputs83 rows83
    (xs := needed14_83) (by decide +kernel)

end SunCheck14
end

-- Raster14R084
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL84 : Grid := ⟨8, 1325, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1259, 1279]), [(8, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221, 1309]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 755, 809, 839, 895, 944, 959, 971, 1007, 1079, 1119, 1133, 1151, 1214, 1279, 1295]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295])], addDigits 0x10002002 10512 0x4004000000000000000100000000000010100120020000800000000000000000800010004000c0000002002000000002000000081400002000400000480000080002200000200000000000000000200000000000082000010000000000081bffffbbdff7fffffffff7bfbfffffdbffbffffff7d77f7fdbf5bffbff7ed3d1fdeb7ffdfffffff40001020000200000100108000000008000000000000000001100000800005045100000100000001a04a24a4ca2890806c9419cc34c920300841028a2586139c8cc841930221b44a3aa04a2586c869000040000008000000000200000000000300208001000000000000000000000000a00100000000028028900320a2000082586a30d225a4c021008a2096100e561948024c0887db20ea0120860b2084000002004120024000030100000000000000900000000800014000020004004002400410000000100000100022004000006000000800000100000004000010906900022000000000000000000800002030420114510000010c15080010c06110802510d94087090d800144048208800b0090102580139beffad4cd67fbdfe4daf98afbcfa5bbdfefb3df7c3f539994dd6fb237ff062d5017ed16baede53fffeffffffdffffffffefffffffffffffbfffffffbfffffbfebbffffffff7ffffd6ffbffffffffd02c08894064014804c20d3408041454a01053c020020100868814104144808024828020400004dffffbfffffb7ffffffffbdffffffffdffffffffffffffffedfafffffffffffefff7bfffffffffff4080502000104120002020040000224204100100820808080c000a44085353f0e14830f0000002bf7f7ff7fffffffffffffffffffbf7fffbffff7ffdbffdfffffffffefffdfffbff97ffffbb7fbef80000052402600080000410000040401080011002482031000490012620084900852001a810000a20080000000002000880c02a0000010000000000000004000143080004092160108401108000085bbe9f6dedd65dadfe4ff7b0df6cda7b7ddffb37d76d6eb1ed44fef927f65c3fdf5d7ff75db5de5c00090050010002001001080200000480000080000000000091080008000003201000040002000077fb5da7b35d76bff9b69e433cbb69fcf67bfd975925bec6351b7be48fdd67bb5c05fb5d279379602000004114400000000014080102002120004100100081100804000c000080001b40000100904197ff7edfef77fedff7fa7ffdf2dfafffffffbfff7db6fbbbfe5d7fba3ff582fdf13ffdf79eddf7d66df5dffbfdf77ffddbebf5fffffbffbf3df6dffffffbfeff2f6cbf7ef5959df3dbf9b4fffffde7fff5dfdf75d77f7fff79f57bfff79fcfe7bfdd77d37ffc73793dff7dfdfebbbdfa5fb7fff93ffe160800100800020001920009069000001008020041209003019108242004321142600860b2110420c02802120000100002080000010500c26100000030124020082900500904010036012020110001a69fb92598cff5ffc9a4925db79f7952bf5d71bedf7f97b358f65f7465db281a82abfaad3fdbc81800010084a00000020120010100141000000200003202091820a00112003e508be00008104482200080681114912000c80417984810400010004514450005091480030040541801410004410410c6000000400210000000200020000008000010000001000022200000000800015020080020040000808000804001000000000044800401480000010400301400490010001000111000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL84 : gridL84.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH84 : Grid := ⟨13, 1541, (3, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 26, 29, 31, 35, 39, 44, 47, 53, 59, 63, 71, 79, 89, 95, 107, 119, 127, 134, 143, 159, 179, 191, 215, 239, 255, 269, 287, 319, 359, 383, 431, 479, 511, 539, 575, 639, 719, 767, 863, 959, 1079, 1151]), [(0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (1, [0, 55, 110, 165, 275, 385, 440, 605, 825, 935, 1265, 1430]), (5, [0, 3, 9, 12, 21, 27, 45, 57, 93, 117, 189, 237, 381, 477, 765, 957]), (8, [0, 3, 9, 12, 21, 27, 45, 57, 93, 117, 189, 237, 381, 477, 765, 957]), (6, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955])], subDigits 0x480080cb28020808b00a60028829900340968209820a0ca2086d329229a4cb48a4824882bac22dac4ce79c91ad6ec18c22abce63c2a5a9432f24a3086a528dea134f329a6d28d21a1cc369649b842e9a5ce1eea528cfd7bda698faae9c6ba7da698cebc927bb7aa696693692653edac9a6936b9692ed2c9aebae9e69ec924ba1aa23fe0f7cf70eb6ebacfaca7e9acf367e6ba59267a8f6e32cb2aa4e720749ac421b2c241d20322860c10eb29dbb220a0870c628aa6aaca0486da0eaecb8eba85ce10cceb41072cc2af0cc2062d225be64a8e7e226faccae4ed53a7a433ddae9a8f279ecab4b06f28ffeb39b7df6c529ffcbfc60dd2dfac478badb79f6e3edf6ff2da6deef7e9f6b7f9f69f6d7f86fb5bbfdfb923daffa7bff77fbec7af6f5aa6fecbe6bafea5bbffaefe7fb6db79aefe3ba7fafbbfbd7f3efbfbddeaf99fbfff6fbbffdf7affeff4fb9fffdadff6f7ff3edafdacefffffb7cf26d72f6ddedb3df7df7cf7db7cb7db74e6db5fbfde5df4df59f69e6db59e6cf6df4de4cf79e7de4de7defcf60efbfc8e72dc487ae35e58c78e7d65bb77041e50e5de79d6dd5de698dfa5d7fdf5de7cadda19cff840f59c7de3d86dcda35faecb5dc7dc4df7b8ddbffa75b6d77fb5fb71acfbff7f925fad5efe6fb3ffedbe5bff9bfed9baffefadf3fdf6f3eceffbefffffefbcdefb3ef6ebbef3feeef3df6ff7fbffbe7b5ff6e7dcfffffef6ebff76fff97ef25ff6f7fff7f3fdfedfef3ff7fffefefb7fffdbe797fb79bf7b7ff7ff6fb6ffffffff7fffff7bfefb4feffeeffe9f4fed9ccfbef65ba6fb7367ba5b65bac934ba6d24ffdefccdffffef17d7edbefb3eb69f67beed7f92ef65d24d65d6df2ca79deec2ecf3eebddad7278d169e7e8ea56e7e3ebbe0a2682aa53a6b24864ba57e1aa65abf2efb5f271bce3e5e279d7d7a8f3a9ce07a52dd9fd6ad7f3f3cefdb67efdaef3adf7baef77d6ebbeefebaaeffbaafcccfff6e47fdfaee7e5e7aef5f9cf7feefffdfd7fedf77feeffefeffdef6bdff7ffeefff6f5fffeffffeffdffefffbfffefef7feffe77efbfe7bd7ffffdeeffefefdfff7ef6dffeffbf7ff7ffffffdefefefb7ffefffffffffffffffef7dffbefff7fffffffeffbff7fffefffef7feffffffefffffffffffff7feffffbfffffffffbfffff7dbfeffffeffefff977fffffcfffffffffffbfffdfffffffffbfffffbeffffffffdffffffff7dfffffffffffff7ffff77fff7fffffffffffffeff7ff7dffffffffffdfffffffffffffffff7fffffffffffffffbdffffffffffffffffffffff7ffffffffffbffffffeffff7fefffffffeffffffffffffffffffffefffffffffffffffffffffffffffff 10456 0x8000000000000000000000900000004000000000000000000000000000000000000000000000000000400000000000000000100001000000000000000010000000000000000000000000000000000000000000000000040000000000000000000001000000000008000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000220000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000001000000000000000000000000000000000000000000000000020000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000001000400000000000000000000000000000000000400000000000000000004000000000000000000000000000000000000000000000010000000000000000000000000000000000400000000000000000000000000000000000000000000002080000000040000000002000000000000002000000000000000000000000000400000000000000000004000000000000000000000000000000200a0000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000400000000080000000000080000000000000002000080000000000000000000000000080000000080080000000000000000000000100000000000000000000000082000000000080000400000200000000000082000002000000080000000000000080001000000000080000000000400000000010200000000400000080080002000000000400000000080000000404400800000000004000800100000010100840100004004000804804020900000800000000104800000000000000400080080000000000080000000002000000080000080000000000000000080002000100400002010800100000480000104080080582100012000484006090000d800000200804144849101240001040801241a0124504001020104004904104b04104004104900904184104104104100184d80000884410da4084504094184104004414d04584104014904004120024100104104120124110024d84104100134d0002502092450410490413413102412490402412452082001016c02150004866000820d40036009102500029064004840984120900905921908360948a608601888790480402006482500484110004018582084590134096d02486500516092592486434080582c364825a2db64b67a25b6514084924c02b245a4904b24f22965b2890eb3cb3792ff3d964b6df3d96cf6df6fb7df7db6fffdf6df5fefbbdb7db6ef80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH84 : gridH84.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R084
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need84 : Fin 14 → ℕ := ![143, 275, 456192, 7, 1, 27, 25, 1, 27, 1, 3584, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base84 : Fin 14 → ℕ := ![45045, 17325, 456192, 315, 1, 945, 1575, 1, 945, 1, 3584, 22275, 11, 45045]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels84 : Panels := ⟨1, 315, 5300, [], subDigits 0x8 18244 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000020000000000000000000000000000000000000000000000000, [17, 18, 19, 21, 25, 26, 33, 35, 37, 39, 42, 44, 46]), (0x4000000000000000000000000000000000000, [17, 18, 21, 22, 25, 26, 33, 35, 37, 39, 42, 44, 46]), (0x8000000000000000000000000000000, [17, 18, 22, 23, 25, 26, 27, 30, 33, 36, 40, 44, 49]), (0x10080000000000000000000000000000000002000000000000000002000000000000000000, [17, 19, 20, 21, 24, 25, 26, 28, 30, 33, 35, 37]), (0x200000000000000000000000000000000000000000, [17, 19, 20, 21, 26, 27, 33, 35, 36, 37, 41, 42, 46]), (0x800000000000000008000000000000000000000000000000000000000, [17, 19, 25, 26, 27, 30, 33, 35, 37, 39, 42, 44, 46]), (0x10000000000000000000000000000000000000000000000000000000, [17, 20, 21, 24, 25, 26, 28, 30, 31, 33, 34, 35, 37]), (0x200000000000000000000000000, [17, 20, 22, 27, 28, 30, 33, 35, 37, 42, 46, 48]), (0x1000000000000000000000000000000, [17, 20, 24, 25, 26, 28, 29, 30, 33, 37, 40, 42]), (0x1000000000000000000000000000000000000000000000000, [17, 20, 24, 25, 26, 28, 29, 33, 34, 36, 37, 42, 45]), (0x200000000000000000, [17, 20, 24, 25, 28, 33, 35, 37, 42, 44, 45, 46]), (0x20000000000000000000000000000000000, [17, 21, 24, 25, 26, 28, 30, 33, 35, 37, 44, 46]), (0x200000000000000000000000000000, [17, 21, 24, 25, 26, 29, 33, 34, 35, 36, 37, 45, 46]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000, [17, 22, 23, 24, 26, 27, 28, 35, 37, 39, 46, 48]), (0x8000000000000000000000000000000000, [17, 22, 23, 24, 26, 28, 30, 33, 35, 37, 46, 48]), (0x8000000000000000000000000000000000000000000000000000, [17, 23, 24, 25, 27, 28, 35, 37, 40, 42, 44, 46]), (0x8000000000000000000000000000000020000000000000000, [17, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 37, 42]), (0x20000000000000000000000000000000000000000000020000000000000000000000, [17, 25, 27, 32, 33, 35, 37, 39, 40, 42, 44, 46]), (0x800000000000000000000000000000, [18, 19, 20, 21, 25, 26, 33, 35, 37, 39, 42, 44, 46]), (0x2000000080000000000002, [18, 19, 20, 24, 26, 28, 30, 31, 32, 33, 34, 35, 37]), (0x800000000000000000000000000000000000080000000000000000000000000000000, [18, 19, 20, 25, 26, 27, 33, 35, 37, 39, 42, 44, 46]), (0x40000000000000000, [18, 19, 20, 29, 30, 33, 34, 35, 37, 39, 42, 44, 46]), (0x40000000000000000000000000000000000000000000000000000000000000000000, [18, 19, 24, 26, 28, 32, 33, 34, 36, 41, 43, 45, 46, 47]), (0x10000000080000000, [18, 20, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 37]), (0x100000, [18, 21, 23, 24, 25, 26, 28, 32, 35, 37, 39, 46, 48]), (0x800000000000000040000000000000000000000000000000000000000000, [18, 22, 23, 26, 30, 33, 34, 35, 37, 39, 42, 44, 46]), (0x4000000000000000, [18, 22, 26, 29, 30, 33, 34, 35, 37, 39, 42, 44, 46]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000, [18, 24, 25, 26, 30, 32, 35, 37, 38, 39, 40, 48]), (0x200000000000, [18, 25, 26, 27, 31, 32, 33, 34, 36, 44, 49]), (0x20000000000000000000000000000020000000000000000000000000000, [19, 20, 22, 29, 31, 33, 38, 39, 40, 41, 42, 45]), (0x820, [19, 20, 23, 24, 25, 27, 35, 37, 42, 44, 46]), (0x20000000000000000000000000000000000000000000000020000000000000, [19, 20, 24, 25, 29, 33, 35, 37, 42, 44, 45, 46]), (0x200000000000000000000000000000000000000000000000000000000000000000000, [19, 20, 25, 27, 29, 32, 33, 36, 37, 39, 40, 41, 44, 47, 48]), (0x800000000000000000000000000000000000000000000, [19, 21, 22, 26, 33, 35, 38, 39, 42, 43, 44, 46]), (0x8240000000000000000000000000000000020000000000000000000, [19, 21, 23, 24, 25, 33, 35, 37, 38, 42, 44, 46]), (0x20000008800000000000000800000000020820800204004000800000000000000000020000, [19, 21, 25, 26, 33, 35, 37, 38, 39, 42, 44, 46]), (0x8000000000000000000000000000000000000000000000000000000000800000000000, [19, 22, 26, 27, 33, 35, 37, 39, 41, 42, 44, 46]), (0x200000000, [19, 23, 24, 25, 26, 33, 34, 35, 36, 37, 44, 46]), (0x800000, [19, 23, 24, 25, 27, 35, 37, 38, 42, 44, 46]), (0x200000000000001000000000000000000000000, [19, 23, 24, 25, 32, 33, 34, 35, 36, 37, 44]), (0x4000000000100004000040000000000000000000000000080000000000000000000000000000, [19, 23, 24, 26, 31, 33, 35, 36, 37, 44, 46]), (0x1, [19, 23, 26, 30, 33, 35, 36, 37, 39, 42, 44, 46]), (0x80000000000000000, [19, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38]), (0x40000100000000000000000000000000000000000000000000000000000040, [19, 24, 26, 31, 33, 35, 36, 37, 44, 46, 47]), (0x8000000000000000000, [19, 24, 31, 32, 33, 34, 35, 36, 37, 38, 41, 50]), (0x4000000000000000000000000000000000000000000000000000000000000000020000000, [19, 24, 32, 33, 35, 37, 41, 42, 44, 45, 46]), (0x4000000000000000000000000000000000000000000000000000000, [19, 25, 26, 27, 29, 30, 33, 35, 37, 39, 42, 44, 46]), (0x200000000000000000000000000000000000000000000000000000000, [19, 25, 26, 27, 33, 35, 36, 37, 38, 39, 41, 42, 46]), (0x800000000000000000000000000, [20, 21, 22, 23, 24, 25, 30, 31, 33, 35, 44, 46]), (0x40000, [20, 21, 22, 25, 29, 30, 33, 35, 37, 44, 46, 48]), (0x40000000000000000000000000000000000000000000000000, [20, 21, 22, 25, 32, 33, 35, 36, 37, 39, 42, 46]), (0x4000000000000, [20, 21, 22, 26, 27, 30, 31, 32, 34, 39, 41, 43]), (0x2000000000000000000000000000000000, [20, 21, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 37]), (0x200000000000000000000000000000000000, [20, 21, 24, 25, 32, 33, 34, 35, 36, 37, 38, 39]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000, [20, 21, 24, 28, 31, 33, 34, 35, 36, 37, 40, 44, 47]), (0x400000000000000000, [20, 21, 27, 28, 32, 33, 34, 35, 37, 42, 46]), (0x1000000000000000000, [20, 22, 23, 30, 31, 33, 34, 35, 39, 42, 44, 47]), (0x100000000000000000000000000000000000008000000000000, [20, 22, 24, 25, 27, 35, 36, 37, 42, 44, 46, 47]), (0x100000000000000000000000, [20, 22, 24, 29, 33, 34, 35, 37, 42, 44, 45, 46]), (0x4000, [20, 22, 25, 26, 27, 30, 33, 35, 37, 39, 42, 44, 46]), (0x800000004000000000100000100000000000000001000010000000010000000012000001000000, [20, 23, 24, 25, 30, 33, 35, 37, 42, 44, 46]), (0x800800000000000000, [20, 23, 24, 25, 33, 35, 37, 42, 44, 45, 46]), (0x40000000000000000000000000000000000, [21, 22, 23, 24, 25, 33, 35, 37, 38, 42, 44, 46]), (0x8000000000000000000000001000000000000, [21, 22, 23, 25, 27, 30, 32, 34, 35, 39, 43]), (0x4000000000, [21, 22, 23, 26, 30, 33, 34, 35, 37, 39, 42, 44, 46]), (0x8000000, [21, 22, 24, 25, 26, 32, 35, 37, 38, 39, 46, 48]), (0x800000000000000000000000000200000000000000000000000000200000000000000000000, [21, 22, 25, 26, 33, 35, 37, 38, 39, 42, 44, 46]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000, [21, 22, 25, 29, 30, 33, 38, 42, 43, 44, 45, 46, 47]), (0x1000000000000000000000000000000000000000000000, [21, 22, 26, 27, 30, 33, 34, 35, 37, 38, 40, 43]), (0x200000000000000000000000, [21, 23, 24, 25, 26, 32, 35, 37, 39, 40, 46, 48]), (0x100000000000000000, [21, 23, 24, 25, 28, 33, 35, 37, 38, 42, 44, 46]), (0x100000000, [21, 23, 24, 26, 28, 30, 32, 33, 34, 35, 37, 46]), (0x8000000000000000000000000000, [21, 23, 25, 28, 32, 33, 36, 39, 40, 41, 44, 49]), (0x8000, [21, 23, 25, 33, 35, 37, 38, 39, 40, 42, 44, 46]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000, [21, 24, 25, 26, 28, 29, 35, 37, 38, 39, 46, 48]), (0x24d24024331966b7f934924234b36128566bac17590590c4201249648c890003400573412693790, [21, 24, 25, 26, 28, 30, 33, 35, 37, 38, 46]), (0x140000001000000000000000080000000000000000020100028000104000100008040000000, [21, 24, 26, 28, 30, 33, 34, 35, 37, 38, 46]), (0x8000000000000000000000000000000000000000000000000000000000000000, [21, 25, 28, 32, 33, 34, 35, 36, 37, 41, 44, 46, 48]), (0x100000000000000000000000000000000, [21, 25, 32, 33, 35, 37, 39, 40, 42, 44, 46, 47]), (0x8000000000000000000000000000000000000000000000, [22, 23, 24, 25, 26, 27, 32, 35, 37, 39, 46, 48]), (0x800000000000000000000000000000000000000000000000000000000000000000000000, [22, 23, 24, 25, 29, 33, 34, 35, 36, 37, 44, 46]), (0x40000000000000000000000000, [22, 23, 24, 26, 31, 33, 35, 36, 37, 44, 46]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000, [22, 23, 24, 28, 30, 33, 35, 37, 38, 42, 44, 46]), (0x40000000000000000004000000000000000000000000000000000000000000000000000, [22, 24, 25, 26, 32, 33, 35, 36, 37, 44, 46]), (0x40000000000000000000000, [22, 24, 25, 27, 32, 33, 35, 36, 37, 41, 46, 50]), (0x40000000000000000000000000000000000000000000000000000000000000000, [22, 24, 25, 29, 33, 34, 35, 36, 37, 38, 40, 41, 46]), (0x1000000000000000000000000000000000, [22, 24, 25, 32, 33, 35, 36, 37, 41, 44, 46]), (0x40000000000000000000, [22, 24, 26, 28, 31, 34, 35, 36, 37, 38, 39, 47]), (0x100000000000000000000000000000000000000000000000, [22, 25, 26, 27, 30, 32, 33, 35, 37, 39, 42, 44, 46]), (0x800000000, [22, 29, 30, 31, 33, 35, 39, 41, 42, 43, 44, 46]), (0x8000000000000000, [23, 24, 25, 26, 28, 30, 34, 37, 38, 41, 42, 45, 50]), (0x100000000000000000000000000000000000000000, [23, 24, 25, 26, 28, 32, 35, 36, 37, 39, 46, 48]), (0x8000000000000000000000000000000000000000000000000000000000000, [23, 24, 25, 26, 28, 33, 35, 36, 37, 44, 46]), (0x4000000, [23, 24, 25, 26, 30, 31, 33, 35, 36, 37, 44, 46]), (0x200000000000000, [23, 25, 26, 30, 33, 34, 35, 36, 37, 44, 45, 46, 48]), (0x40000000000000000000000000000, [23, 25, 27, 32, 33, 35, 37, 39, 40, 42, 44, 46]), (0x4000000000000000000000000000000000, [24, 25, 26, 27, 28, 35, 37, 38, 39, 46, 48]), (0x8088100400000000204000800004420104080000000000400100001400000040080000000004, [24, 25, 26, 28, 30, 33, 35, 36, 37, 38, 46]), (0x1000000000000000000000000000000000000000000000000000000000, [24, 25, 26, 29, 32, 33, 36, 37, 42, 43, 44, 45, 47]), (0x40000000000000000000000000000000000000, [24, 25, 26, 30, 32, 35, 37, 38, 39, 40, 46, 48]), (0x8, [24, 25, 26, 32, 33, 34, 35, 36, 37, 39, 44, 46]), (0x1000000000000000000000000000, [24, 26, 28, 29, 30, 31, 32, 33, 35, 37, 38, 40, 42]), (0x4020000000000000000008000000000080000000000000000000000000000000000000000000000, [24, 26, 28, 30, 33, 34, 35, 36, 37, 38, 46]), (0x40000000000000000000000000000000000000000, [24, 26, 30, 33, 34, 35, 36, 37, 38, 43, 46]), (0x1000000000000000000000000000000000000000000, [24, 28, 29, 32, 33, 35, 36, 37, 41, 43, 44, 46]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [25, 26, 27, 28, 29, 30, 32, 33, 35, 37, 44, 46, 48]), (0x40000000000000000000000000000000000000000000000000000000000, [25, 30, 31, 32, 33, 35, 37, 39, 40, 41, 42, 44, 46])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs84 :
    Inputs 5443200000 840 214 1080000 1818991 4 0 need84 base84 gridL84 gridH84 panels84 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows84 : panels84.ok gridL84.out gridH84.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected84 : Needed14_84 :=
  bands doneL84 doneH84 inputs84 rows84
    (xs := needed14_84) (by decide +kernel)

end SunCheck14
end

-- Raster14R085
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL85 : Grid := ⟨10, 1055, (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 79, 83, 89, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 191, 199, 209, 223, 224, 242, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 431, 449, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 671, 674, 699, 719, 809, 839, 863, 899]), [(3, [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 31, 34]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 220, 253, 264, 286, 319, 341, 374, 429, 484, 539, 693, 869, 880, 913, 979]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 26, 29, 34, 39, 47, 53, 59, 63, 71, 79, 80, 83, 89, 107, 125, 127, 134, 143, 191, 447]), (10, [0, 11, 22, 33, 44, 55, 66, 77, 99, 143, 154, 165, 187, 209, 220, 253, 264, 286, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979])], subDigits 0x1 9860 0x20022222200000abaaaaaaaaaaababaabc000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL85 : gridL85.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH85 : Grid := ⟨11, 505, (8, [0, 1, 2, 3, 4, 5, 7, 9, 14, 15, 19, 23, 29, 31, 39, 47, 63, 79, 119, 191, 239, 255]), [(0, [0, 143, 286]), (11, [0, 55, 110, 165]), (4, [0, 27, 81, 189, 405]), (10, [0, 27, 81, 108, 189, 243]), (6, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475])], 0x10412800008001000104048240000000000000000000000000000000000000000000000000000000080040040002000201100040100401000000000000000000000000000000000000000000000000000000000000000400001004000c0004000200002e04020080100001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH85 : gridH85.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R085
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need85 : Fin 14 → ℕ := ![143, 467775, 11, 1, 243, 1, 25, 20736, 7, 1, 243, 275, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base85 : Fin 14 → ℕ := ![360360, 467775, 11, 1, 8505, 1, 1575, 20736, 315, 1, 8505, 17325, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels85 : Panels := ⟨1, 315, 2110, [], 0x3ffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7ffffffffffffffffffffffffffffffffffffffffffffbffbbbbbbffffea8aaaaaaaaaaa8a8aa88, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]), (0x4004444440000157555555555557575577, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs85 :
    Inputs 5443200000 840 209 1080000 1386450 2 0 need85 base85 gridL85 gridH85 panels85 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows85 : panels85.ok gridL85.out gridH85.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected85 : Needed14_85 :=
  bands doneL85 doneH85 inputs85 rows85
    (xs := needed14_85) (by decide +kernel)

end SunCheck14
end

-- Raster14R086
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL86 : Grid := ⟨5, 1159, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 223, 224, 239, 251, 255, 269, 279, 299, 314, 319, 323, 335, 349, 399, 404, 419, 447, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 809, 863, 944, 959, 1007, 1079, 1119]), [(3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 47, 49, 55, 62, 63, 69, 71, 74, 89, 95, 104, 107, 111, 125, 134, 161, 174, 188, 191, 223, 224, 251, 255, 279, 287, 299, 383, 447, 479, 503, 524, 671, 674, 699, 719, 755, 767]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 27, 31, 34, 35, 39, 41, 44, 47, 55, 59, 63, 69, 71, 89, 111, 143, 188, 242, 251, 255, 269, 279, 287, 314, 319, 323, 377, 383, 404, 419, 431, 447, 479, 511, 539, 566, 629, 639, 647, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1133, 1151]), (5, [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 89, 95, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 719, 767, 809, 839, 971, 1007, 1023, 1079, 1119, 1133, 1151])], subDigits 0xfffffe800bfffffffffffffffffffffffffffff00000000000000000000000000001fffffa002ffffffffffffffffffffffffffffec000000000000000000000400000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000003ffffffffffffffffffffffffffff0000017ff400000000000000000000000000004fffffffffffffffffffffeffffffe000005ffd000000000000010000000000000003fffffffffffffffffffffbffffff0000017ff40000bffa000003ffffff7ffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000010000000000000003fffffa013 2772 0x4000000000000000000000000000000000000000000000ffffffffffffefffffffffffffffffffffffefffffd0017fffff00000000004000000000000000000000000000000000fffffe800bffefffffeffeffffffff7ffeffffb00000000000010000000000000000000000010000400000400410000000000400013ffffffffffffbfffffffffffffff0000017fb40000000000000000000000000000400000000000010000000000000003fffffa012fffbfffffbffbeffffffdfffbffffc0000000000004000000000000000000000004000000000000004000000800000004ffffffffffffffffffffffffffffc000005ffd00042ffe8400410000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL86 : gridL86.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH86 : Grid := ⟨12, 1750, (10, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 889, 1001, 1113, 1673]), [(2, [0, 33, 99, 132, 198, 231, 297, 429]), (0, [0, 143, 286, 429, 715, 858, 1001, 1144, 1287, 1573]), (8, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 635]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 319]), (12, [0, 11, 22, 33, 44, 55, 319, 341, 429, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 297, 319, 341, 374, 385, 429, 451, 484, 605, 649, 682, 693, 1144])], subDigits 0x21a010082a00682c1802124a20062838b002918c1185c4c4caa0806367906ac4e2e8b662f9c070235e2e3821a9ea1894f67c1e0e6f874e823777a6533bab3f0db231ae8ac1c1d5defeec6aedffdeb961ffe95e3ae2f7a94f35dbefa6cf6fe8c765963789b37bdaa49b75efb44dd8df634efd7ffdf777ee7fa97fbffef497fbf9d8fdbffdfd7effe737ff7e9bfebfbc7fffff57bddbd9fdfeedffffbfb6fc7bdddbfaefba6f7fa7bfdfceefcff7df6fffeeffb7f7d7fbdb7dfff7cde7ddf8eefbfe7ff7dfffffd837feffeeeffffdfffbfdffdffffffbffffff7fffffb7bffddffddfbfffffddfffff7fffdfffffe7ffeffffbfffffffffffffffffafffffffdfffffffffdfffffffffffdffbffffffffeffffffffffffffffffbff7fff7fffffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 17356 0x4000010000000000000000000000000000008000020080820000000800000000444020010040c04000020000000000302000408030e0a050880203260408a9118882527ca1506214c1231382aa9c2ac3d568aef1abbcabfad5bb8f727ecde5fbbdf7bef75abf7bfaffdbbcff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH86 : gridH86.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R086
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need86 : Fin 14 → ℕ := ![143, 11, 891, 89600, 1, 27, 1, 1, 675, 1, 7, 456192, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base86 : Fin 14 → ℕ := ![38610, 2970, 8910, 89600, 1, 270, 1, 1, 1350, 1, 1890, 456192, 2970, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels86 : Panels := ⟨1, 270, 4636, [], subDigits 0x4 20340 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x800000000000000000000000000000000000000, [17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 31, 38]), (0x7ffffe800bffef4005effef8000000000000000, [17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 37, 38]), (0x4000000000000000, [17, 19, 20, 24, 25, 26, 27, 28, 29, 31, 37, 38]), (0x100000100100000000000100000, [18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 37, 38]), (0x3ffffffffffffbffffffffbffffff0000017fb400000000000000000000000000000, [18, 19, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32]), (0x4000000000000000000000000000000000000000000000, [18, 19, 21, 22, 25, 26, 28, 29, 32, 33, 34, 36]), (0xbffa000003ffffff7ffeffffb, [18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 37, 38]), (0x800000000, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 37, 38]), (0x4000000000000000000000004000000000000000000000000000000, [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]), (0x4, [22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 36, 38])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs86 :
    Inputs 5443200000 840 277 1080000 5420893 4 0 need86 base86 gridL86 gridH86 panels86 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows86 : panels86.ok gridL86.out gridH86.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected86 : Needed14_86 :=
  bands doneL86 doneH86 inputs86 rows86
    (xs := needed14_86) (by decide +kernel)

end SunCheck14
end

-- Raster14R093
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL93 : Grid := ⟨6, 1182, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 179, 188, 191, 199, 209, 215, 223, 251, 255, 279, 299, 314, 319, 323, 335, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 959, 1007, 1049]), [(4, [0, 4, 5, 7, 27, 59]), (1, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 26, 27, 31, 34, 39, 41, 44, 47, 53, 55, 59, 79, 80, 104, 161]), (0, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 553, 560, 623, 665, 693, 749, 833, 889, 938, 1001, 1043, 1113, 1127]), (6, [0, 1, 2, 4, 5, 6, 8, 9, 14, 15, 17, 20, 26, 29, 34, 39, 44, 53, 62, 63, 69, 80, 89, 95, 104, 107, 119, 125, 127, 134, 139, 159, 161, 167, 179, 188, 209, 223, 255, 279, 323, 359, 383, 404, 419, 447, 479, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151])], subDigits 0x1 6984 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000007fffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL93 : gridL93.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH93 : Grid := ⟨11, 1636, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), [(9, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1085, 1225]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 511, 559, 895, 1119]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529])], addDigits 0x40000100040408000000444002032020400011300040808002000c00802002008000881002300408c0100080c0800222080901b1120280ca0101680402883004204418131162284080e108260428845342504009a028a404c80c02086d04088430e544729b0222584c3841248284088a1040244509b1002684c08c3226688788b0364784d89b21a2cc4d91d32e0444f8bd33c23c4b29f11aa484d03d12ee6dd78bf736efd4d39b636e6d4d9ad37ea6dcf9af43665ccfa9b23aa3ddd98f31eafdce9be57ee7cdf2bf77eaa14ebbd53aef5debaf53aaf5df29931aa79c5bad17ce7dffbbe7726ddcfbbb7be6a5df9df37cefdef9bf37ee7ccfa9f3be6f9cf9dd37ee7defbbf5bef7cff39f7feef5ffbff76eefdbfbb377effdfbbbf7deedddfbfd7fefedef9ff7fef7d5fbff3feefddfbff7fefedffbbf7feffdffbff7feff9ffbff7feafdffbfc57effdffbdb7fe6fdefbfd37effcefbff7feffcffbff7feffdffbff7fef7dffbff77effdffbff7beffdffbdf7fef7dffbff7feffdffbff7feffdffbff7feffdffbff5feffdffbff7feffdffbdf7feffdffbff7feffdffbff7fe7fdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7deffdffbff7feffdffbff7feffdffbdf7feffdffbff7fef7dffbff7feffdf7bff7feffdffbff7feffdffbff7feffdffbff7fe7fdffbff7feffdf7bff7feffdffbff7feffdffbff7feffdffbfd7feffdffbff7feffdffbff7feffdf7bf77feffdffbff7feffd7fbff7feffdffbff7feffdffbff7deffd7fbff7feffdffbff5fe7fdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdff9ff7feffdffbff7deffdffbff7deffdf7bff7feffdffbff7feffdffbfd7feffdf7bff5feffdffbff7feffdffbff7feffdf7bff7feff5ffbff7deffdffbff7feffdffbff7feff5f7bff7feffdffbff7feffdffbff7feffdffbff7feffd7f9ff7feffdffbff7feffdffbff7feffd7fbff7feffdf79ff7feffdffbff7deffdffbff7feffdffbff7feff5ffbff7feffdffbff7feffdffbff5feffdffbff7deffdff9ff7feffdf7bff7feffdffbff7deffdffbff7feffdffbff7feffdffbbf7fe7fd7fbff7feefdf7bff7feffdffbff77effdf7bff7feffdffbff7feff5ffbff7feffdffbff7feffdf7bff77eefdffb9f7de7fdff9bf7feffdd7bff7fe6fdffbbf75eff5dfbbf7feffdf79ff77eefdffbbf77eff5dfbbd7feefdf7bff7feef5ffbbf77effddfbbd7feefddfbbf77eef5dfbbf75eefddfbbf7feefddfbbf77eefdffbbf77eefddfbbf77eefddfbbf55ee7ddfbbf75eef5dfb9d77eefdd7bbf77eefddfbbf756ef5dfbbf77eefddf9bf77eef5d7bbf77eefdd79bf77eefddfbbd77eefddfbbf75eefddfbbd77eafdd7bbf57eef5dfb9f77eef5dfb9f75eefdd5bbd57eefddfbbf75eefddfbad77eefddfbbf77e675dfbbf75eedddfb9f77eeeddfbbf73eefddfbbf75eefddfb9f77eefdd79bd77eefddfbbf77eefddfbbf77eefdd7bbf75eefdd7bbf75eefdcfbbf77eefdc7bbd77cefddfa9f77eefddfbbf77eefddfbbd77eefddfb9f77eefddf93f77eefdd7bbf77ee7ddfbbf77eefddfb9f77eefddfbbf77eefddfbbf77eefddfbbf77eefddfbbf77eefddfb3f75eefddfbbd77eefddfbbf77eeeddfbbf77eefddfbbf77eefddfbbf77ee7ddfbbf75eef5dfb9f77ea7dd7bbf73e67ddfb9f77eaf55fb9f73eefddfbb773e6fddfbbf77eefddfbbf77eafdd7bbd77eef5df3bf77eef5d7bbf77eefddfbbf77e6fdcfbbf77eefddf9bf77ee7dcfbbf73eefddfa9f77eef5dfb1f77ee7ddfbbf77ecfddfbbf55eefddfb9f77eefdc73bf77eefddfabf71ee7dcf9bd73ee7dd7bbf73ee7d5fb9f71e6fdcfbbf73eefddfbbf77ea7ddfb3f73ee7d4fb9f77eefdcfbbf73ee75cfbbf73eefddfb3f77ea7ddfbbf73eefdcfb9f77ee7dcfb9f73ee7d4fbbf73ee7ddfb9f73ee7d4fb9f73eafd4fbbf77ea7dcfabf71ee7d4fb9f73ea7d4fbbf73ea7ccfa9f73eefd4fb9f13ea7dcfb9f53ee7ccfa1f53ee7d4fa9f73ea7d4f19f53ca7dcfa9f53ee7dcfa9b73ee7cc7b9f73ea7d4fa9f53ea7d4f89f53ea7dcfa9f53ea7dcea9f51e67d4fa9b73ea7c4fb9f73ea7c4fa9f53627d4f88b53ea7d4da9f53e26dcda9f51ea7d4fa1f73ea7d45a9f53ea7d4fa9f53e27d4fa9f53ea7d4da9f53ea7d4fa9f53ea6d4fa9f13ea7d4da9f53e23d4fa9f53ea7d0f09f13ea7d4f89d53ea7c4fa9f53ea7d4fa9b532a7d4da9d53ea254da9f13ea6d4fa9f53ea6c4da9f13e27d4fa9f13627d4f89f536a7d4d89d53ea6d4da9f136a7d4fa9b12ea7c4fa9f53ca6d4fa9f536a754f89b53ea7c4da9f53e26d4fa9b1362744fa9b11ea784d89f53c26d49a9e13e2794229f52ea7949a9d53c26548a99132a4446a8b13a2644589d13a22c4c88b1122644d89913627c4d89b13226c4c89b13626c4d89b13226c4d89b03e26c4da8b13626c0f09b12ea384da9d53e26d4ca9a13224844a9b13627c4d8995162644888b13624c4d09b1362604d89111826c46a8a112a444581b12222c4589913022c4c88a1362444008a13222c458901122244c89b1022640d0891322644c8991122644c89811226c4489a10622c458981342284c80a01620c4c80913226c4d89913026448899130264448991302044481a1320280480a1122000408a100020048880202004c80802220004089102220440810002204800801024004008100220048881102004480811220444809112204048891302244c8081302040408812000004000000020000880102004400010200000801002020008800102204400811202004001002000000800000204000001002004 868 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH93 : gridH93.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R093
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need93 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 691200, 1, 1, 27, 1, 175, 891, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base93 : Fin 14 → ℕ := ![3575, 1485, 4455, 7, 1, 691200, 1, 1, 135, 1, 4725, 4455, 1485, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels93 : Panels := ⟨1, 135, 224406, [], subDigits 0x1 19304 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7fffffffffffffffffffffffffffffffff, [1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1675, 1678, 1679, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704, 1705, 1706, 1707, 1708, 1709, 1710, 1711, 1712, 1713])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs93 :
    Inputs 5443200000 840 235 1080000 5485213 3 1 need93 base93 gridL93 gridH93 panels93 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows93 : panels93.ok gridL93.out gridH93.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected93 : Needed14_93 :=
  bands doneL93 doneH93 inputs93 rows93
    (xs := needed14_93) (by decide +kernel)

end SunCheck14
end

-- Raster14R097
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL97 : Grid := ⟨6, 1196, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 18, 19, 22, 23, 25, 26, 28, 30, 33, 34, 38, 43, 46, 48, 52, 54, 58, 61, 62, 68, 70, 73, 79, 82, 88, 94, 98, 103, 106, 110, 124, 126, 133, 138, 142, 148, 158, 160, 166, 173, 178, 187, 190, 198, 208, 214, 223, 241, 250, 254, 268, 278, 286, 298, 313, 318, 322, 348, 376, 382, 398, 403, 430, 446, 448, 484, 502, 510, 523, 538, 558, 565, 574, 598, 628, 638, 646, 670, 673, 698, 718, 754, 766, 798, 808, 838, 862, 894, 898, 943, 958, 970, 1006, 1048, 1078, 1118, 1132, 1150]), [(3, [0, 3, 5, 7, 11]), (2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 518, 553, 560, 623, 665, 693, 749, 833, 889, 1001, 1043, 1113, 1127]), (0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 14, 15, 19, 20, 23, 26, 29, 31, 34, 35, 44, 59, 62, 71, 134, 179, 188, 223, 242, 335, 404, 503, 511, 566, 639, 647, 767, 809, 863, 895, 944, 971, 1007, 1023, 1079, 1119, 1151]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 62, 63, 69, 79, 80, 83, 89, 104, 107, 119, 127, 134, 139, 143, 159, 179, 188, 242, 255, 314, 319, 323, 359, 377, 383, 404, 447, 485, 503, 511, 539, 559, 566, 575, 639, 647, 719, 755, 809, 944, 959, 1007, 1023])], subDigits 0x4 7084 0x200000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL97 : gridL97.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH97 : Grid := ⟨11, 1507, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 165, 187, 209, 220, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), [(1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 115, 135, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 715]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 223, 255, 279, 319, 447, 559]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 297, 319, 341, 374, 429, 451, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397])], addDigits 0x20000000000000802800002 16356 0x8002000003008000008000000000000000000000000000000000000020000080000220803086208088b28a831a78ca78cc29603c2302f10a00c23825082490508211ac63c2294717e21ceb9a60ee71cf61273ce7b4c79e729e334b580f08c0bc0380308a00c010341021242b08d08059c578033ae6bc209e737a00cfb9a408279c978033ac7bc228f33de384bb8ad2966fcf704f38e4fc539d73fe73c6b9fe0da5dcdf9473ee7dc778c73fe298bb9ef2de7dcf797d3ce7fcef9d73fe7bcff9bf3ce7dcff9ef3de7bcc79ff3de3fcff9ef29e7bcb798f3fe6bc679db3de118af0be09e7dc9f05d3ea5f83b8f72de19cbb97f0de1dcff97f3ee3fcff9e73fe7fcff9ff3de7fcff9ff3fe7fcff9ff3fe5bcff9ff3fe7fcff8ff3fe7fc7f9ff3de5bcff9ff3de7dcff9ff3fe7fcff9ff3fe7fcfb9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcf79ff3fe7fcff9ff3fe7fcfb9ff3fe5fcff9ff3fe7bcbf9ff2fe3fcff9ff3fe7fcf79ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcbf9ff3fe7dcff9ff3de7fcff9ff3fe7fcff9ff3fe7fcff9ef3fe7fcff9ff3fe7fcff9ff3de7fcef9ff3ee7fcff9ff3fe7fcbf9ff3fe7fcff9ef2fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3de7fcff9ff3fe7fcff9ff3fe7bcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7bcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ef3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ef3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcf79ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ef3fe7fcff9ff3fe7fcff9ff3de7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff1fe7fcfb9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcfb9ff3fe7fcfb9ff3fe6fcff9e73fe7fcbf9ff3fe7fcff1ff2fe7f87f9ff3fe7fcff9ff3fe5fcff9ff3fe7fcff9ff37e7bcfb9ff3fe79cd39ff3de7fcff9fd3767bcfa9bf3fe75cdf9df3fe7d87f97d3fa39cff8bf2de3fcdb1ff3ee6dcf79771ec3fcfb9c73e6794fb98f3ce6586f9f734632cbb9a639e59cd69872ce6dcf797537433caf9bd09c13cf608d28a674858571ee72cbb1d708451c9384f3ca4d8579e736a68cb38b731e5908598729a4444496b338224e299c0141546204508c7103104704c010729a0142604f091008a1408005020a108a28101021044000000801004004000000000010000040000008000000003008000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH97 : gridH97.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R097
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need97 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 27, 7, 1, 691200, 1, 1, 891, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base97 : Fin 14 → ℕ := ![146432, 1485, 4455, 675, 1, 135, 7, 1, 691200, 1, 2, 4455, 1485, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels97 : Panels := ⟨1, 135, 208239, [], subDigits 0x1 17556 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7fffffffffffffffffffffffffffffffff, [1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs97 :
    Inputs 5443200000 840 232 1080000 5934917 4 1 need97 base97 gridL97 gridH97 panels97 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows97 : panels97.ok gridL97.out gridH97.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected97 : Needed14_97 :=
  bands doneL97 doneH97 inputs97 rows97
    (xs := needed14_97) (by decide +kernel)

end SunCheck14
end

-- Raster14R102
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL102 : Grid := ⟨13, 1604, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 299, 314, 359, 399, 419, 539]), [(7, [0, 512, 1024]), (0, [0, 143, 715, 858, 1144, 1287, 1573]), (13, [0, 143, 286, 572, 715, 858, 1144, 1287, 1573]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 253, 264, 286, 297, 781]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 62, 95, 104, 111, 119, 125, 127, 134, 139, 143, 161, 167, 174, 179, 191, 314, 349, 377]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 35, 39, 41, 44, 49, 59, 62, 74, 79, 80, 83, 95, 99, 104, 134, 199, 251, 255])], subDigits 0x80929b6db6db74db7ff5dfdff5ffffffffffdfffffffffffeffffeffffffffdb24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffff7f6d649249248b24800a20200a00000000002000000000001000010000000024dbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6ffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffdfdb5924924922c920028808028000000000080000000000040000400000000936ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6dbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f6d649249248b24800a20200a00000000002000000000001000010000000024dbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080929b6db6db74db7ff5dfdff5ffffffffffdfffffffffffeffffeffffffffdb240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001012536db6db6e9b6ffebbfbfebffffffffffbfffffffffffdffffdffffffffb648000000000000000000000000000000000000000000000000000000000000008000088aebb7ffffffffffefedac92492491649001440401400000000004000000000002000020000000049b8 5716 0x40494db6db6dba6dbffaefeffaffffffffffeffffffffffff7ffff7fffffffed920000000000000000000000000000000000000000000000000000000000000020000222baedfffffffffffbfb6b249249245924005101005000000000010000000000008000080000000126e000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL102 : gridL102.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH102 : Grid := ⟨10, 1631, (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 484, 517, 649, 693, 869, 979, 1045, 1309, 1397, 1573]), [(0, [0, 33, 99, 132, 231, 297, 495, 627, 1023, 1287]), (9, [0, 33, 99, 132, 231, 297, 495, 627, 1023, 1287]), (6, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 1023]), (3, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 511, 639, 1023]), (7, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 383, 575]), (2, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 287, 383, 511, 575, 1023])], subDigits 0x33f0fefffffffdffbfffffff7f7fff607f7fdf77556d77557557755755775b55777ff5ffffffffffffffffffffffffffffbfafe6e777dd17b7df7faf7fff6f3f7fdfdf77ff7fbfffffdf9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 14796 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000200000000000000000000000000000011000100010000010000000001000000000000000008001000001050000000000000010000000210011000101080010000100480000a1309050a02928201000800029089020b0613000402939107100b2880800c83c20003c003a02b0000a202c020100020008b48a202686e7223623b6232fbbbf233f7bbfbb2f3bffbb6fbbffebafc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH102 : gridH102.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R102
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need102 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 189, 1, 256, 27, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base102 : Fin 14 → ℕ := ![143, 11, 31185, 1, 945, 945, 1, 256, 945, 945, 1, 31185, 10395, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels102 : Panels := ⟨1, 945, 3082590, [], subDigits 0x8 19476 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1fffffffbfb6b249249245924005101005000000000010000000000008000080000000126dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffddd45120000000000040494db6db6dba6dbffaefeffaffffffffffeffffffffffff7ffff7fffffffed92000000000000, [3262, 3263, 3264, 3265, 3266, 3267, 3274, 3275, 3276, 3277, 3279, 3281]), (0x40494db6db6dba6dbffaefeffaffffffffffeffffffffffff7ffff7fffffffed920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124800000000, [3263, 3264, 3265, 3266, 3267, 3268, 3271, 3274, 3276, 3281, 3283]), (0x20000222baedfffffffffffbfb6b249249245924005101005000000000010000000000008000080000000126dedb7ffffffff, [3263, 3264, 3265, 3266, 3267, 3268, 3274, 3275, 3276, 3277, 3279, 3281])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs102 :
    Inputs 5443200000 840 121 1620000 558396 0 2 need102 base102 gridL102 gridH102 panels102 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows102 : panels102.ok gridL102.out gridH102.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected102 : Needed14_102 :=
  bands doneL102 doneH102 inputs102 rows102
    (xs := needed14_102) (by decide +kernel)

end SunCheck14
end

-- Raster14R103
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL103 : Grid := ⟨13, 1604, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 74, 79, 83, 95, 99, 104, 107, 111, 127, 134, 139, 159, 174, 199, 223, 242, 251, 255, 269, 279, 287, 314, 359, 383, 399, 511, 639]), [(6, [0, 512, 1024]), (0, [0, 143, 286, 858, 1001, 1144, 1287, 1573]), (13, [0, 143, 286, 429, 715, 858, 1001, 1144, 1287, 1573]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 209, 253, 264, 286, 297, 341, 385, 429, 517]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 44, 62, 80, 119, 134, 143, 161, 314, 359, 566]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 39, 41, 44, 47, 49, 55, 62, 63, 69, 71, 74, 99, 104, 107, 119, 127, 143, 159, 174, 191, 223, 224, 239, 251, 255, 269])], subDigits 0x822b9ddddceedefffebfffafffffeffefeffffffffffdf7ffffffffffffff766440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208ae777773bb7bfffafffebffbffaffbfbffffffffff7dffbffffeffffffdd99100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004444000000007ffffffefba8c44446224200028000a0020028020200000000004100200000800000113377ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddddffffffffffffffff7dd4622223112100014000500000100101000000000020800000000000000899bbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeeeffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffdf75188888c448400050001400000400404000000000082000000000000002266efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dd4622223112100014000500000100101000000000020800000000000000899bbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000400100000000000000000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000822b9ddddceedefffebfffafffffeffefeffffffffffdf7ffffffffffffff76644000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104573bbbb9ddbdfffd7fff5fffffdffdfdffffffffffbeffffffffffffffeecc88000000000000000000000000000000000000000000000808000000000104000000105b7b77ffffffffffefba8c44446224200028000a0000020020200000000004100000000000000113378 5716 0x4115ceeeee776f7fff5fffd7fffff7ff7f7fffffffffefbffffffffffffffbb3220000000000000000000000000000000000000000000002020000000000410000000416deddfffffffffffbeea31111188908000a00028000008008080000000001040000000000000044cde000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL103 : gridL103.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH103 : Grid := ⟨10, 1631, (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 484, 517, 649, 693, 869, 979, 1045, 1309, 1397, 1573]), [(0, [0, 33, 99, 132, 231, 297, 495, 627, 1023, 1287]), (9, [0, 33, 99, 132, 231, 297, 495, 627, 1023, 1287]), (6, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 1023]), (3, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 511, 639, 1023]), (7, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 383, 575]), (2, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 287, 383, 511, 575, 1023])], subDigits 0x33f0fefffffffdffbfffffff7f7fff607f7fdf77556d77557557755755775b55777ff5ffffffffffffffffffffffffffffbfafe6e777dd17b7df7faf7fff6f3f7fdfdf77ff7fbfffffdf9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 14796 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000200000000000000000000000000000011000100010000010000000001000000000000000008001000001050000000000000010000000210011000101080010000100480000a1309050a02928201000800029089020b0613000402939107100b2880800c83c20003c003a02b0000a202c020100020008b48a202686e7223623b6232fbbbf233f7bbfbb2f3bffbb6fbbffebafc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH103 : gridH103.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R103
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need103 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 189, 256, 1, 27, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base103 : Fin 14 → ℕ := ![143, 11, 31185, 1, 945, 945, 256, 1, 945, 945, 1, 31185, 10395, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels103 : Panels := ⟨1, 945, 3082590, [], subDigits 0x4 19476 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1fffffffbeea31111188908000a00028000008008080000000001040000000000000044cddfffffffffffffffffffffffffffffffffffffffffffffdfdffffffffffbefffffffbe92122000000000004115ceeeee776f7fff5fffd7fffff7ff7f7fffffffffefbffffffffffffffbb322000000000000, [3262, 3263, 3264, 3265, 3266, 3267, 3274, 3275, 3276, 3277, 3279, 3280]), (0x80020000000000000000000800002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3263, 3264, 3265, 3266, 3267, 3268, 3271, 3273, 3274, 3276, 3280, 3283]), (0x4115ceeeee776f7fff5fffd7ff7ff5ff7f7fffffffffefbff7ffffdffffffbb3220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888800000000, [3263, 3264, 3265, 3266, 3267, 3268, 3271, 3274, 3276, 3281, 3283]), (0x2020000000000410000000416deddfffffffffffbeea31111188908000a00028000008008080000000001040000000000000044cdd7777ffffffff, [3263, 3264, 3265, 3266, 3267, 3268, 3274, 3275, 3276, 3277, 3279, 3280])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs103 :
    Inputs 5443200000 840 226 1620000 558141 0 2 need103 base103 gridL103 gridH103 panels103 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows103 : panels103.ok gridL103.out gridH103.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected103 : Needed14_103 :=
  bands doneL103 doneH103 inputs103 rows103
    (xs := needed14_103) (by decide +kernel)

end SunCheck14
end

-- Raster14R104
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL104 : Grid := ⟨12, 1266, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 119, 125, 127, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 251, 255, 269, 279, 287, 335, 559, 575, 755, 767, 863, 895, 959]), [(9, [0, 175, 350, 525, 875]), (12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (0, [0, 11, 33, 44, 66, 88, 253, 440, 572, 594, 671, 682, 748, 770, 803, 858, 869, 902, 968, 1034, 1078, 1133, 1166, 1210]), (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 161, 167, 179, 188, 191, 209, 255]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 242, 255, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 575])], subDigits 0x40000000000000000000400000000000060000c010000020800004040829269b6db6d9bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff814000400400601400000002000444014808402480214250050041488001a840014020802000000080204100004006084000a800a4426800c020242804068843240001020004060004000208228200220240040045a0c20000004804884d24404404004142126584024844908 11680 0x14000400400601400000002000444014808402480214250050041488001a840014020802000000080204100004006084000a800a4426800c020242804068843240001020004060004000208228200220240040045a0c20000004804884d2440440400414212658402484490014000400400601400000002000444014808402480214250050041488001a840014020802000000080204000004002084000a800804220004020242804020842240001020004040000000000200000200000000004800000000000000844200000040001021220800240040040000000000000000000400000000000060000c010000020800004040829269b6db6d9c000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL104 : gridL104.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH104 : Grid := ⟨10, 1751, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 264, 341, 374, 429, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529, 1573, 1639]), [(3, [0, 25, 75, 150, 175, 325, 375]), (5, [0, 16, 32, 48, 112, 160, 192, 272]), (0, [0, 33, 99, 132, 198, 429, 495, 627, 792, 891, 1122, 1287, 1617]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287, 1617]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279]), (1, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 203, 245, 273, 308, 329, 343, 413, 497, 518, 553, 623, 693, 833, 1001, 1043, 1253, 1393, 1568, 1673])], subDigits 0x200032020a600941880288038008004368062e006a05c8008a02a55a3809c825c8ac3ae89a582c1901a030e0abe921402ae1a805cdc28487366d20a2a00f08d220fa18ba32132e7778c39ebb2c9fea7e29e765bf773cfe16cf27fd39f1cefea9f6f19e3e7ff27de6f96f4fbddbcbe2bfff1fcfefdafe7cff6fef9fdfcbfffbfefb7de6ff7cef76ffebf1abfbbbff3dffffff7e7fffb7fffff7efdaf7fff7fffff7fdffffeff6ffffdfffffffefffefffffdffffef7ffefef7dffffffffffffffff7ffffffffffbeffefffffffbfffffffffffe 15304 0x200000000000000000000000000000000000000000000000040000000000000000000000000000000000000000200002000000400040020000200000020040000118220000440004000a400400071802040600c1001408201080040808408310040408984000401080802d5010041187944208058038903500874248a79b21aa6b83bc84a001d442e423fcb3f0db7a7cd0b0cc62cbc06764ef043fee7d6cff077afde9c7ed6d85cfc7fd8f7897fa0db939ec8bd9cd7601ed79bf471f86bf98cb619e735daa4995cbb326c1ecdfb6aab63ef557914e7a9bf81f7cfecc1ffe74e4e5ee535e5afc6fed4de73ff72574d7f9bcd336dec7cbdffbef7fed5f7fdfebb7ffb7fdff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH104 : gridH104.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R104
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need104 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 675, 1, 256, 27, 1, 175, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base104 : Fin 14 → ℕ := ![3575, 22, 28512, 6048, 1, 21600, 1, 6912, 864, 1, 175, 28512, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels104 : Panels := ⟨1, 864, 3027005, [], subDigits 0x2 20492 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7d7fff7ff7ff3fd7ffff7ffbfff777fd63ef7e36dfbd7b1ef5ff7566efaca24924120c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3518]), (0x28000800800c028000000040008880290108049004284a00a0082910001108000804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3503, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518]), (0x800000000000000000008000000000000c000180200000410000080810500d36d96db27fbffffffeffbf7dffff7ff3ef7ffeaffeb77b2ffe7fbfb7aff7f2ef79b7fffdfbfff7f3fff7fffbefbafbffbbfb7ff7ff74be7bffffff6ff6ef65b77f77f7ff7d7bdb34f7fb6f76df, [3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3518, 3519]), (0x200000008000000000048009001000000000009000200000000000004000800041005040004048008008241840000009009001208808800008080008a0800108120, [3504, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518, 3519]), (0x2400002000100400000010040800000800410800150010084400080404850080410844800020400080800000000004000004000000000090000000000000010884000000800020424410004800800, [3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518, 3519])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs104 :
    Inputs 5443200000 840 25 1620000 669783 1 2 need104 base104 gridL104 gridH104 panels104 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows104 : panels104.ok gridL104.out gridH104.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected104 : Needed14_104 :=
  bands doneL104 doneH104 inputs104 rows104
    (xs := needed14_104) (by decide +kernel)

end SunCheck14
end

-- Raster14R105
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL105 : Grid := ⟨13, 1239, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 242, 251, 255, 269, 287, 314, 319, 323, 349, 449]), [(13, [0, 143, 286, 429, 572, 715, 858, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 3, 4, 5, 6, 9, 19, 44, 55, 71, 119, 134, 143, 179, 287]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 385, 451]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 59, 62, 74, 79, 80, 83, 89, 99, 104, 107, 111, 119, 127, 134, 139, 143, 149, 159, 161, 174, 179, 188, 199, 215, 223, 251, 255, 269, 279, 287, 314])], subDigits 0x1 13824 0x2202220000126e000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL105 : gridL105.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH105 : Grid := ⟨10, 1772, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 253, 264, 319, 341, 385, 429, 451, 484, 517, 605, 649, 759, 814, 869, 913, 1089, 1144, 1221, 1309, 1375, 1529, 1573, 1639]), [(0, [0, 33, 99, 132, 198, 1122, 1287, 1617]), (5, [0, 16, 32, 48, 112, 160, 192, 272, 832]), (2, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1085]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 625]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 111, 139, 159, 174, 223, 279]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 159, 174, 199, 223, 349])], subDigits 0x4010104035604053121554cf75d546555755d454744f5dcd1dcfe7ff86ff7fcffff9fffbeffffdf9fdffdff3fdffdffffdfffffffdfffffff7ffdf7dffdfffffff7ffffffffffffffffffffff7fffffffffff7ffffff77fff7fffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffffffdfffffffffffffffdffffffffffffff8 16012 0x20000000000000000000000000000020000000000000000000000000000000040000000000210002000000000000000040000000000000000000000000200000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000002000800000000000000000000000000000c00000012080002100028987c1091030c5ef5cf779dff5bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH105 : gridH105.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R105
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need105 : Fin 14 → ℕ := ![143, 11, 891, 1, 35, 27, 1, 256, 27, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base105 : Fin 14 → ℕ := ![143, 11, 28512, 1, 30240, 864, 1, 6912, 864, 4320, 1, 6237, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels105 : Panels := ⟨1, 864, 3062016, [], subDigits 0x4 20852 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfdddffffed92000000000000000000000000000, [3544, 3545, 3546, 3547, 3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559]), (0x2202220000126dfffffffffffffffffffffffffff, [3545, 3546, 3547, 3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs105 :
    Inputs 5443200000 840 241 1620000 461024 0 2 need105 base105 gridL105 gridH105 panels105 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows105 : panels105.ok gridL105.out gridH105.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected105 : Needed14_105 :=
  bands doneL105 doneH105 inputs105 rows105
    (xs := needed14_105) (by decide +kernel)

end SunCheck14
end

-- Raster14R106
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL106 : Grid := ⟨13, 1238, (3, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 89, 95, 99, 104, 111, 125, 127, 139, 143, 159, 161, 167, 174, 188, 191, 199, 223, 224, 239, 242, 251, 255, 279, 287, 299, 319, 335, 349, 383, 399, 431, 449, 485, 503, 524, 539, 647, 674, 755, 809]), [(0, [0, 143, 286, 429, 715, 858, 1001]), (13, [0, 143, 286, 429, 572, 715, 858, 1001]), (10, [0, 1, 2, 3, 5, 8, 18, 43, 46, 61, 103, 124, 126, 133, 142, 158, 173, 187, 190]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 374]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 119, 125, 134, 143, 149, 159, 161, 167, 179, 188, 199, 209, 223, 239, 251, 255, 269, 279, 377, 383, 431])], subDigits 0x4 13812 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL106 : gridL106.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH106 : Grid := ⟨10, 1772, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 187, 220, 253, 264, 297, 319, 341, 429, 484, 517, 539, 605, 649, 682, 759, 781, 869, 979, 1045, 1144, 1221, 1309, 1375, 1529, 1573, 1639]), [(0, [0, 33, 99, 132, 231, 1122, 1287, 1617]), (4, [0, 16, 32, 48, 112, 160, 192, 272, 832, 1392]), (2, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1225]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 555]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 111, 139, 159, 174, 199, 279, 399])], subDigits 0x105024405050016350c710d54614575df45563565dd55dcd5cdff563dfdfbfedbfd9ffffffffefffbefdfdfffffbfffffff7fdffffdffff7ffffffffffffff7ffffbfffffffffffffffdffffffffffffff7fbfffff7fffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 15276 0x2000000200000400000000000000000000000200000040a0000005000000100800000000010000500000020000000020000000000000000000000080400000000000000000400000000000000000000000000000000000000000000000000000000008000000000000200000000000200000040004000800000808002000504884122d91986e744b650c7f59ffdfefff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH106 : gridH106.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R106
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need106 : Fin 14 → ℕ := ![143, 11, 891, 1, 35, 27, 256, 1, 27, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base106 : Fin 14 → ℕ := ![143, 11, 28512, 1, 30240, 864, 6912, 1, 864, 4320, 2, 6237, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels106 : Panels := ⟨1, 864, 3062026, [], subDigits 0x1 20836 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3545, 3546, 3547, 3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs106 :
    Inputs 5443200000 840 346 1620000 454113 0 2 need106 base106 gridL106 gridH106 panels106 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows106 : panels106.ok gridL106.out gridH106.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected106 : Needed14_106 :=
  bands doneL106 doneH106 inputs106 rows106
    (xs := needed14_106) (by decide +kernel)

end SunCheck14
end

-- Raster14R107
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL107 : Grid := ⟨10, 1188, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 191, 199, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 404, 485, 511, 671, 799]), [(0, [0, 1001]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 26, 27, 29, 31, 34, 41, 44, 47, 53, 59, 62, 69, 80, 89, 104, 134, 139, 188, 209, 242, 314, 404, 566]), (4, [0, 1, 2, 5, 6, 7, 13, 39, 41, 44, 62, 63, 125, 127, 134, 139, 143, 159, 167, 179, 188, 191, 209, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 383, 431, 447, 479, 503, 511, 559, 566, 575, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 62, 63, 69, 74, 95, 104, 107, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 239, 279, 349, 377, 404, 419, 524, 559, 566, 647, 674, 755, 767, 799, 839, 863, 895, 899, 944, 959, 1007])], addDigits 0x400000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000010000400000000000000400000010400000400000000010000400000000000000000000010010400000000010000400400410000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000000000000000010000000000000b80fffbffffffeffffbffffffffffffffbfffeffefbfffffbfffffffffeffffbfffffffffffffffffffffeffefbffbffffffeffffbffbffbeffffffffffffffffff000000000001000000000000000000010000000000000000000040041000000000040601000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffbffbfffefffffffffffffffffffeffffffffffffffffffffbffbeffffffffffbfffeffb4826ffffffffffffbffffffffffffffbffffffffffffffffffefffffffffffff07f 4832 0x4b7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffd900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL107 : gridL107.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH107 : Grid := ⟨11, 1394, (0, [0, 11, 22, 33, 44, 55, 66, 77, 99, 143, 165, 209, 220, 253, 297, 341, 374, 429, 451, 484, 605, 649, 682, 759, 781, 869, 913, 979, 1045, 1144, 1221]), [(7, [0, 5, 15, 30, 35, 65, 75, 135, 155, 315]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 310]), (11, [0, 11, 22, 33, 44, 55, 66, 88, 220, 451, 682, 759, 869, 913, 979, 1045, 1144, 1221]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 111, 127])], subDigits 0x3afffdfff7ffffbfdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 13668 0x8000000001000000000000001000010000002000040000400000400000008050008050000040001510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH107 : gridH107.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R107
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need107 : Fin 14 → ℕ := ![1001, 11, 891, 25, 1, 27, 1, 1792, 675, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base107 : Fin 14 → ℕ := ![1001, 11880, 35640, 5400, 1, 1080, 1, 1792, 5400, 1, 1, 35640, 11880, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels107 : Panels := ⟨1, 1080, 1505520, [], subDigits 0x1 15616 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4b7d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1395]), (0xffffbffbfffefffffffffffffffffffeffffffffffffffffffffbffbeffffffffffbf9feffb480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1398]), (0x1000000000000000000010000000000000000000040041000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1399]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1400]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1401]), (0x26ffffffffffffbffffffffffffffbffffffffffffffffffefffffffffffff07f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1398]), (0x400000000000000400000000000000000010000000000000b80fffbffffffeffffbffffffffffffffbfffeffefbfffffbfffffffffeffffbfffffffffffffffffffffeffefbffbffffffeffffbffbffbeffffffffffffffffff, [1395, 1400]), (0x40000001000040000000000000040000001040000040000000001000040000000000000000000001001040000000001000040040041000000000000000000, [1395, 1401]), (0x40000000000000000000000000000000000000, [1395, 1402]), (0x40000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1403]), (0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1398, 1399])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs107 :
    Inputs 5443200000 840 217 1620000 741608 0 1 need107 base107 gridL107 gridH107 panels107 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows107 : panels107.ok gridL107.out gridH107.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected107 : Needed14_107 :=
  bands doneL107 doneH107 inputs107 rows107
    (xs := needed14_107) (by decide +kernel)

end SunCheck14
end

-- Raster14R108
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL108 : Grid := ⟨8, 1149, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 26, 27, 29, 31, 34, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 83, 99, 104, 111, 125, 127, 134, 139, 159, 161, 167, 174, 188, 191, 199, 209, 223, 239, 255, 279, 319, 323, 335, 349, 359, 377, 399, 404, 419, 447, 503, 511, 559, 566, 599, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 895, 959, 971, 1007, 1049, 1079]), [(3, [0, 512, 1024]), (0, [0, 5, 34, 62, 134, 404, 566, 755, 809, 839, 863, 944, 959, 1007, 1023, 1079, 1119, 1133]), (2, [0, 1, 2, 4, 5, 7, 9, 11, 13, 14, 15, 17, 19, 26, 29, 31, 34, 39, 41, 44, 47, 49, 55, 59, 62]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 26, 27, 29, 31, 34, 44, 59, 62, 63, 80, 104, 127, 134, 179, 188, 242, 314, 319, 323, 404, 485, 539, 566]), (8, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 693, 759, 781, 814, 869, 880, 913, 979, 1045])], subDigits 0x200000000800000000000000000000000004 8632 0x10000000040000000000000000000000000000000000000000000000602800000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL108 : gridL108.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH108 : Grid := ⟨11, 1478, (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045, 1309]), [(8, [0, 5, 15, 35, 75, 155, 315, 635]), (11, [0, 33, 99, 132, 231, 297, 495, 627]), (0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (2, [0, 33, 99, 132, 231, 297, 495, 627, 1023]), (5, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 511, 639, 1023, 1279]), (3, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955, 1275])], addDigits 0x217144160f021bd081314415c0dd00c6c4cc74410469ea81d0b373851d754b5471585d1182ee9d505154f43d7619bf16554504935835a3d55755517d5437d5130dd7949e57760c11d6ef3c43dfbdb96bb0fc474d77d5516f957673cf3565dafc9ed6ff5173d7dfd9ffadff7455ff74f637fdfcf9ff57f95d5fd1fedf9bffdff9bfdd3c77fff79ff7db5b55ffc15fadfd576ecff6ef7ef37dfbb71df5f7de7ff65d98ffed1cf6effffbedf3bb75f37fdd7efd7ffff7fd7ffe5f7ffff775dc9ff7f7f76fff3ff757eddd55fd7fc7ff7dff5ff7defdff575dfff7ffff9f5ffffff7fffe57fedbffef9b7bdeff5b75f7fffccfdb7dddff27fdffff37d7b5ffc9f7f7dd6dffdbfffeffffffdfdff6dbff5edfffb77d7fbbbdfde5f5fffffbfdf7cb7ddfdbfdfffd8ddf7fd7fff3ff97fffdfbf7dffeffff7dff57ffffff9f7bff57fbffff5ff7dffff5dfff7df3ffffbffff7dffdfdff7ffff77ffff7f73ff5fff7ffddff76d7ffffffdff6ffdfdffff717ffffbfdfffff5fffdffff7bfffffffffbffd7fd4ffff7f6fdfffffffffaffffff7ff57bffffdfffdfdefffffffffffffff7ff7fdf7ffffffffdffbef7fdfffffdffff87ffe7ffffff7fdffff9ffffff5fdfd7dffdffe9ffdfffffcf77f7d79fffffdf7ffffffffefbfffffffff77fddff7f7ffbfcf7dffffd7fedfdb7dff7ffffdfbfff7dff7dff7ff5f7ff7f7dff5f9fdfffdef77ff7fef7fdfffff73fffb7fffff7fffff7df55fffffdffff57ff7ffffffb7feffbffffffffddffdffd7fffffff7fdfffdf7dffffff7ffdfff77ffffffffffdffffdfdfeffffdffffff74fffffffffffffffdffffffffdfffffffffffffdffff5dffffffff5ffffffffdffffffff7fffffffffeffffffffffffbfffffffffffffffffff7ffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffff7d7fffddbfffffffdf7ffffffff5fffffffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffdfffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff77ffffffffffffffffffffffffffeffffffffffefffffffb7dffffffffffffdfffffffffffbffffffbfffffffdffffffffffffffffffffffffdfbffffffffffffffffffffdfffffdffffdfff7fffffffffbfdffff7dffffffffdfffffffffffffbfdff5fff7ffffffffffffffffffffffffffffffffdfffffffffffddfffffffffffffffffefffafffffffffdfffffdbfffeffbddfffff7ffffefffbfffffeffbfffffffdfe9fffffffdf7ffffddfffffbffffffffeebffffffffeffffff8ff7fffffffffffffffdfdeffbffffbfffffffffbffbfffbfffff7ffffffefff7ffffdfffffffffffff7fffffffbff7efffbbcffffedfffffd7efffffef6bfefff7fffefb7be7ffffeff4bffe76ff91ffffffeffff79e17fefbff8bc77bfffdf7faf6fcfffb6efb3daf7efbfd9cdfebcff7f7fb2bbffce5ef7ad98ef7dfddd7b7ed8f75edf4bfa2c7b3a7def33e8fb6e8fed1d7b5ff7fbabe87abf6fe5bef75ee1f3bbd1b99e3dbebc5d96f7bef7127d6f7dedb8b6abda445a7fef6cb0c5901ea2f8853f4e202b1ca71c151ac45a028723c9c0c0a010b66098120320680c2896 376 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH108 : gridH108.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R108
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need108 : Fin 14 → ℕ := ![143, 77, 891, 25, 1, 27, 1, 256, 4725, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base108 : Fin 14 → ℕ := ![135135, 10395, 31185, 4725, 1, 945, 1, 256, 4725, 1, 1, 31185, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels108 : Panels := ⟨1, 945, 4596, [], subDigits 0x8 9856 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1ffffffffffffffffffff9fd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (0x6027fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffff, [5, 6, 7, 8, 9, 10, 11, 12, 13]), (0x80000000200000000000000000000000000, [6, 7, 8, 9, 10, 11, 12, 13, 14])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs108 :
    Inputs 5443200000 840 97 1620000 520928 4 0 need108 base108 gridL108 gridH108 panels108 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows108 : panels108.ok gridL108.out gridH108.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected108 : Needed14_108 :=
  bands doneL108 doneH108 inputs108 rows108
    (xs := needed14_108) (by decide +kernel)

end SunCheck14
end

-- Raster14R110
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL110 : Grid := ⟨9, 1256, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 287, 314, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214]), [(3, [0, 175, 350, 525, 875, 1225]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 479, 503, 524, 559, 566, 647, 671, 674, 699, 755, 767, 863, 899]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 191, 199, 209, 215, 223, 224, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 431, 447, 449, 479, 524, 559, 599, 629, 639, 674, 699, 719, 799, 863, 895, 959, 1007, 1049, 1119, 1199])], addDigits 0xa32a222a6280000000000000000000021000010904000840990c21008410802809408080000900001000000000000000020004090000009101000000800000000100000810900000080200040000080900001100000800100900000900400020010900000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000008400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000f004841c4d4086ce1d10c80cdc058dc6f84490cb6c02890d19c66418e834826114104864d2812c02ffec906524d0c81496694e96182c96eb04846d6cc241c49ad964c2c12918c004d2cb0c9a49bcf3496e48cf34825f2c16e8ac03c9340259e0d0492407cb569a5da5935ca4000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000080000000000080200000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000008000001000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000002000040000000000000000000040000001010100000400000008000000400000000000011c0100a440a004d8440000000009000480000000000001000010000400010000010000400000000080002000000080000040000201000009000000000000000000000000000000000000000000000000200000000000000000000000000001000000000400000010000000080400000000090420000013200000001000010000000000000000000040000000000000000001002000002000000080000000400200000008000001000000000002000200400000240200000000000000000400200040001089640400081001011050000000012240040040491c0360a440e9044044004000100000104000200048004101244a4020c008000104809004000104100328b0ca20a2ca28b28348820a0ca2ca20a409a32a222a628a0620826822026422806ab2824d0fc64a2bffdfffffffffffa2280940808100090040100001200100097ffff3feff7fbf5ffb1fbbfd2cdf1002401180248c30dc000109825a4410c04109090091880c88811559fa289ffa69a27a69bf8348805a04a2d260a41900004040040a46208268220264629068a2935c46c26f73bf66f39eff7bee3ad2f6b76b7efee6a7bfebffbffdbffbffbff4e37a965bb7166a369bffbe7ffff6ffeabffed7ef6fffbef7d9fffbdbbfb7f6fffaeeefbff7feeff6feffd6ffbfff5ffef6bfbffdbefffff6fffffefffffffffffdfffdffbfffffdbddffffffffffffffffffffffffffffef77dffffffffffffffffffffffffedfffffffffb7fb7dbfffffb6fbefffffffffefffffef7fffffffb7fffffeffa5bfff3fbefffeff7f7ffbfffefbef7dd74f35df5d35d74d7cb77df5f35d35df50f6149459419511580c7117103d8341101504711070110554000000000000005dd7f6bf7f7efff6ffbfeffffedfeefff6800000000000000000000002c000effdbfee7fda73cf23fffef67da5bbef3fb6f6f6ff6e77f3777eea8605d74005965d0596407cb77da5f35d259f5be65cd59d959975b9df7d97ddfd9b9d6f914d6ca2b039908 672 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL110 : gridL110.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH110 : Grid := ⟨10, 1714, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 264, 297, 319, 341, 374, 385, 429, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(3, [0, 64, 128, 192, 256, 448, 640]), (7, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287, 1617]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 199, 223, 279, 349]), (9, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 203, 245, 273, 308, 329, 343, 413, 497, 518, 623, 693, 833, 1001, 1043, 1253, 1393])], subDigits 0x12fb3fffdffdcfffffdf6ffabf6bb7fffdb7d7fdfffffffffffffffffd7fffffbeff6fafdffdfffffffddffdf7fb7dffeffffffffffffffffffffffebffffffffdbfffffbfdfff77fffffffbffffffffffffffffdffffffffdffffffffdfffbffbfffffffffffffffffffffffffffff76fffffefbffffffefffffeffff7fffffffff7dfffffbffffffffffffffffffffffffffffffffdffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffc 12768 0x20000000000000000000000000000000000000000000000000800000000000000000000000000000000000010002000000000000000000000000000000000004000010000000000000000000000480000000004000000000000000000800080000000400080400004000000010480016010000010c000000800024204100900020044000000004000805100008000201000000000104b00801801020004222104800040804b00104181a009080040aca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH110 : gridH110.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R110
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need110 : Fin 14 → ℕ := ![143, 11, 891, 175, 1024, 27, 1, 1, 675, 1, 7, 891, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base110 : Fin 14 → ℕ := ![143, 9504, 28512, 175, 27648, 864, 1, 1, 21600, 1, 6048, 28512, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels110 : Panels := ⟨1, 864, 1480896, [], subDigits 0x2 16744 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xe6149419019111180c7117103d830100110460003011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1714, 1715, 1716]), (0xb00484184940864a1d10c80cdc0189c6f80490ca28028908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1714, 1716, 1724]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1714, 1719, 1721]), (0x100000000004000000000000000000100000110000000500000000000000000892f2312256ec26800122f9ac90a27ab68000000000000000000000028000a65029a213c8424323b29246100120000b201272082642013610600600440000005001040000021400210400151, [1715, 1716, 1717]), (0x4040000040000000000000400000000010400000500000000000000010400486492812c027bec906124d0c8140000000000000000000000000000049a496482c12118c004d2cb049a49bcb3496e484f24825b2416e8a8004934005960d0492403cb569a4d259248a4, [1715, 1716, 1717, 1724]), (0x400000000000000440400081000011050000000000240040000000000000000000000000040000000000040002000000040002400002000000000040010000000000001000000000000000000000000000000000, [1715, 1716, 1719]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1715, 1716, 1720]), (0x40000000000000000000000000000010100000400000008000000400000000000000000000000000000000000000009000400000000000000000000000400000000010000400000000000000000000000000040000001000001000, [1715, 1716, 1721, 1724]), (0x800000000000006208228220200008068a2824806c24a222300b2107c2340020000000000000000000000000001000019200218141291062200093108430002400000240420040000000000001000000000000008080080010040000610010010400400000010000000000, [1716, 1717, 1718]), (0x40000000000000800000000000040000000000004000000019c46418e83482600000000000000000000000000000000092694e16082492610480692cc241c0000000000008000000000008000000000000008000000008000004038000020080000000000000000000010400, [1716, 1717, 1718, 1724]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1717, 1719, 1724]), (0x200000000000000000000000000000000000000000000010000000000000000000000020000012200000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000, [1716, 1717, 1720]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1719, 1720]), (0x40000001000000000000000000000000000000000000011000002400000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1719, 1721]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1719, 1722]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1719, 1724]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1721, 1722]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1723]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1723, 1724]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1724, 1725]), (0xa32a222a6280000000000000000000021000010904000840990c21008410802809408080000900001000000000000000020004090000009101000000800000000100000810900000080200040000000900001100000800100900000900400020010900000040000000000, [1716, 1718, 1726]), (0x801008040a00040440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1719, 1721, 1724]), (0x80000000000000000000000000000000000000000000000000000000, [1716, 1719, 1726]), (0x1000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1720, 1722]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1721, 1723]), (0x100000000000200000040000024020000000000000000000000000000108820000000000000000000000001200000000040000200000000000000000000100000000000000048000001004a4000800000010080800400000410022890ca20a24a28b28308800a04a2c220a, [1717, 1718, 1719]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000080000000000000000010000000010000000000000000000080000000000000000000000000000000000, [1717, 1718, 1721]), (0x80000000, [1717, 1719, 1724]), (0x80000000000090000000000000000001000000000000000000000000040000000000000000001000000000000000000000000400000000000000, [1718, 1719, 1720]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1718, 1719, 1722]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1718, 1719, 1725]), (0x80000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000, [1718, 1723, 1725]), (0x400000000000400000000000000000000000000000000000000000000000000000000000000000000002000000080000000000200000008000, [1719, 1720, 1721])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs110 :
    Inputs 5443200000 840 172 1620000 910542 0 1 need110 base110 gridL110 gridH110 panels110 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows110 : panels110.ok gridL110.out gridH110.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected110 : Needed14_110 :=
  bands doneL110 doneH110 inputs110 rows110
    (xs := needed14_110) (by decide +kernel)

end SunCheck14
end

-- Raster14R111
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL111 : Grid := ⟨13, 1406, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 269, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 479, 511, 524, 639]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (10, [0, 1, 3, 8, 15, 23, 29, 62, 134, 149, 159]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 53, 55, 62, 69, 74, 83, 89, 104, 107, 161]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 99, 104, 127, 134, 143, 149, 159, 161, 174, 179, 188, 199, 223, 255])], subDigits 0x1fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe 15908 0x1fffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL111 : gridL111.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH111 : Grid := ⟨10, 1544, (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799, 1119]), [(3, [0, 320, 960, 1280]), (0, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (7, [0, 7, 21, 28, 49, 63, 105, 133, 168, 217, 273, 343, 553, 693, 1113, 1393]), (8, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 555, 625, 715, 835, 1115, 1255, 1435])], addDigits 0xc214022480064021a001801050018202244e2c00625340334918420b00140914531100020040f80050119840080d1040c101167401f0000f02804c008c04848934080800864829036128100a600202140816e0b048320249004c4a004b2110800174256221d69934006982800825305019d0312013120080680c26103212851c844088234c23b268092ae86089034484184650cd03844a0ca613104322caa351665b6d450e19301cc3b18691b9b396a0d28a48b2a626a4a6048e50ccd0c7229322c373400186202d5a7a7cc845240009ae6b88668ec8b6805f249a064c1728b6df4a479e9b22c0b723a66efde7ef26a3ac949c6f74f95d25b7952df6533fb3eb178e59e578644cbbd858098465fb6baabfe9ab208f59855fcf2ab2f7fe7efac5e3693e6ab2d271695dcd24ba6cfaf6e46e7ad4186538e5de8ee3dfdbd656f64dda732de33d6b939b675942ffc7ff7afef5f5775ed4c0cfefdede579afe6fdff704f3579fc3ede6c4dfd73ed2edd65f4cf96a7f95adb9ffdbef7d75eedd3fd5dbdddfedf5dfdfbffff747deff5fe6ddf9f97ff7fefeffed3bfbf79ffbfffbffff77dbdebbfff7fdfdddfdfbd1bfee6ddb7fc7fe7fddf4fbcfffffece1fffefbf7fbbeff7ed7f7b5cfffffbf7f77bfefd7bdfef5f5c7fefefff2b7bf7fb3f735af761abd7ff63def37bfe67fefb7fdddfffffef7fcfefdedf7fdeedfe6effdff37ffeffdffffebf7ffffbfdfefdffff7feb5fba6dfffdffddff7f77fff73fdf6df7c7f9dfff77b777effdd7bfffff7ffdffbfffeffffffffeff7f7fbdfffdffedf5feefffc77dfe3f7ef59bff7dde57fcff3fffaffdfefffd75fffb9bfff7efdf7ffffdd1fffdf3f7f7ffff7ed7fe3ffdffffffffbeff57fdff7f7ffffffff7dff6f7cfd7dbffff7fffdff7fdfefb7fdff7ffff7ffffffdfffbef7ffff7ffbffffdefdffffddfffef7df7ffffffffffff3f477ff7ffd7fffff7ff7ff7ffff5f5f7fffffffffbfdfffffff7fffffffd7f7f7ff7fffffffffffff7fff7fffdf7ffff7fdfffffde77fffbff7ffffffffffffffff77ffffffff7ffffffffeffffffff7ffffff7f7ff7ffffffffffff7ffffffffffffefffffdffdfffffffff7ffff7ffff7ff7fffff7fffffdffff7fdffd7ffffffffffdfffffff7dffffffdfffdffffffffffff7ffffffffffffffdffdfffffffffff5fff7fdfffffffffff7f7ffffff7fffffff7ff7fffffff7ffffffffffffffffbfffffff7fffffff7ffffdffffffffffff7fdffffffffffffffffffffffffffff7ff7fffff77ffffff7ffffffffffffffffffffffff7ffffffffffffffffeff7fff7ffffffffffffffffffbffff7f7ffffdffff7ffffffffdffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffdffffffffffffff7ffffbfffffffffffffffffff7fffffffffffffeffffffffffffffffffffffffbffffdfffff7fffff7ffffffffffffff7ffffffffffffffffdfffff7ffffffffefffff7fffffffffffffffffffffffffffffffdfdffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdff7ffffffdffffffffffffffffffffffdfdfdfffdffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffffbfffffffffbf7ffffffffffffffffffffff7ffffff7ffffffffffffffffffffff7fffffbfffffff7fffffffffefffff7ffffffffffff7fffbfeffffffbffffffffffff9ffffd7dfffbffffffff7fffcfffffdfdffffffff7fffffb77dfeffff7fffffff7ffff7fffbffff7fffffdf7fffff7efd5ff7f3fbffffdffefdfff5ffffefffdf7effffff9dffffffdfffeeedeefffffddbff7fdfd7f7fffff6e775e5d6f4eff3ff7fd7ed3f5b73fc9f77ffff1e7f6b59b7f6ef3fdffffcff7fddffdffdeadbf7f4edffffdffffef7fffff7cff9efefdcfdbffbfffbb7fb75deffeffedfeffeadfefb77fd4f4f24cfbbefb19775ebfbbfdb7b53dd5aff63bfccb7ddbdffd9f8fcfb3fd3073e5dddde06ecbde3fcb7fea55fb6f7feff4b9f33beebffebf7f56e6df12cbfe0d5ffdfab7d3ddb7e9b63f56a8deb9ae3f5efdac9671fccfd84f5d98ff77d9d3844fa1ab7cc58be48d5a2842d46246c03e6419c0734139ee96d5fd471e8985a005da837db15691534db3488ca4168c0408420811601cb3193c0931140f496074ca023c40d9d0514012408c05e840d94004480252800132016ec4429001920002a8061400422000220028a000a640001008 772 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH111 : gridH111.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R111
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need111 : Fin 14 → ℕ := ![143, 77, 891, 1, 5120, 27, 1, 1, 189, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base111 : Fin 14 → ℕ := ![143, 66528, 28512, 1, 138240, 864, 1, 1, 6048, 4320, 1, 28512, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels111 : Panels := ⟨1, 864, 1334016, [], subDigits 0x8 15272 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1563]), (0x1fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1564])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs111 :
    Inputs 5443200000 840 76 1620000 1218781 0 1 need111 base111 gridL111 gridH111 panels111 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows111 : panels111.ok gridL111.out gridH111.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected111 : Needed14_111 :=
  bands doneL111 doneH111 inputs111 rows111
    (xs := needed14_111) (by decide +kernel)

end SunCheck14
end

-- Raster14R112
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL112 : Grid := ⟨13, 1406, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 174, 179, 188, 191, 199, 215, 223, 224, 239, 251, 255, 269, 287, 299, 314, 319, 323, 349, 359, 383, 399, 404, 431, 447, 449, 503, 524, 575, 599, 639, 719, 767, 799, 809, 895, 899, 959]), [(0, [0, 1001]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (7, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 518, 553, 560, 623, 693, 749, 833, 938]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 199, 215, 224, 239, 242, 251, 269, 287, 314, 319, 349, 359, 399]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 17, 19, 20, 23, 24, 26, 27, 34, 39, 53, 63, 71, 74, 79, 80, 95, 99, 104, 139, 143, 159, 161, 174, 191, 199, 223, 224, 242, 251, 255, 269, 279, 287, 299, 319, 323, 335, 349, 359, 377, 383, 399, 447, 449, 511, 539, 559, 566, 575, 599, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295])], addDigits 0x200000004100008140000008a04000000000000000208200008000004000040008204824000000040000040000000008804000000200000000000008008840a0c000000208000000008040200000000800000020200a0000880080000002000000c000000800000200800100208800a2c8c8022248828aa0028a24248820a2838802080822084d224a08a2c26c828a08a0c22226ca28008860a24a08024820a20208820a0420020b82c8002ac840a24a08020268a28240009b24e0d22ca2cb08264068324b44209048228224204a2426a22422c820268828320061000328248320020a00a4482000080000420022020000804002080004000020c024808000000800040820000000800000000000000000000000008040820000000000000200000240208024000a08000220220a0000800080800020000000c220020820200200a28108328860a2cac8022268808aa8068a24248820a2c38802880822884d220a08a2c264828208a0c22222ca28008860a24a00020820a20008820a0420020382c8002a8840a24a08020268a28240009b24605220a2c308064068324b44209008228024204a2006222022c02022802832006100422024806002000804000000000000400000800000800000400000000800080000000004000000000000000800400000020000000000000800080020c00000020800000000800000002080880c000800200000000800000040020200204804208004000a00040800220000000108008300020a08a0482000080000420022820000004002c80004000820c824809000040800040820000009804002000200000000000008008040824000009000040208000248fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffbffffff7ffffffffffffffffffff7fffffffffffbffffffff7fff7fffffffffbfffffffffffffff7ffbffffffdfffffffffffff7fff7ffdfbffffffdf7ffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7fff7fffffffffbfffffffffffffff7ffbffffffdfffffffffffff7ffffffffbffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffffff7fffffffffdffffffbffffffffffffdffffffffdfffffffbfffffffbffdffffffffffffffffffffffffffffffffffffbffffffff7fff7fffffffffbfffffffffffffff7ffbffffffdfffffffffffff7fff7ffdfbffffffdf7ffffffff7fffffffdf7f7ffbfff7ffdffffffff7ffffffbffdfdffdfb7fbdf7ffbfff7fffbf7fffdfffffffef7ff7cfffff5ff5fb7dffff7ffffbdffddfdffffffbffdf7fffbffffdf3fdb7f7ffffff7fffbf7dfffffff7fffffffffffffffffffffffff7fbf7dfffffffffffffdfffffdbfdf7fdbfff5fffffddfddf5ffff7fff7f7fffdfffffff3ddffdf7dfdffdff5d7ef7cd779f5d3537fddd977f755ff975dbdb77df5d3c77fdf7f7ddf7b2ddf5f75d3d9b7d7df75f3ddddd35d7ff779f5db5fffdf7df5dfff77df5fbdffdfc7d37ffd577bf5db5f7fdfd975d7dbfff64db9faddf5d3cf7f9bf97cdb4bbdf6ff7dd7fdbdfb5dff9dddfdd3fdfdd7fd7cdff9efffddfdb7fdffdfffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7ffffffdfffffffffffffffffffffffffbfffffffffffffffffffffddfffffffef7ff7cfffff5ff5fb7dffff7ffffbdffddfdffffffbffdb7fffbfff7df37db7f7ffffbf7fffbf7dffffff77fbffffffdfffffffffffff7ff7fbf7dbffffffffffffdfffffdbfdf64db9faddf5d3cd7d9b597cd3cbb5f6ff7df7fdbdf75dff9d5dfdd3fdf5d7ed7ed779e5d7517d95dd77f7557f975dbdb77df5d3c77fd77f7dd77b2ddf5f75d3d9b7d7df75f3ddddd35d7ff779f5db5fffdf7df5dfff77df5fbdffdfc7d3ffff577bf5db7fffdfd975dfdbfff64fb9fa5d75d3cf7f9bf97cdbcbbdf6ff7df7fdbfffddff9dddfdd3ddfdd7fd7efff9efffcdfdb7edffdffff5bbfffffffffffffffdffdffffffffff3ffffbfff7dfb7dbffeffffbfffffbfffffffff67fbffdfffdfffffffffffff7ff7fbf7fbfffff6ffffbfff7ffffb7008024000a00000200020000000000008000200000000220020020200200228008120060000200000020020000040000000000004 1308 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL112 : gridL112.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH112 : Grid := ⟨10, 1615, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 319, 374, 429, 451, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529]), [(3, [0, 320]), (10, [0, 33, 99, 297, 429, 495, 627, 792, 891, 1122, 1287]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122]), (8, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 625, 715, 1115]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699])], subDigits 0x400809908004880d08c24080850a2180a2051b80c31288a8c2e9a09102119081010298019120f941e981f982da91d9a50955a8d769ea915faff54886b7fbed5b5d1de769feaae7abbf5fbcf7db9bdf7fcddbbdffb5cdfdb9ecf29cd7bbebd77ffdb9effffdfdf3dff7def5ffebffedffbdbff7dffef9efbffd7dffdbffdefbffcefe7fffbfff7fffeff9f7ffffffffefefffffffefefffffffffffffdfffffffffffffffffdfffbfffffffffffffffffbbffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 12932 0x80000000000000000080000000000000000800200000000000000000000000022090000020400201802008000002a80600080020000402002a928aa0280208000004880840000000004824402000828801884a418841e03248040298404897639ce429940a4a10c088622b2528078222a1a22202108c804bdca635b17b5bf49549edfcdebdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH112 : gridH112.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R112
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need112 : Fin 14 → ℕ := ![1001, 11, 891, 1, 5120, 27, 1, 7, 27, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base112 : Fin 14 → ℕ := ![1001, 9504, 28512, 1, 138240, 864, 1, 7, 864, 4320, 1, 28512, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels112 : Panels := ⟨1, 864, 1395360, [], subDigits 0x8 16888 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1617, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633]), (0x800000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1618, 1619, 1620, 1622, 1624, 1625, 1627, 1628, 1629, 1630, 1632, 1634]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1618, 1619, 1621, 1622, 1624, 1625, 1626, 1627, 1628, 1630, 1631, 1633, 1634]), (0x8004000200000200020000000000008000200000000220020020200000228008100060000200000020000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1619, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1631, 1632, 1633]), (0xdf64db1f25d35d34d7d9b597cd34bb5f6fb7dd7ddbdf35dbd955dbdd35df5976d7cd779e5d3417d95c977d75575935dbdb77df5d3c77dd75f7dd77b2dd35f7593d935d35d35f2dddd935d7fb779f5db5f67db7dd5dfdf77df5fbdffdf47d37bf5537bf5d25f7f9fd975d7db7, [1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629]), (0x808004000800000000000000000040000200000004208004000800040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1618, 1619, 1620, 1621, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1633]), (0x4000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800200000000208000000008000, [1617, 1618, 1619, 1620, 1622, 1624, 1625, 1626, 1628, 1629, 1631, 1632, 1634, 1635]), (0x800000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1618, 1619, 1621, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1633, 1634]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1618, 1622, 1624, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1618, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634]), (0x8000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1619, 1620, 1621, 1622, 1623, 1625, 1626, 1629, 1630, 1631, 1632, 1635]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1619, 1620, 1621, 1622, 1623, 1626, 1627, 1629, 1631, 1632, 1633, 1635]), (0x200000000000000020000a00008000800000000000008000000800000000800100008800a288c00220088080a0028204248020a2818800080822080d200208a2c26482020820422222c228008040a24a00020820a20008820a04200203824000080840a24800020060a20000, [1617, 1619, 1620, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1632, 1634]), (0x8000000000000000000000, [1617, 1619, 1620, 1622, 1623, 1625, 1626, 1627, 1628, 1629, 1631, 1632, 1634, 1635]), (0x200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1619, 1621, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1633]), (0x200000000000000000000000000000000000000000000000000000000008000200000a00000820000800000200020000000040020800000000008000808000000800000820000000000000000000000000000000000000020000000000000200000200, [1617, 1620, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1632, 1633, 1634]), (0x8000000000000000001000000000000000000001000002000000000000000000000000000000009000040000000008, [1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1618, 1620, 1621, 1622, 1623, 1624, 1626, 1627, 1628, 1630, 1632, 1633]), (0x4000000008000800000000040000000000000008004000000200000000000008000000004000000000000000000000, [1618, 1620, 1621, 1622, 1624, 1625, 1628, 1629, 1630, 1631, 1634, 1635]), (0x100000100000000a04000000000000000200200000000000000040000204024000000000000040000000000800000000000000000000000000040800000000000000000000000, [1618, 1620, 1621, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1633, 1635]), (0x8000000, [1619, 1620, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1632, 1634]), (0x1b00605020a2c10804406832434420100800802400000004220002c020000020000001000020240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1619, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1631, 1633]), (0x8000000000000000000000000040, [1620, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1632, 1633, 1634, 1635]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1621, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1633, 1635])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs112 :
    Inputs 5443200000 840 196 1620000 1120327 0 1 need112 base112 gridL112 gridH112 panels112 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows112 : panels112.ok gridL112.out gridH112.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected112 : Needed14_112 :=
  bands doneL112 doneH112 inputs112 rows112
    (xs := needed14_112) (by decide +kernel)

end SunCheck14
end

-- Raster14R113
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL113 : Grid := ⟨13, 1406, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 269, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 447, 449, 485, 511, 524, 566, 575, 599, 629, 639, 674, 719, 799]), [(13, [0, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (6, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 518, 553, 560, 623, 665, 889, 938, 1001, 1043, 1113, 1253]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 20, 24, 34, 39, 47, 69, 74, 79, 104, 143, 149, 159, 188, 199, 223, 242, 314, 319, 359, 447, 511, 559, 566, 599, 629, 639, 647, 671, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1214, 1279]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 89, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 174, 179, 188, 191, 199, 215, 224, 239, 255, 269, 287, 299, 319, 349, 359, 383, 399, 404, 431, 447, 449, 524, 539, 575, 599, 671, 767, 809, 944, 1295])], subDigits 0x200100000001000000020000000020000000000000000000200000000000000000000000000808000000000000000000000000000000800000000000000000000000000000008000000208100008000000809201820000100008200100800020a20021000008000209028828000060800840000000200008100008001000821009020020200100000008000000020008001800808200000000800000000820000001020008000800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000020000001000800000000000000100000000008000800000001000000000000800000000000000000000800000000000000000000000000000000000000000001000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff7ffffffdf7effff7ffffff7f6dfe7dffffeffff7dffeff7fffdf5dffdefffff7fffdf6fd77d7ffff9f7ff7bfffffffdffff7effff7ffefff7deff6fdffdfdffefffffff7fffffffdfff7ffe7ff7f7dffffffff7ffffffff7dffffffefdfff7fff7ffffffffffffdffffffefff7ffffffffffffffeffffffffff7fff7fffffffeffffffffffff7ffffffffffffffffffff7ffdffefffffffefffffffdffffffffdffffffffffffeffffffdffffffffff7fffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffefffffffdffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff8 6956 0xffffffffffdffffffefff7ffffffffffffffeffffffffff7fff7fffffffeffffff7fffff7ffffffffffffffffffff7ffdffefffffffefffffffdffffffffdffffffffffffeffffffdffffffffff7fffffffffffffff7f7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL113 : gridL113.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH113 : Grid := ⟨10, 1615, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 319, 374, 429, 451, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529, 1573]), [(3, [0, 320]), (10, [0, 33, 99, 297, 429, 495, 627, 792, 891, 1122, 1287]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122]), (8, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 625, 715, 1115]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699])], subDigits 0x848a8080400809908004880d08c24080850a2180a2051b80c31288a8c2e9a09102119081010298019120f941e981f982da91d9a50955a8d769ea915faff54886b7fbed5b5d1de769feaae7abbf5fbcf7db9bdf7fcddbbdffb5cdfdb9ecf29cd7bbebd77ffdb9effffdfdf3dff7def5ffebffedffbdbff7dffef9efbffd7dffdbffdefbffcefe7fffbfff7fffeff9f7ffffffffefefffffffefefffffffffffffdfffffffffffffffffdfffbfffffffffffffffffbbffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 12932 0x80000000000000000080000000000000000800200000000000000000000000022090000020400201802008000002a80600080020000402002a928aa0280208000004880840000000004824402000828801884a418841e03248040298404897639ce429940a4a10c088622b2528078222a1a22202108c804bdca635b17b5bf49549edfcdebdbfff54fb580c36a913ff43bff0fd6b93de54bb092bd6f9acd67bdd5bed64384ab5ceff5edfd7fdfe7fff80000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH113 : gridH113.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R113
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need113 : Fin 14 → ℕ := ![143, 11, 891, 1, 5120, 27, 7, 1, 27, 5, 1, 891, 11264, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base113 : Fin 14 → ℕ := ![143, 9504, 28512, 1, 138240, 864, 7, 1, 864, 4320, 1, 28512, 11264, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels113 : Panels := ⟨1, 864, 1395360, [], subDigits 0x1 16928 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x800000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1630, 1631, 1632, 1633]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1627, 1631, 1632, 1633]), (0x20000001000800000000000000100000000008000800000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1628, 1630, 1631, 1632]), (0x1000000000000000008000000000000000000000000000000000000000000000000000000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1630, 1631, 1632, 1633]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1631, 1632, 1633, 1634]), (0x800000000000000000000000000000000000000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1626, 1631, 1632, 1633, 1634]), (0x200100000001000000020000000020000000000000000000000000000000000000000000000008000000000000000000000000000000800000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1624, 1625, 1626, 1628, 1631, 1632, 1634]), (0xffffffffffdffffffeff77fffffdf7effff7efffff7f6df67df7ffeffff6dffeff7fffdf5dffdefffff7fffdf6fd77d7dffe9f7ff7beffffffddfff7efffd7ffefff7deff6fdffdfdffefffffff7fffffffdfff7ffe7f77f7dffffffff7ffffffff7dffffffe7dfff7fff7ff, [1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1631, 1632]), (0x8000000208100008000000809201820000100008200100000020220021000008000209028028000060800840000000200008100008001000821008020020000100000000000000020008001000808200000000800000000820000001020008000800, [1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1631, 1632, 1633])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs113 :
    Inputs 5443200000 840 316 1620000 1131475 0 1 need113 base113 gridL113 gridH113 panels113 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows113 : panels113.ok gridL113.out gridH113.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected113 : Needed14_113 :=
  bands doneL113 doneH113 inputs113 rows113
    (xs := needed14_113) (by decide +kernel)

end SunCheck14
end

-- Raster14R114
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL114 : Grid := ⟨10, 1430, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 511, 524, 575, 599, 639, 674, 799, 809, 899, 944, 1079]), [(0, [0, 1001]), (7, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 308, 343, 371, 497, 518, 560, 938, 1043, 1113, 1127]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 55, 63, 69, 71, 74, 79, 80, 83, 99, 111, 139, 159, 174, 199, 223, 224, 255, 319, 399, 419, 447, 599, 639, 799, 895, 1119, 1133, 1199, 1279, 1399]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 95, 104, 107, 111, 119, 125, 134, 139, 143, 159, 161, 167, 179, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 485, 511, 559, 566, 639, 647, 719, 767, 809, 839, 863, 944, 959, 971, 1007, 1079, 1119, 1133, 1259, 1279, 1343])], addDigits 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100004000000000000000000000000000000000000000000000000000520500000010410400000000104000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000100000000000000000000000000000010000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004000004004020004000adfaebfedfefbef956aaaaffeeb046a2000110002a86404006000804002080000020008000106004080020000000010000000000080004000000000000004000000080000800004044024000400000020000000120006022400006000030c048ac68e02401e9aaaec6662fff0000100120000000000000000101000000000001000004000000000000000000000040000000000040000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000001000000040000000000000000000000000000000040000000000000000000000000000000000000000040000000000000080000000000000000004001000000000000000000000000000000000000000000000000000000000000040020000000000000000004000000000000000004040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a9555500000ab95dfefeeffed579bbbbf9fff7fbffdf7fffffdfbf7fffef9ffbb7ffdfbffffffefffffffffffffffbffffffffffffffffffffff7ffff7ffffdbffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbfbffffffffffff7ffffbfbbfdbfffbfffbffcffffbffedfff9fddbffff9ffffcf3fb743971bdbfe12551119999 1740 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL114 : gridL114.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH114 : Grid := ⟨10, 1695, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(7, [0, 64, 128, 192, 256, 448, 640]), (6, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (1, [0, 25, 50, 75, 125, 150, 175, 200, 275, 325, 375, 425, 500, 575, 675, 875, 1025, 1175, 1375, 1550]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559])], subDigits 0x1f77fbfbfffffbedf7ffbebedb6ffe5ffffefffffbdfffb7dbedf67b5fffff6db6dff7fe7ffdfeafefffff7dfffff5ffffffffdffdffdbfffeefffbfeffeffffedffffefdfffefffff7db6ffbffbfffffbdffffffffff7ffffffddfff7ef6fdfffffffffeffeffffffffffffff7ffeebffffffffffff6fffffffffffffffd7ffffffffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 12872 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000100000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000800000000000000000000020000000000000000000000000000000000000000000000000000020000000000000800000000000000000000100000000000000000004000000800000000000000000000000000100000000000000000420000020000000000000800000410020100100000900800000004000000020004002104800100c000400200004000200200200000000244040001000040000000000040809001200040040040200000000201040201000000000000001040000001200000040000200000000000040000240000000000200008005000028248311140040008200000000008240048004044208000200000040001a0084a044240040042008048a4080080c808004060068020340040000a0004480544122004800124000900900080901b4700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH114 : gridH114.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R114
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need114 : Fin 14 → ℕ := ![1001, 11264, 891, 25, 1, 27, 1, 7, 675, 1024, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base114 : Fin 14 → ℕ := ![1001, 11264, 28512, 21600, 1, 864, 1, 7, 21600, 27648, 1, 28512, 9504, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels114 : Panels := ⟨1, 864, 2928960, [], subDigits 0x8 18044 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x2a9555500000ab95dfefeeffed579bbbbf9fff7fbffdf7fffffdfbf7fffef9ffbb7ffdfbffffffefffffffffff7fffbffffffffffffbfbfffffff7ffff7ffff9bbbfdbfffbfffbffcffffbffedfff9fddbffff9ffffcf3fb743971bdbfe12551119999000, [3392, 3393, 3394]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3396, 3397]), (0x4000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3397, 3398]), (0x2000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3397, 3399]), (0x10000000000000000000000000000000000100000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3398, 3399]), (0x10000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3399, 3401]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3399, 3404]), (0xadfaebfedfefbef956aaaaffeeb046a2000110002a864040060008040020800000200080001060040800200000000100000000000000040000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3400]), (0x520500000010410400000000104000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3402]), (0x100000000000000000000000, [3393, 3394, 3397, 3402]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3393, 3394, 3398, 3399]), (0x100000000000000000000000000000000000000000000000000000000, [3393, 3394, 3398, 3403]), (0x400000000000000000000000000000000000000000000000000000000000, [3393, 3394, 3398, 3404]), (0x80000000000000000004000000000000000004044024000400000020000000120006022400006000030c048ac28e02401e9aaaec6662fff, [3393, 3394, 3400]), (0x4000004004020004000, [3393, 3394, 3401]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [3393, 3398, 3400]), (0x4000000000000000000000, [3393, 3400, 3401]), (0x4000000000000000000000000000000000000000000000000000, [3393, 3403, 3405])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs114 :
    Inputs 5443200000 840 7 1620000 1033264 0 2 need114 base114 gridL114 gridH114 panels114 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows114 : panels114.ok gridL114.out gridH114.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected114 : Needed14_114 :=
  bands doneL114 doneH114 inputs114 rows114
    (xs := needed14_114) (by decide +kernel)

end SunCheck14
end

-- Raster14R115
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL115 : Grid := ⟨10, 1360, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 479, 503, 524, 539, 559, 566, 575, 629, 639, 647, 674, 719, 799, 839]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 4, 5, 6, 17, 27, 223, 255, 349, 383, 539, 566, 674, 699, 799, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 80, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 149, 159, 161, 174, 188, 209, 224, 251, 299, 314, 323, 335, 349, 377, 404, 447, 503, 566, 599, 639, 674, 719, 755, 799, 863, 1133, 1199]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 99, 104, 111, 119, 125, 127, 134, 159, 161, 167, 174, 179, 188, 199, 209, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 447, 479, 524, 539, 599, 639, 647, 674, 699, 719, 755, 767, 863, 895, 1049, 1199, 1349])], subDigits 0x9ffffdfffffffffffbff820000000000000000000db36dbeff7dffdfff7ffffff7dffdffdffffffffdffdffffddf7ffffffffffffdf7dfffffffffffdfffffffffffffffffffffffffefffdffdffdffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffdffffffffffffffffffffffffffffdffffdffffffffff7dffdfff7ffffff7dffdffdffffffffdffdffffdfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffff7fffffffffff8 11948 0x9ffffdfffffffffffbff820000000000000000000db36dbeff7dffdfff7ffffff7dffdffdffffffffdffdffffddf7ffffffffffffdf7dfffffffffffdfffffffffffffffffffffffffefffdffdffdffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffdffffffffffffffffffffffffffffdffffdffffffffff7dffdfff7ffffff7dffdffdffffffffdffdffffdfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffdfffffffffff7fffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL115 : gridL115.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH115 : Grid := ⟨11, 1469, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(7, [0, 320, 960]), (11, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122]), (2, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1085, 1225]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799, 1119]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799, 1119])], addDigits 0x80421012220449003b769010b006590ec1578299b1460116c2d21a0441a50437e2d1d1b181296558160dccb0b7e83112d97c64b1af3f3af6c7b875da9765d99527b5a617ea5a58311d0d9fb6ebf43ed9d6aecf6d4dafec9ed792d3077866d6cdfd07ef93d6878bdb79d9fb7cf79676fcbd5fff7ffb31ed1fb675db13d7fbeb3cefeb6da5dbedfb5bfb7e7d77e165aff6d87ffcfbaf7bea8ffbef35f6fffa7bc25befff7f6ebeffdfbfb7dffbabfdfdefef97fdfffef7fefbfd4fbff7befff7fffbfd7fffdfaffffffefffffffffffffff5ffecfffddfffffffbffbfefffffbff7ffbffdfffeffef7ffeffffefffffffffefffdfffffffeeffffffdffff7fffffffffffffffffffffdfdfffdfffffffffeffffffffbfffffffffebfffb7ffffffbfffeedfffff9fffffffffff7fffe7ffffffffbfff7fffffffff7dfbff7fffff7fffffffffffffffffbffffffffffffffffffdfffdffffffffffffffffffffffbffffffffffffffffffffffffffeffffffffffffffbffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffeefbfffffffffffbfffffffffffffbffbfffffffffffffefffffffffffffffbfbfefffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffeffffffffffffffffffffeffbffffffffffffffffffffffffffefff7fffbffff7ffffffffffffffffffffffffffffffefffffffffffffffffffffffffdffffffffffffffefffffffffffffffffbffffbffffbfffffffffffefbfffffffffffffffffffff7ffffffffbffefffef6bfffffeffffffffffff7fffffffffffffffffefe7ffffffefffffffffffffffffffffffffdfeffff7fedfffffbfdfffffdffffffffffffffffffffffffff6fffff7fffbffffffffffffffffffffff9fffffff7fedf7ffffffdfff7fffffebffff7ffffdffefffeffffeeefffeffffffff7ffeffdfffbeffffffffffedffebfbf7fffffeffffffefffffffffefff9eefdfffffcbffffffdedffffffffff7ffff7fefffefebffffdf7ffffbcfffffdfefffffbfffffffdfffefffeaeffeefafefdefdffeffdffffffbf6efeffffbbefdffffdeeffffffefff7effbfdfbefdff7fffbffffffffe5feefbffbfeffefeffcfffdef7ffffffefdff7bffbefffefeffeffbdbfbffffffffbbfbfeedffddfefbffedfefffffd6ffeeffff7a76fffeefffbda7fbfedefeffafebeeffffffead7ccefed1b7fbaefa9fb4f5faffeeff678afffbffed6cfaf9bbe75affbbe7e3ebcefedd7bfa9efaabffea72be85fbee57fdcedfde9bf6fcad1cbeddadfdececb2fdafebefefccefffb98debe9fe7e5bfdbdfbfa4dd7fffecbdef5fbebfaf4bb3fbefedfaaa4daeafeed77ffcbefdaf379776fbdbfdadbd49b5fe9fb9bea6ab8deec8aa86eeaf5cee3ee3e9ea0328eba9261aa09062cbddaecc790956d2ae228ece929c212502fcb63398f997f22987deb2ad8d189eb01d8ec9f80b0daf4bb0c8c778e11a1ca4598a6b91e4b6ae9a1eb2238c9bb0aab438538004aa49ebac4ce1f1002c0b28304840c82a851200893a721c198202c00204aa 2204 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH115 : gridH115.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R115
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need115 : Fin 14 → ℕ := ![143, 11264, 891, 1, 35, 27, 1, 1, 27, 5120, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base115 : Fin 14 → ℕ := ![143, 11264, 28512, 1, 30240, 864, 1, 1, 864, 138240, 1, 6237, 9504, 123552]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels115 : Panels := ⟨1, 864, 2538432, [], subDigits 0x4 18412 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000800000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2938, 2939, 2940, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2952]), (0x20020020000000000000000008000000000000000000000000000000000000020000200000000000000000000000000002000020000000000820020008000000820020020000000020020000200000000000000000800000000000000000000000000000000000000000000, [2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951]), (0xfdffdffdffffdfffffffffff7f7fffffffff7fffffffffffffffffffffffffff400000000000000004007dffffffffffffdffffdf24c924100000000000000000000000000000000000000000020800000000000020020000000000020000000000000000000000000100020, [2939, 2940, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952]), (0x9ffffdfffffffffffbff820000000000000000000db36dbeff7dffdfff7ffffff7dffdffdffffffffdffdffffddf7ffffffffffffdf7dfffffffffffdfffffffffffffffffffffffffefffdf, [2939, 2940, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs115 :
    Inputs 5443200000 840 31 1620000 3233497 0 2 need115 base115 gridL115 gridH115 panels115 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows115 : panels115.ok gridL115.out gridH115.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected115 : Needed14_115 :=
  bands doneL115 doneH115 inputs115 rows115
    (xs := needed14_115) (by decide +kernel)

end SunCheck14
end

-- Raster14R116
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL116 : Grid := ⟨10, 1501, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 104, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 479, 485, 503, 511, 524, 539, 559, 575, 599, 629, 639, 647, 755, 799, 863, 895, 899, 959, 1049, 1079, 1199]), [(0, [0, 1001]), (1, [0, 275, 550, 825, 1375]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 20, 24, 26, 27, 29, 34, 39, 41, 47, 63, 69, 79, 80, 104, 111, 127, 159, 167, 174, 188, 314, 349, 377, 399, 566, 575, 647, 671, 674, 767, 799, 839, 863, 895, 944, 971, 1007, 1151, 1199]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 26, 34, 35, 39, 41, 44, 53, 63, 69, 79, 80, 95, 104, 107, 111, 127, 134, 139, 143, 161, 179, 188, 191, 209, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 431, 447, 485, 503, 539, 566, 575, 639, 719, 767]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 23, 26, 27, 31, 34, 39, 41, 44, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 215, 223, 239, 242, 251, 255, 269, 279, 287, 319, 323, 335, 359, 377, 383, 419, 431, 447, 485, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151])], subDigits 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 10008 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffff79c7c718000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000863838e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL116 : gridL116.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH116 : Grid := ⟨11, 1576, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 913, 979, 1089, 1144, 1375]), [(5, [0, 112, 224, 784, 1344]), (11, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (4, [0, 25, 50, 75, 125, 150, 175, 275, 325, 500, 575, 675, 1025]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799, 1119, 1399])], subDigits 0x420808a2020855c24c23108c158463108c4210421098872160181c02711871c4d6a178e472ce0a21811d37627080a047d547f144e3ceb75dd777def3fed5753d53ffff36199e57afeff76dc6b57cf7f78f6fadfbdddfe37a677ffce3f7bf738fd7e55fffdfbff5efdfffbffbe9fd7fdfeffffff7fffffffdfeff7fff7ff6f7ffdfffdfffffffffdfdffffffffffffffffff7fd7ffedffffffffffff7fffffffffffffffffffffdfffffeffffffffffffffffffffffffffdffbfffffffffffffffffffefbfffffffffffffffbffffbffffffbfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 14336 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000001008000000000000000000000000000000000000000000000100000000000004000040100002000000001000004000000000000000010004000000000000000000000001000010000008004004000000000010000800100400000004010140008000240004000004000000100000100080000000001000000490004108000000040840108000000011040540000400800000001120c0100010000000408000401410000410405000000000100004410000020400000020800c500001040120002100211400042100041005000011000a20090a5010014010410404411000000050144210000810029020410008002141001464008a40c91601010010c200900814020408510c14511008000121001100a00543444c00044f5a94a0084522104c24985040868109401500157054d5118010484c81ccad1146550002000804818944d467085042090001480014844309002452212280413c61c15c108522001208690550014e300404680211a78042040411c4565ee5020601190458104c45150380013630efbc18564d00e5544061380d1e563505fd01076528da459440e0041441827d275ae55a55d15950c4fc2a4ac7733ddd014640919c59c402e12473c4153d5e4e1c6655490519a50890104d78c1840a7cb75d9075c3c40ce54c6c2190ed72d11315557bec39e9d4c95cd755de6db1d731cdf6594f7f4d7950f6c7f74776d3fdf5e15f75b5cd5bd28eb9757b7db57df45e3cd75e9dcfb55555d5e75b0cd5c75a57167ff555d7d5bced5e566194cb767d559d4573df75e5ee5956d3555b753597bd45a7d96ef777f558dfd77d531fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH116 : gridH116.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R116
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need116 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27, 25, 1792, 27, 1, 1, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base116 : Fin 14 → ℕ := ![1001, 275, 28512, 1, 1, 864, 21600, 48384, 864, 1, 1, 22275, 9504, 123552]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels116 : Panels := ⟨1, 864, 2723328, [], subDigits 0x8 19844 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100000000000000000000000000000000000000000000000000000000000000000000000, [3153, 3154, 3155, 3156, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164]), (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffff79c7c718000000000000000000000, [3153, 3154, 3155, 3157, 3158, 3160, 3161, 3162, 3163, 3164, 3165]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3153, 3154, 3155, 3157, 3158, 3160, 3161, 3162, 3164, 3165, 3168]), (0x863838e7fffffffffffffffffffff, [3154, 3155, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165]), (0x800000000000000000000000000000000000000000000000000000000000000, [3154, 3156, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs116 :
    Inputs 5443200000 840 49 1620000 2502094 0 2 need116 base116 gridL116 gridH116 panels116 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows116 : panels116.ok gridL116.out gridH116.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected116 : Needed14_116 :=
  bands doneL116 doneH116 inputs116 rows116
    (xs := needed14_116) (by decide +kernel)

end SunCheck14
end

-- Raster14R117
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL117 : Grid := ⟨10, 1242, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 299, 314, 323, 335, 349, 359, 377, 383, 399, 404, 447, 479, 524, 539, 559, 566, 575, 599, 629, 639, 674, 839, 899]), [(10, [0, 800]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (7, [0, 1, 5, 6, 7, 8, 14, 18, 19, 25, 26, 30, 33, 38, 46, 48, 52, 58, 62, 68, 78, 94, 126, 148, 160, 173, 198, 254, 278, 322, 798, 1006]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 29, 31, 34, 35, 41, 44, 53, 55, 59, 62, 63, 69, 79, 80, 89, 95, 119, 125, 134, 139, 161, 179, 188, 191, 209, 215, 239, 242, 319, 323, 377, 404, 503, 895]), (9, [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 14, 17, 20, 26, 27, 31, 34, 44, 47, 53, 63, 69, 79, 89, 95, 104, 119, 125, 127, 134, 139, 159, 167, 191, 209, 215, 223, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 447, 479, 485, 503, 511, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 1133, 1151, 1214])], subDigits 0x1 11888 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL117 : gridL117.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH117 : Grid := ⟨12, 1295, (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), [(10, [0, 165, 495, 1155]), (12, [0, 143, 286, 429, 572, 715, 1001]), (0, [0, 55, 110, 165, 275, 385, 440, 605]), (1, [0, 33, 99, 132, 231, 297, 495, 627]), (4, [0, 2, 3, 6, 8, 14, 18, 30, 38, 62, 78, 126, 158, 254, 510, 638]), (7, [0, 2, 3, 6, 8, 14, 18, 30, 38, 62, 78, 126, 158, 254, 510, 638, 1278])], addDigits 0x320700241003927068a49c310550ca10c018650a69a4b20270201c508b772e89c9b39640e895cb38754c2494318430c219438a332ec9eda292f0c61c5181754c659c208714404dc128774265f53c177096194380554eadd89285f4a65183b2712fa9f5bb15446ed9c8b0550a698cb30730661651bb6526a9c4b28460fa988928010ea85d8392f07c8c4bfa6926a1c529b5e6ac5fd299670de0410015d0de1880ba012ca00c328340ce14d091764d659c1104408419c1281300e1dd339250e218c3d25f6cc55d179560ee9dcb286700e014118750e019c388730b49dcb384f0cc19c0307f4c45b4358690c616938b7f2da1f0338714c64d83d0754565dc3587644251c1b8774425fd0d97d4f65bc170774c65793797604a1bc398610c614c358754d65dd1f9670e89d59396f0841dc038714a05f53db776de53c1e87e0fa8d8928374c64f11fb0e2fe1bc38a7465a53c3f05c4ec5d519b7f61c5f5179360be969b392507a9f8bfa542ce13c1f04a08e1b8178660da08c2d8470661ac3d8670dc1fd171470ca1481386604613c3b8020c413c3f87f4fedfd9694c0ee13c3b0670361ec3106f0fc1dc3ba566ca57c3f8760ee96dbb9774fe5f43fa772fe0f93bb766fed7cbe87f0fe1f41d86b0da1dd33947076190368734365553db6f2de1ed1f97d4fecdcb786704611c3b8730769d5bf17f47edfdafb7d27e1ec3f87508e14d399670de0cdbbb7e6fed5d969670f0974ba87d06611c370794beddc9fa7f2081ed1995f07c1f51995c4de45d0f35c6de45035841044178398600669f48f25d63c4b80a0730501b41d87f47651c3b25f6ac55d159540fe1d83d84e0be0c43186b06417c2fa5f22c9f1b397e0761d81f0714725fc3706703e1ec3d85a0da1583983e0ce1c5399754f645c2f8574465983fa7127a1fd2d1774565fd1517f49e57d1297d0721493195d4d657c3d8260d615d3d95c476c94be86b0e414409a3762c57d3bb7f69c57d1b96d05a1fc0b85e4f64543fa176cc5713f91f0fe9b8928290ee1141b25760e57d0b1774185941b87b4da5552f9174d65f5379544fcc78bf84a0fa1e43da692de0dc3087a0bc99c9f06b0941c81487f05602c278514865f9361174865f81785e0621c01f8780e49d49784f09c1dc3fa6520e138118740c616c198534ae5941785b4e65d8368170e61f03b8300e61dd1791509a1781d2662881641e8770261c41986a03c9dd9395c46c518168400e20743d8530c21e9359070be8b0a28060d21e0148410060cc218690141bc25070444510108290c6120158100560081180a094 5760 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH117 : gridH117.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R117
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need117 : Fin 14 → ℕ := ![143, 275, 891, 1, 1, 189, 6400, 1, 27, 1, 1, 22275, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base117 : Fin 14 → ℕ := ![143, 51975, 31185, 1, 1, 1890, 6400, 2, 1890, 1, 40, 155925, 10395, 135135]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels117 : Panels := ⟨1, 945, 1236457, [], subDigits 0x4 14544 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1309, 1310, 1311, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs117 :
    Inputs 5443200000 840 394 1620000 3761733 0 1 need117 base117 gridL117 gridH117 panels117 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows117 : panels117.ok gridL117.out gridH117.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected117 : Needed14_117 :=
  bands doneL117 doneH117 inputs117 rows117
    (xs := needed14_117) (by decide +kernel)

end SunCheck14
end

-- Raster14R118
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL118 : Grid := ⟨10, 1269, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 167, 174, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 404, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 971, 1079, 1199]), [(0, [0, 1001]), (2, [0, 891]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 29, 31, 34, 35, 39, 44, 55, 59, 63, 69, 79, 80, 95, 104, 107, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 223, 239, 242, 255, 279, 287, 314, 319, 323, 335, 383, 404, 419, 431, 447, 479, 485, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1133]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 20, 24, 31, 34, 35, 44, 49, 55, 63, 79, 80, 83, 95, 104, 107, 119, 125, 127, 134, 139, 149, 159, 174, 188, 191, 199, 215, 223, 224, 242, 251, 255, 269, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 404, 431, 447, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 647, 671, 674, 699, 719, 755, 767, 799, 863, 895, 959, 971, 1007, 1133, 1151, 1199, 1214, 1259]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 63, 69, 71, 79, 80, 83, 95, 104, 107, 111, 119, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 279, 314, 319, 323, 335, 377, 383, 404, 419, 431, 447, 485, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1079, 1119, 1133, 1151, 1214, 1259])], addDigits 0xc73dfffffffffe0c0000ffbfffa3ff7dfffffdf7fffff7fff001000000008000000000000000001200000008000000000000000000000080000000000000000200040008000000000000000000000000008000008200000000000004000200000000001200000040008001000000000001000000000000000000000000000000000000000000000000000000000008000fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff001000000008000000200000000001000040008000000200000000001000080000000000000000200000008000000000000000000000040008001008000000000000004000200000000001000000000008001200000000001000000000000000000000000000000000000000000000200000208000008000ffeffffffff7fffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffffdfffffff7ffffffffffffffffffffffffffffffff7dfffffffffffffffffdffffffffffedffffffbfff7ffeffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbffffffffffdffffffffffeffff7ffffffffffffffffdfffbfff7ffffffffffffffffffffffbfff7ffeff7dfffffffffffffbfffdffffffffffedffffffffff7ffedffffffffffefffffffffffffffdffffffbfffffffffffffffffffffffffffffbffffff7fffffeffffffff7fffffffffffffffffedfffbfff7fffffedffffffffffefffffffffffffffffeffffffffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffbffffffffffffefbffffff7fffffffffffffffffeffffffff6fffffefffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffff7fffdf7ffffffffffffffffffffffffffffffffefffffffffffeffffffff7ffffffffffffdffff3ac20000400001f3ffff0040005c008200000248000008000ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffdffffffffffffffffffffffffffffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0010400000080000000000000000012c07ddfffffffffffffffffffffffff7ffffffffffffffffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffefffffffffff7ffffffffffffffeffffffffffffff3ac20000400001f3ffff0040005c00800000004000000000000000000000000000000000000000000000000000000000000000000000008000000000000000020004000800000000000000000000000000000000820000000000000400020000000000120000004000800100000000000100000000000000020000004000000000000000000000000000004000000800000104000000800000020000000000120004000900000120000000000100000000000000000100000000000000000000000100000000004000800120800000000000000000000000000000000100004000000120000000800000000000020000c73dfffffffffe0c0000ffbfffa3ff7dfffffdf7fffff7ffffffffffffffffffffffffffffffffff3f822 816 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL118 : gridL118.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH118 : Grid := ⟨12, 1407, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 517, 583, 605, 649, 682, 759, 781, 869, 880, 913, 979, 1144, 1177, 1221, 1309, 1375]), [(5, [0, 40, 120, 160, 400, 520, 1240]), (12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100]), (4, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 306, 351, 495, 621, 711, 999]), (7, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 306, 351, 495, 621, 711, 999]), (6, [0, 7, 14, 21, 28, 35, 56, 63, 77, 98, 119, 133, 182, 203, 245, 308, 371, 413, 623, 749, 938, 1253])], addDigits 0x418fd6f8675d926ea73868cee754ff369fe757bf047365beba4fdc7fb4cc9e29b7e955c7cf3e8ec7f77ddb7db6db64bf3f7b5fda6dd7dfed35dfe676cf7f75dffdb4da21b7bb5dbfba6ff79f7df6be7cb3cfad75d5cff7cfcf2ef9fdfd1f6deffeddfff77febfb9ff7d7797fdbfffeff4deedf7bdffffdb7fffde7f77dffffdd3cfbf9bdff7f3fffede7cb7dfffffdbfefe7fdffef3ffe1ff7fffff7fb7dffdffffffffffcffeffffbfffff3fffffeffffdfddbfffffffdf5f7ffbffffdffff5ffffefff7fff7fedffdfff8feffffffffff7fffddfdfffdfffffbffbfffffffffbff7dfffffdffff7fbeffffdefffdf7d7ffffffffffdf7ff7ddffffdffdffffffffff7ffffffffffffdf7dffffffffff7fdfffffff7ffff7ffffffffffffff6fffdffdf7fffffffffdfffffffffbffbffffffffff5fffffffffffffffffdfffffffffffffffffffffffffebffff7fffdfefffffffffff7ff7ff7fffff7fbfffffffffffffffffffff7fffff7fffdffffffffffffff7ffffffffff7dffff7fffffffffffffffffffffffffffffffffffefffff7fffffffffdf7ffffffff7fffffffffffffffffffffdf7dfffffffffffffffffffff7fffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffdffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffffdfffffffffffffffffefffffdffffffd7ffffffffffffff7fffffffffffffffffffffdfffffffffffffffffdffffffffffffffffffffffffffffffffffffffff7fffdfffffefffffffeffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfdffffffffef7fffff7ffbfffdfffffdffff7fbfffefffffbfffffffffffeffffffffffffdfffffffffffffffff7ff7ffffdfffffffffdf7df7ffffffffbfffffff77fffffff7fffffffffffffffffffff7fffff4fffff7fffff7fffffff7fffffdfdffdffff7ffffffffffffffdffffff7bffffbefff7ffffeefffeffffbffeffffffff6ffffdfffffffddfffffffffffdbffffffef7f7befffffffffffdbffffffffffbf6fffdcffffffff7ffff7adff7f3ffde7dfffff9fdf7fff6ff57ffffefaf7bffbfffffdeff5dfffffd7fd7afdffffbffffefbe7b6ffeffffbdf2ffefffbfdffef7ff5ffffffffffdff7f7ffffff77dffbdfffefefffff7dffd5ffffdfffbfe5ff7fddebfebcfbffdeffffaf597fffff5feeff795affbdf3db1c34ffffbedf6fde59f7ffde79b5ff7ff737fcffff9f3adffef5fbe77c5f65f1ff7fdfff77ff9f3dfdff3cdffffcd0fddf9bfffe777bdd9f9ff3bfdcb9bfdbf7b3f93cf166ee7dff951bb7e7de4d77d6fc79e795f2f26f7f4dafaa14727c7ddedd6fedf1df7d5775ddfde7f37da9a6d9f1bbfa75f7cf5ffe6ffbf3b7edffdbefb9f87fff36cfffbefdf2d65f0d5f76e9cfdbce35ed7ed3c7cf9fc7c63e7877de75f79d3ca17f8bfde9c73f7547af33af8f3cf1d7971d36cf34d34bbc7f7587d841478e6c96ae083164fc6e08dc32d58584c835ae4ad7e9204ccaa66833db5598526ec6e1034cd574f25928441f8301db29a2a7091e0a267241c8dc78505c5b024 2872 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH118 : gridH118.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R118
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need118 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27, 6400, 7, 27, 1, 1, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base118 : Fin 14 → ℕ := ![1001, 52800, 891, 1, 1, 8640, 19200, 6720, 8640, 1, 1, 22275, 10560, 137280]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels118 : Panels := ⟨1, 960, 1350720, [], subDigits 0x8 16840 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1407, 1408, 1410, 1411, 1415, 1418]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1407, 1408, 1410, 1411, 1415, 1418, 1419]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1407, 1408, 1410, 1415, 1417, 1419]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1407, 1408, 1411, 1413, 1416, 1417, 1418]), (0x8000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1409, 1410, 1411, 1412, 1419]), (0x200000040000000000000000000000000000040000000000, [1408, 1409, 1410, 1411, 1413, 1418]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1409, 1410, 1415, 1418, 1419]), (0x1000001000000000000000000000000000001000000000000000000000001000000000000000000200000000000000000000000000000000001000000000000000000008000000000000200000000000000000000000000000000000000000000000000000, [1408, 1410, 1411, 1412, 1415, 1418]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1410, 1411, 1416, 1417, 1418, 1419]), (0x1000000000000000000000000001000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1410, 1412, 1415, 1418, 1419]), (0x40000000000200000000001000000000000000000000000000000000000000000000000000040000001000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1410, 1413, 1416, 1417, 1418]), (0xc53dffffbffffe0c0000ffbfffa3ff7dfffffdb7fffff7fff, [1408, 1411, 1415, 1416, 1418, 1420]), (0x200000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1409, 1410, 1411, 1412, 1414, 1419]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1409, 1410, 1411, 1413, 1414, 1418]), (0x200000008000000000000000000000000000000000000000000000000000200000000001000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000, [1409, 1411, 1412, 1413, 1414, 1417, 1418]), (0x80000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000008000, [1409, 1411, 1413, 1414, 1417, 1418]), (0xc079dff6fffffedffffffffffeffff7ffffffffffffefffdfffbfff7fffffffffffeffffffffffbfff7ffedf7dfffffffffffffbfffdffffffffffedfeffffbfff7ffedfffffff7ffefffffffffdffff38c20000000001f3ffff0040005c008000000000000000000, [1410, 1411, 1412, 1413, 1414, 1415]), (0xffefbffffff7ffffffdffffffffffed3f822000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000208000000000, [1411, 1412, 1413, 1414, 1415, 1416])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs118 :
    Inputs 5443200000 840 154 1620000 2485553 0 1 need118 base118 gridL118 gridH118 panels118 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows118 : panels118.ok gridL118.out gridH118.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected118 : Needed14_118 :=
  bands doneL118 doneH118 inputs118 rows118
    (xs := needed14_118) (by decide +kernel)

end SunCheck14
end

-- Raster14R119
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL119 : Grid := ⟨10, 1581, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 119, 127, 134, 139, 149, 161, 167, 174, 179, 188, 191, 199, 209, 215, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 511, 524, 559, 566, 575, 639, 674, 719, 755, 767, 799, 839, 895]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1287, 1573]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 39, 49, 127, 134, 139, 149, 159, 174, 223, 255, 269, 279, 399, 447, 511, 639, 699, 799, 895, 1007, 1119, 1133, 1214, 1279, 1295, 1399]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 24, 26, 29, 31, 34, 35, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 134, 139, 149, 159, 161, 167, 188, 199, 239, 269, 279, 287, 319, 335, 349, 359, 383, 404, 431, 447, 524, 559, 629, 639, 671, 755, 767, 799, 1049, 1119, 1151, 1199, 1279]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 26, 31, 34, 35, 41, 44, 47, 55, 62, 71, 80, 83, 89, 95, 104, 107, 111, 125, 127, 134, 143, 161, 167, 188, 191, 215, 223, 242, 251, 255, 287, 314, 335, 359, 377, 383, 404, 431, 447, 479, 485, 503, 511, 539, 559, 566, 629, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343, 1439, 1511, 1535])], subDigits 0xdb6cb0cb6db6c880000000000000010000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffff6c9000000bffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff400107100000137ffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000936ffffffbffef8efffffec80000000000000010000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffff6c9000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff249248249249240000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107100000137ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000936fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff64934f349249377ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000936ffffff400000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 4800 0xfffef8efffffec80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffff6c90000009b6db7db6db6dbfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000107100000137ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000937000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL119 : gridL119.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH119 : Grid := ⟨12, 1402, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 517, 583, 605, 649, 682, 759, 781, 869, 880, 913, 979]), [(6, [0, 40, 120, 160, 400, 520]), (12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (11, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265]), (7, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 306, 351, 495, 621, 711, 999]), (4, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 306, 351, 495, 621, 711, 999, 1251]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 182, 245, 329, 371, 497, 560, 749, 1001, 1127])], addDigits 0x30ba492096013092d87012480632432492406136084c328b4002c26d149a05209b08621963408b5d82135924317861d7cd2c063bfd921a0ca67bc1bed120968f4f345965a0c7ecbfd94586bc6db6fa09349b6b0ff7cd26d6a974bbddf6b749f7b6fb1fdad92ff7da4df6fb4fb7d34db75b4d9efbfda6eb69d7d77dbefb69ffdbedf4df6d2fde7dfcfbc9f77e7df6fbef2efeefffffebb5f77ffffaff2cdfdbfffbfb7fb7cfbffffffdffdfffbff7efd6dbfcffffffbf5efffdafffebfb5effffffffde6ffff7ffef7fcbdbfffffaffdbff7fffffefbf7fbff7dfdffefffffddfffefebffbffbfdff7fffffdfffffffedfefbfffffb7fffffeffffeff7fffffbffffff7ffefffffddf6f7ffffbfaffffffffffffbbffffdfffffffeffefffdfffbfefefffffffbefbefbfff7f7efdfff7ffffffffffffffffffffaf9ffffffeff7fbffffffffffffdbffffffeffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffbffffbbfffefffffdfffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffbfffeffffbffffffffffffffffffdfffffffffffffffffffffefffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffffbfffeffffffffffffffdffffffffffffffffffdffffffffffff7ffffffefffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffff7ffffffffbffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffefffffffffffffbfffefffffffffffffbfffefffffffffffffbffffffffffffefffffffffffffffdfffffffffffffdfffffcffffbffffffffffffffffffeffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffbfffefffffffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffefffffffffffffbfffeffffbf7ffffffffff7dbffffffffffffffdffffffffffffffffbfffffffffffffffbffffffffffffffbffffffffffffeffffffffeffefbfffffffdfffffffefbfdfffffffffefffffbfffffff7ff5ffffffffffeffffffffeff7fbffffffffffffefffffffffffffffdfffffffeffefffffffff7fdfffffffffffefffffffbfffffffffffffffffff7df7fffffffefffdffffeff7fffffeffffffffffffffefffffffbf77ffffeffffeffffffffefffebffdefffffffffffffbffffffdfffdfffdfffffffffbffe7fefffdbfffffffffeff7fff7efffffbffb7f5ff9ffbfffdfb7dbeff7ffffffffeffffffefe7fffffdf7ffffdffffffffffffeff757ffdffff7beff7ff1fbefffebfd3effefbb5fe7b6fff5bfdfaf9feffddffb7fbfffefbbffeedd7fdfff7fffbffbebf47dffbecfeff7cffdffeff73f6f7afffdfbf77fbd5f9fcfbf5f7dff6ffd7f6f6ffec5fff6fdffdffb7fbfffef5f7777be6bf7f5ffff947fb67ffdbf717beffc7d7fdf6df79f77fcdfefd7dfedfef3fd26d47fbdfe5f0fbd6deafe6f7fffede7a65ffdf67b7ffffdf7ffed7fb1fd3fdffc7ffb7ffbdf7f77fffffefffdbfde6bef77d5fffb4fee9edfb7f7e976f7e97bdf2f37dbefd4f375f6ff6ffc9eec87f3c3eede6e7edeed5652f9ce9d79179def95f269f4966eb7de4d85fed194f63b3e9e4dae366d6ce4f17c9b79a6777a2bbc2f67dc4d4ed141d4dff8a2b3c945ee6db98fbc2f9bc8d7e351a6de6f37d56b0fb1f549924e673f7fc6c76df4b6cd3717e8394a5bb5d44a34128854cf59c0dcfca71e2d64fadd92df58ae9b9d7632357b5464be586dd7e3630881563697a92403d11b8054809a0fc58361629b20ae57c406a769e43141371069a6827884957fc08e4be74041a5da5f23034944c30130862c051ad1c5806bc49065669e4a54105134821a001 3144 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH119 : gridH119.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R119
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need119 : Fin 14 → ℕ := ![143, 11, 22275, 1, 7, 27, 1, 6400, 27, 1, 1, 6237, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base119 : Fin 14 → ℕ := ![143, 10560, 22275, 1, 6720, 8640, 1, 19200, 8640, 1, 1, 6237, 52800, 137280]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels119 : Panels := ⟨1, 960, 1345920, [], subDigits 0x4 17016 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1405, 1406, 1407, 1408, 1410, 1413, 1415, 1417]), (0x249248249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1405, 1406, 1408, 1409, 1410, 1412, 1413, 1414, 1416]), (0x9b6cb0cb6db6c880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffff6c9000000, [1402, 1405, 1406, 1409, 1410, 1413, 1414, 1416, 1417]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1403, 1404, 1405, 1406, 1407, 1410, 1413, 1414, 1415, 1417]), (0x107100000137ffffffffffffffefffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000936ffffff, [1404, 1405, 1406, 1408, 1409, 1410, 1411, 1413, 1415, 1416]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1404, 1405, 1406, 1408, 1409, 1411, 1412, 1413, 1414, 1416, 1417])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs119 :
    Inputs 5443200000 840 73 1620000 2815585 0 1 need119 base119 gridL119 gridH119 panels119 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows119 : panels119.ok gridL119.out gridH119.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected119 : Needed14_119 :=
  bands doneL119 doneH119 inputs119 rows119
    (xs := needed14_119) (by decide +kernel)

end SunCheck14
end

-- Raster14R120
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL120 : Grid := ⟨11, 1008, (3, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 69, 71, 79, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 179, 188, 191, 199, 209, 223, 251, 255, 269, 279, 314, 319, 335, 359, 377, 399, 419, 447, 479, 511, 524, 539, 559, 575, 629, 639, 671, 674, 699, 719, 799, 839, 895]), [(5, [0, 512]), (11, [0, 143, 286, 429, 715, 858, 1001]), (9, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 341, 374, 385, 429]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979]), (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 188, 191, 199, 209, 223, 242, 251, 255, 279, 314, 319, 335, 377, 399, 449, 485, 524, 539, 599, 647])], addDigits 0x2008 11044 0x8000020000080000200801001002808008004068050100340280c0180100600d00a0300680d01a0300200901a0200200d00a034068080020340280001a0140000000002000000010000040080000000400000002002000010000000080000000400000002000000010000040080080000400000002000000000000000080080200600000002002000000000020000000000200000000000000000000000000080000200000801000000000010000000080000200001002004008010020040080100200400803002004008010020040080100200400801002004008010020040080100200200801002004008010020040080100200000800002004008000020040080000000400c0000200c00901002004008010020000090000200000001002004000010020000080200200590e31e03cc698b21a634c680931c2388598f31e43c4f88e01e63cc790b31063c0588f31603c8698a21e63c4510f23a2308580b31e02cc658f01a23cc700f3386300f98f31e0348e1af017628df90f31a63c8e98d31e036c718f21b62cc790b33c6bc0f92f33e474c698f01e6ecd780b03e6bc0f98f2736ce10f2186b0a692c1584bcb619e3ba5328610d31d2388f90c338434b61fc31e73ac654f29b6b0ee90ca1c774969ae27a53cae58f2b94f2979aeb784fefe1bc37e730ce10f25a6f2a794cab8634a612c21a6b0de10f258470c696c2d8434f61bc25e434ce58d2594f08794c3b943ca7d3cbde4328fdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbfe7fcff9ff3fe7fcff9ffbfe7fcff9ff1fe7fcff1fd3ff7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcffdff3fe7fcff9ff3fc7fcff1ff3fc7fcff5fd3fb7f8ff1fd3fd7fcfe1fe3fb7f6ff1fc3f97f8fe1fc3fc7f0fe1fc3f87f0ff5fd3f97f4ff5fcbfc7f0fe1fdbfe7f0ff5ff3fb7f8fb80218c11c0306608c13ca305e00e31c638420cc128a19661ae118630cf38c71a2b04388c11c6104638e788a31ce39d51a6384718e57cf01c20ac70cf20f338c70ce11c73ce52ce21e40ac104721e338a50aa11c73c4508461e20c4700e0142388700291c838c508f21e43a4702e31c33983146b1c83c21ecf05e41e61c4734e11c831a39c73be41ec7d4e5af2584f35738c7394398719eb3fefc5f49f77c6f387b2ef7de714f39ee3ce79de79775eef3cfb97f7fc3bdffbfe3de7fdfd8f71d67387f35f3fa7dcf69cf3de5d5ff8c76dedf87f9ff7fe7bdffbff3fe7fdff9ff3fe7fcff9f73fe77cff1f73be7f9be11c3d8cf41f17d27a4f4dfb3c3785f89e00c2786d05617c2784709f13f2705f8d411e3f85f48f17c0786f89e1713725f8ff11c25c4f49e17d3784703613527a7d09e01837a5540415a274410301192505d49693c3f24e09e1792744e0bf1342505c0961142e20640c178244420fd1d02185009c06326c7fc279f53f6574fa9dd0b27987314b37e7fcab8a71fc13cfb1ff2927c0fb85314e6ec259353e453cdf8d22ba5947e14b0d469c251bc37e154521fe008710e204338c73c2696437616cd51e72967b4ff9453c877c2e9fe3ae564fc9ff2a2790fe84f2ec61ca69bc3fe16cf11bf0960b8d384f37c4bc061b427c03c171160144f88b80700807c07056342024b611500a6109480b04c09802034068010501090120000000200c0380208020010000100000000008000000200000004210c5318e018400180421046000001000210042008000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL120 : gridL120.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH120 : Grid := ⟨11, 1543, (3, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 287, 383, 511, 575, 767, 1023, 1151]), [(11, [0, 99, 297, 396, 693, 891]), (8, [0, 9, 27, 63, 135, 279, 567, 1143]), (2, [0, 9, 27, 36, 63, 81, 135, 171, 279, 351, 567, 711, 1143, 1431]), (5, [0, 3, 9, 12, 21, 27, 45, 57, 93, 117, 189, 237, 381, 477, 765, 957]), (7, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 511, 639, 1023]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045])], addDigits 0x4136d36d36d94d36d94db4cb4d36db6d36da6cb4db6d36db6d36d36d36db6db6596db6db6db4db4db6db6d96d36db6db6db6d969b6db4db6db6db65b6db6db6d34d96db4db6db6db6d36db6db6db6d96db6d36db6db6db6536db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d96db6db6db6d36db6d96db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db65b6db6db6db6db6db6db4db6d36db6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db6db6db6d36db6db65b6db6db6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db6db4db4db6db6db6db6db6db6db6db6d36db6db6db6db6db6db6d36d36db6db6db6db6db6db6db6db6db6db6db6db6d36db4db6da4db6db65b6db6db6db6514db6db6d36db6d34d36db4db6db4d36db6db6db4db4db6db6d36db6d36db6db6db6d26db6d36536db6936db4db6db6d34db4db61b69b6db6db69b69a6d369b6da69a2db69369b69a6db6d24db61b6534 2192 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH120 : gridH120.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R120
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need120 : Fin 14 → ℕ := ![34749, 77, 11, 243, 5, 1, 81, 256, 7, 1215, 1, 11, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base120 : Fin 14 → ℕ := ![34749, 10395, 11, 8505, 945, 1, 2835, 256, 945, 8505, 1, 11, 93555, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels120 : Panels := ⟨1, 945, 1460151, [], subDigits 0x2 15200 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x40080000000400001002000000010000040000000000400000000000000000000040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1547, 1551, 1553]), (0x400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000400000000000000010040080000000000401000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1547, 1551, 1556]), (0x80000000400000002000000000000000000100000400000000000000010020000080000000400000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1547, 1552, 1554]), (0x200000000000000000000000000000000000000000800000008000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1549, 1550, 1551]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1549, 1551, 1556]), (0x60184100700a00c0080510a0040100200601c0180000821801002104000000030060080100200000002004000000008000060080000000000000000000000000000000000000000000c0180210000000801000000000000000080000000000000000000000000000000000000000000000000000000, [1545, 1546, 1550, 1551, 1553]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1551, 1553, 1556]), (0x20000000100000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1547, 1549, 1552, 1554]), (0x109000000800040104100000400a00000008000000000000004000000001002000000000000000040004000000000000002008000000000000004000000000000000000000000000000004200400000000000100000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1547, 1550, 1551, 1552]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1548, 1549, 1550, 1552]), (0x10000000000020000c00001000000808010000040080020200c00000000000000000000040080000000001000000200800000000000000000200000000000000008031000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1549, 1550, 1551, 1552]), (0x8000000000000000000000000000000000000000008000000200000000000000000000000000000000000000000000000000000, [1545, 1550, 1551, 1552, 1553]), (0x200000000000000000000020000000000200000001002000000000000000000000000400800002000000010020000080100200000001000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1547, 1548, 1551, 1553]), (0x400000004008000000040000000000200001000000000000020040000000200600c010010040080100000400400802004000010010000000080, [1546, 1547, 1548, 1551, 1556]), (0x40000000200000800000004000000000040080000000000001002000008000000000000000200000001002004000010000000000000200400800002000000000000000000000000000800000000000010000000080100200400801002004000010000040000000200400800002000000000000040, [1546, 1547, 1548, 1552, 1554]), (0xc0080100400c01802006008010030060080080000000401002006004010030060080000100400400802002008010030060080180100400000802002000000020000000100000000000000000000000000000000100000000800000000000000020000000000000000000000000000000000000000000, [1546, 1547, 1549, 1550, 1551]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1547, 1549, 1550, 1554]), (0x200000000000000000000000000000080000000000000000000000000000000000000000000000000008000000000000000200000800000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1548, 1549, 1550, 1551]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1548, 1549, 1551, 1553]), (0x8000000020000080000000000000000000000000000000000000000001000000000000000000080000, [1546, 1548, 1549, 1551, 1556]), (0x4008280030060082100200000c2080200600c210510200002984208400c0184000214c080020a6008018110041082084200000c280030861402084308000c2184000610c280420868000180248400c2184208610c28042086148018030a400c21a5008490c2904308610001a0308000021a0008410, [1546, 1548, 1550, 1551, 1553]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1548, 1551, 1552, 1553]), (0x40000000200400800000004000000000000080100000400801000000008010000000080100200400001002004000010020, [1546, 1548, 1551, 1553, 1556]), (0x8000000000000000000000020040000000000200400000000000000010000080180200400400000000000010020000000080000000000000006008010010000000000000600c000020020000100110400000801004004000000060080100100000c0180204600c00001006208, [1546, 1549, 1550, 1551, 1553]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1549, 1551, 1553, 1554]), (0x80000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001006000000, [1546, 1550, 1551, 1552, 1553]), (0x1000004008000000000000000200000001000000008000000040000000200000001000004008000000040000000000000000000000000000020040000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1550, 1551, 1555]), (0x1000000000010000000080100000000001000000000000000040000000200000801000000008000000040000100200000001000000008000000000000, [1547, 1548, 1549, 1551, 1556]), (0x8010020000000000000000800000000000000000040000000000000800000000000000020040080100000000001000004000010000040080000000000001000000008000000040000000000000000000000000000000000000000000000000000004000010000000, [1547, 1548, 1549, 1552, 1554]), (0xb0100300c000010020040081100300500900002006804010020040080100200508d01023805808110004060880100300500e110020408090100340000301002007008000030050000100240000201002004008000038040000040204400a11002005008010028000000140204400e1180200500900, [1547, 1548, 1550, 1551, 1552]), (0x10020000000100000000800000004008000000000080100000000800000004000010000000000100200000001000000000000000040000000000400800002004008010020000000100000000001000000000010020000000000200000000002004000000020040000000000000000000000008000000, [1547, 1548, 1551, 1552, 1553]), (0x200040000000000000000000000000000000000001000000000000000000000000000000041000000000000004040000100040000001002000000000020040000000040000001000004009000000008010100000000000000000000000020040000000000000040000000000, [1547, 1549, 1550, 1551, 1552]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1550, 1551, 1554, 1555]), (0x100000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1551, 1554, 1556]), (0x20000000000000000000000000000000000000000000000000000000000000, [1547, 1550, 1551, 1552, 1554]), (0x6004000008020040080100000001800003004000008068000000100000000a010022040080100600200003202004008010020050080200280400803c0000c01801003004800008028000180180200400801002004000030020000080100200c00a0120220400c818028040088100220440a01003, [1548, 1549, 1550, 1551, 1552]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1555]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1556]), (0x8000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000, [1548, 1549, 1551, 1552, 1553]), (0x40000000000000000000000000000000000000000000000000000000000000000000000100000000001000000000000000000000000000000000000000000000000000000000200000000000000000000, [1548, 1550, 1551, 1552, 1553]), (0x8000000000000000000000000000000008000020000000000200000000002000000000020000000000000000000000000008000020000080100000000001000000008000020000, [1548, 1550, 1552, 1553, 1555]), (0x100000800000000000000000000000000000000800000000004000010010000000300000c00000000004000000000000040000000000000000004000000000000040200000801000000004000000020000000100000000800000004, [1549, 1550, 1551, 1552, 1553]), (0x40000, [1549, 1550, 1551, 1554, 1556]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1549, 1550, 1553, 1554, 1555]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1549, 1551, 1552, 1553, 1554]), (0x2000000000000000000000000000000000000000, [1550, 1551, 1552, 1553, 1554])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs120 :
    Inputs 5443200000 840 321 1620000 1267274 2 1 need120 base120 gridL120 gridH120 panels120 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows120 : panels120.ok gridL120.out gridH120.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected120 : Needed14_120 :=
  bands doneL120 doneH120 inputs120 rows120
    (xs := needed14_120) (by decide +kernel)

end SunCheck14
end

-- Raster14R121
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL121 : Grid := ⟨11, 1377, (3, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 55, 59, 63, 69, 79, 89, 95, 99, 111, 119, 125, 127, 139, 159, 167, 174, 188, 199, 223, 242, 255, 279, 319, 323, 349, 399, 447, 503, 511, 559, 639, 699, 799, 895, 1119, 1279]), [(0, [0, 1001]), (5, [0, 4, 6, 8, 11, 14, 15, 19, 20, 27, 62, 104]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 1045, 1089, 1144, 1177]), (11, [0, 11, 22, 33, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 20, 24, 27, 29, 34, 35, 41, 44, 49, 53, 59, 63, 71, 74, 89, 95, 99, 104, 111, 119, 127, 134, 139, 174, 188, 191, 215, 223, 224, 239, 251, 255, 269, 279, 314, 319, 349, 377, 419, 447, 503, 511, 524, 559, 639, 671, 699, 799])], subDigits 0x1 13824 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL121 : gridL121.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH121 : Grid := ⟨11, 1634, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 385, 429, 484, 517, 539, 605, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(0, [0, 99, 297, 396, 693, 891, 1287]), (3, [0, 45, 135, 270, 315, 585, 675]), (6, [0, 21, 63, 84, 147, 189, 399, 504]), (5, [0, 16, 32, 48, 112, 160, 192, 272, 592]), (9, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 216, 243, 306, 351, 441, 495, 621, 891, 999, 1251]), (8, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 555, 625, 835])], addDigits 0x2012410402402092090090400410002400490090482410490092082400400480080482492492492090490402000492010090092492000490492492492410410090092410492492490412092090480090490492492492490482412000402092492490492490412410490412090412412492082092012412480410492092492492492492492492092492410490492490490492492492410412412492492492492492492492082490492092412492482492482490480492492492492492492492492492492492492490492412492492492412492490482412492492490492492492492490492492492412492482492492492492492492492490492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492490492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492092492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492012492492490092492492082492492400492092492410492492000482492480010482490090090092402092012490402480490002492492480410402490002 3408 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH121 : gridH121.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R121
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need121 : Fin 14 → ℕ := ![1001, 2673, 11, 1, 1215, 1, 256, 567, 1, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base121 : Fin 14 → ℕ := ![1001, 85536, 11, 1, 38880, 1, 6912, 18144, 1, 4320, 7776, 11, 9504, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels121 : Panels := ⟨1, 864, 1411776, [], subDigits 0x8 18472 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs121 :
    Inputs 5443200000 840 266 1620000 1092120 0 1 need121 base121 gridL121 gridH121 panels121 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows121 : panels121.ok gridL121.out gridH121.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected121 : Needed14_121 :=
  bands doneL121 doneH121 inputs121 rows121
    (xs := needed14_121) (by decide +kernel)

end SunCheck14
end

-- Raster14R122
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL122 : Grid := ⟨7, 1087, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 62, 69, 80, 89, 95, 99, 111, 134, 139, 149, 159, 161, 174, 191, 209, 223, 224, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049]), [(7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 53, 63, 69, 71, 89, 104, 111, 119, 125, 134, 149, 159, 161, 167, 174, 179, 223, 239, 242, 255, 279, 319, 377, 399, 404, 449, 524, 639, 699, 863, 959, 971, 1007, 1049, 1079]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 89, 95, 99, 111, 119, 125, 127, 139, 159, 161, 174, 188, 191, 199, 209, 224, 255, 279, 287, 299, 319, 323, 335, 349, 359, 377, 383, 399, 404, 447, 449, 503, 524, 559, 566, 599, 629, 639, 674, 699, 809, 1007]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 80, 89, 95, 99, 104, 111, 119, 125, 127, 143, 149, 159, 161, 174, 188, 199, 209, 215, 223, 224, 239, 255, 269, 287, 299, 323, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 599, 629, 639, 647, 699, 719, 755, 767, 799, 809, 863, 895, 899, 944, 1007])], subDigits 0x3ffffffb2000000000000001b7ffffffffffffffffffdfffffffffff9ffb6ff7ffffffff7fffdfffdfffffffffffffffffffffffffffffffffefffff8000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000100020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000100000000000000000020000000000000000000000000000003ffffffb2000000010002001b7ffffffffffffffffffdfffffffffff9ffb6ff7ffffffff7fffdfffdfffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000004dffffffffffffffe4900000000000000000020002000000060049008000000008000200020100010000400000000402480180000001000108 3648 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100020000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000000000100020000100000000000000000000002000000000000000000000000000000000100010000400000000402480180000000000108000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL122 : gridL122.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH122 : Grid := ⟨13, 1475, (8, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349]), [(11, [0, 33, 99, 132, 198, 231, 297]), (13, [0, 143, 286, 572, 715, 858, 1001, 1144, 1287]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (4, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 555, 715]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 429, 451, 539, 869]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 349, 399])], subDigits 0x890c65d0d76bd4e4a91da6d35bb5deebbcfbff7ddff5ecffffffffff7fbfefeffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 18272 0x8000000000000000000000001000000000000000000000000010000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080020102000020000002802010004000002520800120000420220102100080212a40420216060000010172440080322204000001a3000200818702c060a001280340001602020001010100280283000082302862203026341a0a0410090423040232012010062300080b21948044008040001140214660000120020020072200c00a0000000000100003400004202000000250000100ea0046a0943021222200530400020428014042240a0275022c82531090e5828050614160021229822302670b04035221a0194710f22521e54bb3b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH122 : gridH122.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R122
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need122 : Fin 14 → ℕ := ![143, 11264, 6237, 1, 5, 27, 1, 1, 27, 35840, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base122 : Fin 14 → ℕ := ![123552, 11264, 6237, 1, 4320, 864, 1, 1, 864, 35840, 1, 28512, 9504, 123552]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels122 : Panels := ⟨1, 864, 3261, [], subDigits 0x1 18864 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffffffffff80000009bfffffffdfffbffc90000000000000000000400000000000c009201000000001000040004000000000000000000000000000000000200000, [4, 5, 6, 7, 8]), (0x7ffffff640000000000000036dffffffffffffffffffbfffbfffffff3ff6dfeffffffffeffffbfffbfdfffdffff7ffffffff7fb6ffcfffffffdfffdf, [4, 5, 6, 7, 9, 12]), (0x4000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 8, 9]), (0x400000000000000000000000000000000020002000080000000080490010000000000020, [5, 6, 7, 8, 9, 12]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 7, 8, 9, 10, 11]), (0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 7, 8, 9, 10]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000, [6, 7, 8, 9, 11, 12])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs122 :
    Inputs 5443200000 840 271 1620000 2408692 3 0 need122 base122 gridL122 gridH122 panels122 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows122 : panels122.ok gridL122.out gridH122.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected122 : Needed14_122 :=
  bands doneL122 doneH122 inputs122 rows122
    (xs := needed14_122) (by decide +kernel)

end SunCheck14
end

-- Raster14R123
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL123 : Grid := ⟨11, 1453, (3, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 139, 143, 149, 159, 161, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 269, 279, 287, 314, 323, 335, 349, 359, 377, 383, 399, 449, 479, 503, 511, 524, 559, 575, 639, 674, 755, 799, 895, 899, 1119, 1279]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 693]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 187, 220, 286, 297, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221, 1309]), (5, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 139, 143, 149, 159, 179, 188, 191, 199, 209, 215, 223, 224, 239, 269, 279, 287, 314, 319, 335, 349, 359, 377, 399, 447, 503, 524, 639])], addDigits 0x202000002204400000000410a410c0800202810402096482b4061ad108cb492288212eb1d2b0d64a68114b24152431140044504000010000000000000000000000000000a000200600000800200000a0100080100204020020060000aa0002c0192820202a80c0221648a000088510ac30d6088052ab0c030964ae95861ad108cb496a88650eb1 14040 0x40000000000000000000000000000000040000000000400000000000000000000040080000200400801002000000010020000080100200400801002000008010020040080100200400800002004008010000040080100200000801002000008000020000000000000000801002000000010020040080100000400800002004008010020040080100000000801002004000010020000080100000400040002004008010020040080100200400800002004008010020040080100200400801002004008010020000080100200000801000004008010020040080100200400801004d8db4b690929acb5b6b296d08a53632d4d8581b6924002901b0a406d2100009414c810024060090934a2049688984a2b2928a9b5b6a6d6dadb536b6d6dadb596b6d6dad15b68690dadb536b4d6dad15a6b656cac95b696d4d29b5b614d6d81b42024d4d85353694c0825b5b63286d018520b656885053686409012030a406d21012016508a10482104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104222404809252424148090561ac558e90522248584925a6ac2780f19e12cc78ab29a234f79cb31e62c6490d3161344792d056434449091120a404809052424048290120a016809212624048890124240680901a0341694921262464809292424c498b212624a49c921262ca49092d652cc79cf2da434a79e931a62ce598f39e52cc798f29a634e7982104308410821042084108210420841082106608410831442084108210430c43082104608410821042084108210420841082104208410821042884108210420841082104208510821042084108210420841082104208410821042084108210420c510821042084108310420841082104208410821042084108210420841082104208410821042941282504a4941282504a0841282104a0941282104a09410825042084128250c24949082104a0941082504a084128250ca0941286504a09432a6d04a194168254ca4b49286545a4943382504e994169270ce5b4969614de595b0a2f2d65bdb3b674ded9db5b636ded9d35b6f6d29ad338630d25bcb58616ce59d31a670c61ad338670d659cb186300600c0184300600c01802006008018030060080180300000c0100200600c010430040080180300400c0180200600c0180300600c018030060040180300600c0180300600c0084300600c0180300600c018030060080180308400c0100300600c008030040080180300400c01002006008010030040080180308400c0100200600c01003004000140280504a0141280504a0141280504a0140080504a0840280500a0140282100a0140280500a0140280500a0140280504a0140280500a0340280d00a0140282500a0140280500a0140280500a0140280500a0141280500a0140280d00a0140680100a0140280500a0040680504a0140280500a0140280501a0140280500a0340280500a0140687defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdd5beb7d6dadb5beb7d6fa9e53aa716fadd5b6a796da5953c87d0e21e5328754d25d4b08614ca19538b6d2ca9e4ba86d2fa9b4bab7d6eadf5beb7d6fadf5beb7d6fadf5be97d6dad95beb756fadf5be97d6fa5f4be9796dadd5b8b7d6d2df5b2b654fadd5b4b716dad9534b7d6f29e5328710f25f4b48716ca59530a650e21e5328750d2594b0865ceb9c73ae75ceb9d73ae75ceb9d73ae75ceb9973ae75ceb9d73ae75ceb9c73ac75ceb9973ae75ceb9d73ae75ceb9d73ae75ceb9d73ae75eeb9d7bae75ceb9d73ae75ceb9d73ae75ceb9d73ae75ceb9d73ae75ceb9d73ae75ceb9d7bae75cebdd73ae75ceb9d73ae75cebdd73ae75ceb9d73ae75ceb9d73af75c6b9d73ae75eeb9d73ae75cebdd4bad75ae9192bac75aeb196328650eb1d4ba565ae915032d45a8a516b21450c1514a20442c8510b2974aa8596aa9048a3192aa970aea5d618d5126b1c2ba9358a359436c11aa8590b8c752eb142ba90586310482800a20080809550400800000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL123 : gridL123.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH123 : Grid := ⟨8, 1377, (5, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 223, 335, 575, 671, 895, 1007]), [(2, [0, 64, 128, 192, 448, 640, 1088]), (4, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553]), (0, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567, 999, 1143]), (8, [0, 11, 22, 33, 44, 55, 66, 99, 682, 759, 1045, 1144, 1221, 1309]), (6, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 567, 999]), (3, [0, 3, 9, 12, 18, 21, 27, 39, 45, 57, 81, 93, 102, 117, 165, 207, 237])], addDigits 0x416db6d96db6d945b6db29b6db4db6db6db4db6db4db6db6db65b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db65b6db6db6d36db6db4db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6cb6da6db6da4934d16cb4d3482 668 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH123 : gridH123.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R123
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need123 : Fin 14 → ℕ := ![143, 18711, 11, 1, 1215, 1, 256, 81, 7, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base123 : Fin 14 → ℕ := ![143, 18711, 11, 1, 9720, 1, 34560, 3240, 7560, 1080, 9720, 11, 11880, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels123 : Panels := ⟨1, 1080, 5948640, [], subDigits 0x4 16072 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4088140280100a81502a01400805022054080010280400280100a004020000000140000000000000814020014088040220100a81002a0540881102a0400a815022014028110280100881502a0400a80502200402800020000008150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5509, 5510, 5511, 5518]), (0x2000000000000000000000200000800002000000010000040000100000400000002000008010020000080000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5509, 5510, 5511, 5521]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5509, 5511, 5512, 5519]), (0x80100200000800002000000000000000080100200000001002004008010000040080000200400801002004008010000000080100200400001002000008010000040000000200400800002000008010000000080000200000801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5509, 5511, 5518, 5519]), (0x10020040080100200400801002004008010000040000000000000001000000000000000040000100200000800000000008000020040080100000400801002000008010000000080100200400001000004000000000000080000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5510, 5511, 5512, 5518]), (0x400801002004008010020000000100000400801000000008000020000000100000000000000000008000020000080100200000800002004000010020000080100000400800000004000010020000080100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5510, 5511, 5513, 5518]), (0x1000000000000000000000000000000024000000104000000000000104000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5510, 5511, 5515]), (0x20040080100200400801002004008010020040080100200400801002004008010020040080100200400801002000008010020040080100000400001002000008010020000080100200400801002000000010000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5515, 5516, 5517]), (0x100200400841002004008000020000080100200000801000004000000020040004100000000801000004008000020040080100200400801002004008010020040080100200400841002004008010020040080100200000801080004000010020040080100000000801000004000000020000000100000000801000004000000020040000100000, [5509, 5510, 5511, 5513, 5514]), (0x4008010000000080100200400801002004008010020000000100000400000080004800000020000000000000000800082000008410020042084100210400801082404800410020042080100010400100082504809410825042080120050480940000504801412804002094120200400840082500800412824000000108000420000002500a004, [5509, 5510, 5511, 5514, 5518]), (0x200400000000000000000000000000000000400800002000008010000000080100000400801002004000010000040000000000000000000000000000000000080000000000000002000008010000000000000000000000082000200010820002080000210400000080100200010000042080000010420840002100008410800040080, [5509, 5510, 5511, 5514, 5521]), (0x1000000000000000040000000000000000000000000000000040000000000000001000004000000000040000000200400001000000000010020040000100200400001000000000000020040000100000000000, [5509, 5510, 5511, 5516, 5518]), (0x4008010420041080104200410801042004008010420840080100200400821002004008010020040080100200400801042004008010020040080100200400821002000008010020040080100200400801002004108010020040080100200400801002004008010020040080104200400801002004008010020040080100200400801002004008, [5509, 5511, 5512, 5516]), (0x1000004000000020040000000000400000002004008010020040080100200400801002000008010020000080100000400801002004008010020040080100, [5509, 5511, 5514, 5518, 5519]), (0x8000020000000000000000000000000000000000000000100000000000000000000000020000000000000000800000004000000000000080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000200000000000000000000000000000000, [5509, 5511, 5516, 5518]), (0x2004000000000410801040000000810402004082100208410881002280000a11422044082010020410001100004400000000000000000000000000000000000000002004000000000000000000000000000402000002000028000080102000000a0040200408a000008410881042080000a1040200400a110208410881002280400a11, [5509, 5511, 5516, 5521]), (0x200000800000000000000000000000000000000000000000000000000000000000000000800000004000000000000000000000400000000000000000000000000100000000000002000000000000040, [5509, 5512, 5515, 5516, 5517]), (0x200000000000004000000000040000000000000800000000000000000040000100200000001002000008010020040080000200400801000000000000000040000100200000001000000000000000, [5510, 5511, 5512, 5514, 5518]), (0x40000000200000000000000000000000040000000200400001000000008010020000000000000400001000004008010020000000100200400000000000000000020000000100000000, [5510, 5511, 5513, 5514, 5518]), (0x20000000000000000000000000000000000000000000000000008000000000000000000000001000000000000000000000000000000000000000000000000000004100000000000000100000000000000000000000000000000000000000000000000000000000, [5510, 5511, 5514, 5515]), (0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002, [5510, 5514, 5515, 5517]), (0x80000200400800002000008010020000080000000400001002004000010000000000000000000000000000000000020000000000000000000002000008010020000000000000000000000000000000000000000000000000000002004008010020000080000000400800002004008010020, [5511, 5512, 5516, 5521]), (0x200000000000000000000000040080000200000000002000000010000040080000200400801002004000010000040000000000400001000000000000000000000000000000000002000008000000000000000000000000002004000000000040080000200000800002000000000000040080000000000801002084008010000040080000200400, [5511, 5513, 5516, 5521]), (0x4000000000000000000000000000000004000000000040000000000000000000004008000020040080100200000001002000008010020040080100200000801002004008010020040080000200400801000004008010020000, [5515, 5516, 5517, 5520])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs123 :
    Inputs 5443200000 840 146 1620000 1049479 0 4 need123 base123 gridL123 gridH123 panels123 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows123 : panels123.ok gridL123.out gridH123.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected123 : Needed14_123 :=
  bands doneL123 doneH123 inputs123 rows123
    (xs := needed14_123) (by decide +kernel)

end SunCheck14
end

-- Raster14R125
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL125 : Grid := ⟨5, 1205, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 377, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1049, 1079, 1119, 1199]), [(2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 74, 80, 99, 107, 111, 125, 127, 139, 159, 161, 167, 174, 188, 191, 209, 215, 251, 255, 314, 319, 323, 349, 383, 399, 447, 503, 524, 559, 566, 674, 809, 895, 944]), (0, [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 15, 17, 24, 27, 31, 34, 39, 47, 49, 53, 55, 62, 69, 79, 83, 95, 99, 104, 111, 127, 139, 149, 174, 188, 191, 209, 223, 224, 239, 251, 255, 269, 279, 319, 349, 359, 377, 399, 419, 431, 447, 479, 503, 511, 524, 559, 575, 599, 629, 639, 671, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 959, 1007, 1023, 1049, 1079, 1119, 1151, 1199]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 83, 95, 99, 104, 107, 111, 119, 127, 134, 139, 143, 149, 159, 174, 188, 199, 223, 224, 255, 269, 279, 287, 299, 314, 319, 335, 349, 377, 383, 399, 431, 447, 449, 479, 503, 511, 524, 539, 559, 575, 629, 639, 671, 674, 699, 719, 755, 767, 799, 839, 863, 895, 899, 944, 1007, 1023, 1049, 1119, 1151])], subDigits 0x4000000000000000000000000000000000000000000000000000000004000000800000000000000000004000000000000000000000000000000000010000000002aa00000000000000000005ffff000000000000000000000000000000000000440000000040000000000400000000000000000000000000000000000400000080000000000000000000401001000000000001000000000000000001000000000555fffffffffffffffffffa0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff 3996 0x2aa00000000000000000005ffff000000000000000000000000000000000000040000000040000000000400000000000000000000000000000000000000000000000000000000000000001001000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000400000000000000000000000000400000000000000000000000000000000000000000000555fffffffffffffffffffa0001000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL125 : gridL125.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH125 : Grid := ⟨12, 1693, (0, [0, 11, 22, 33, 44, 55, 66, 88, 99, 121, 143, 154, 187, 209, 220, 264, 286, 297, 319, 374, 385, 451, 484, 539, 583, 649, 682, 759, 814, 913]), [(5, [0, 108, 162, 648, 918]), (2, [0, 81, 324, 486, 729, 1053]), (12, [0, 143, 286, 429, 572, 715]), (1, [0, 77, 154, 308, 385, 616, 693]), (3, [0, 5, 10, 15, 25, 30, 40, 55, 65, 85, 100, 130, 175, 205, 265, 310, 415, 535, 625, 805, 940]), (10, [0, 11, 22, 44, 55, 66, 88, 99, 143, 154, 187, 220, 264, 286, 319, 374, 451, 484, 539, 583, 682, 759, 814, 979])], addDigits 0x1a2d55eab773aadc16ba596bab45a8ad37a2979efbc3686f9d2d9df6b3f25bc2d9586fb1e2ad36d6fd1a8b677ea944e9f736a8cd5e9a794adf85ecbd543b15d8f3537020000000000000000000000000000000000012ad496ab9cc8c3e0ebef7dacb573e2ce7eaf4d6ae9cbe8bd57bac14e9b1368aa4decbf96aad4dabbfb68ef748dbd76b7e5ff89477fe84d67f73f8ef5ceea6feaaccdb1f596aa165a3fd36a49956fb597ee30defba56fbd7caea633a7d3defadd6bed57ec9932bbdd5ad9c9ffff3dcb9d7672fdf88f577f270cbefd77a7c35ebbdf6fadd56bb5345a2e42dfeb684d75e93c36ae7458dbd52e09dcadb9fea3f1ceba3d28e7fde9d95baed55b6f7769ad47b39dd6be595e9bd543eb2ca8b552f3d0daba3739626d292bf7ee595ebbfab90ff7a3b4f6cb77d6bfd97baf749ef554aedf5bdf4 8124 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH125 : gridH125.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R125
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need125 : Fin 14 → ℕ := ![34749, 11, 77, 243, 5, 1, 20736, 1, 1, 8505, 1, 11, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base125 : Fin 14 → ℕ := ![34749, 8448, 59136, 62208, 3840, 1, 20736, 1, 1, 8505, 1, 8448, 2673, 109824]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels125 : Panels := ⟨1, 768, 1306249, [], addDigits 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 10428 0x0, [(0x5540000000000000000000bfffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1700, 1701, 1703, 1704, 1705, 1707]), (0xaabfffffffffffffffffff40001ffffffffffffffffffffffffffffffffffff77ffffffff7ffffffffff7fffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffff7fdffdfffffffffffdfffffffffffffffffdfffffffff, [1701, 1702, 1703, 1704, 1705, 1706]), (0x100000000000000000000000000000000000000000000000000000002000000000, [1701, 1702, 1703, 1704, 1705, 1707, 1708]), (0x80000000080000000000800000000000000000000000000000000000000000000000000000000000000002002000000000002000000000000000000000000000, [1701, 1703, 1704, 1705, 1706, 1707]), (0x800000000000000000000000000000000000000000000000000000000800000000000000000000000000800000000000000000000000000000000000000000000, [1702, 1703, 1704, 1705, 1706, 1707, 1708])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs125 :
    Inputs 5443200000 840 306 1620000 2082411 5 1 need125 base125 gridL125 gridH125 panels125 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows125 : panels125.ok gridL125.out gridH125.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected125 : Needed14_125 :=
  bands doneL125 doneH125 inputs125 rows125
    (xs := needed14_125) (by decide +kernel)

end SunCheck14
end

-- Raster14R126
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL126 : Grid := ⟨8, 1379, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 479, 485, 503, 511, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349]), [(0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221, 1309, 1375]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 335, 349, 359, 377, 383, 399, 419, 431, 447, 449, 479, 503, 511, 524, 539, 559, 575, 599, 629, 639, 671, 674, 699, 755, 767, 799, 839, 895, 899, 944, 1007, 1023, 1049, 1151, 1199, 1259, 1343]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 671, 674, 699, 719, 755, 767, 799, 809, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1279, 1295, 1343])], addDigits 0x11450515550545d8e8ce6b628209b5f551155114041000ae400004066040861025264b0b5495608fc96f930569a3d0f3f7dd4c55fb2dd76dfcb7ef272cffbfdf7d7d567e5fbff8d794d57e3cdb45bfa96115dcf7f71163d7fd559343f400000000000000000000000000000000000000000000004040024000000004000000000400000000000000000000000000000000000000004000000000108000000000800000040080000000900000000000004200800804800000400000000000020000000200001022000000000000000000000000000000000000004000100000804048024000800004000000000400000000000000000002000000000000004000004020108000108020080800800000040080200000900000800040004200800024800800400000000000000000000200221006000000000000004000004004000000000011c5051555054558288669268209b5f151155114001000ee000004066044a41065264b0b5495208fc92f930769b3c073d7d544157b2dd769fc17cf272c4fbfdf7d7d165e1dbf78d79055763c9b45bfa96115dc77f71161d7dd459153f7ffed7dfffff5bffdbfdf6bffdb4ff7c6ba5aea2aa89a25173194956d76020a8eeaaaeafbebed119ffdf3f99dbf71cf52d9b4f48b289f7026906cd0965c2f0c082293a804d2289203480090c10040008282098180400328630a80c324ba00169ce8220808269828028a24a800000200000000000000000000000000000000008000000000000000008040000000000100001 6444 0x200000000000000401200000000008000000000002002010000000040000201800048040000204804002401008448241248c6592846ca4130c464124c3004008494190411250604820201a000080000404200002000000200048002040208449002080492964c2f0c282adbe806d228ca43682090c522400492c649a280000320430a88e734ba0096dce820c80a269828328a04b80024014084486412ca867d3806ea71b0dda1f759f511455e3c976d3fb70ff5735315f515081412ae028004266044e6106da6c94f56dd249fdb2f978d7fffed7fdff7f7bf7ffffffbff5fdffffb4ffffb7fffbfdebdbf7ffffb7df7ffbfffffffffffff7ffffffdffdd6ff9effc00108200000a40024020944024b0882800a0008052200200000008108048002000040100041240200208000200082088000000204200001000202a00000200000020020200001000001048160000201040a0002000040028220104000040c00202014002c8040000a048040bffffbfffffbfff7fbffbffffffffffff7fffff6fffff7fbfb7fdbbfffffffbfffffffffbffffbfff7ffffffffb9dffbbff7fbfffffbfffffb7ffed7fefef7fdff7f7ff7dfffffbff7fdffffb7fffff6fbfbfffbdff7fffdb7df7fbbfffff7fffffffbffdfffdffddeff9ffffdbfeff7bb79bedb739a2d7b935becf3a1aa8a38efaba238360d1c858f04a48edea0ffbf3efff11fdfffbd99ffb59ef9a5dbcf0a962bb627d90687ae923d0f3f7dd2c57f92dd735bcb7ff6f3aedbffbed39f67d7240acd7bcf77f18cb45ff692317dd37f5d967d7ef75df57fffffffffffffffffdffdfefffdfefffffff9fff7feffffdfffffff7ef7fbffffffffbfefffbedffffffffffffffffffffffffffffbfffffefffdff7fffffffffffffffdffffffffffffffbfedffffffffff7fffdfffffffdffffeffffffffbffffdfeffffb7fbffffdfb7fbffdbfeff7bb7dbedb779a6d7b9359e4f239b6db2cbfbfffb6baebaaeda79bb3dbcfe5eeef7ffefffbdffffdfffbffdfff77bf5fbfdf7db6db4ffdb6d0090000000000000000000000000000000000000000000012dff5000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL126 : gridL126.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH126 : Grid := ⟨11, 1570, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869]), [(5, [0, 96, 144, 576, 816]), (11, [0, 99, 297, 396, 594, 693, 891, 1287]), (7, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (10, [0, 77, 154, 231, 308, 385, 539, 693, 847, 1078, 1155]), (8, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 621, 711, 999, 1251]), (3, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 497, 553, 623, 665, 833, 1001, 1113])], addDigits 0x272febf9b7fe45eef5b75c4f7de5d3d657bf68c78baf7c9effd95ef6fddb4badffbb88fbf5bffa9efffde8e7b7cf7fdef3e9ce5bbf4b7bbff77d9cf0ffbe77fdffba9eeefffffb98fff9de6ff96efb97fffcefdbbffffbbffffffdf7fbd7f7bdee7fd6f7fbffffffff3d77fbfbff77fff3f7fef7fafeffff2ffe2ffd7ffffffbfdbeff7fffaffafeffdfff7ffffbffbfff7eefaeff5d7fffff9ffbff7dfbf3fbfbffffb77fffffffffdff7fffe3ffffffefffbfbfffffffffbfdffeffffff7fffad6ffffd36fffffffdc7fffffffffbfffffffdfffbfffdfffffedfffdfffffffdeffffffffff7ffffdffffef7fff7fffffeffffbffefefffff7faffffbfffffdeffffffffdffffdcff7bdafffeffbffffffffebffbfbffffffdeffdfffffff7ffffffefffffffffffffdfffffbffffffffffbf3ffafffffffbfffffffdfffffffffffffffffffffffffdfefffffffffdffffffbfbfffeeffffdffbfffffbd7fffffffb7ffffdfffffffff7ffffdffffffffffffddfffffff7ff7ffffffbfffffffffffffffffffffeffffdbfffdfffefff7bff9ffffbfffffffffffffffff7ffffefffffffffff3ffffffdeffffffbffffffffe7fff7ff7fffffffffffffffffffffffffffffffffffdf7ff7ffffffffffffffffffffbfffffffffffffbffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffdfffffffffeffffffffffffeffffff7fffffffffbffffffffffffffffffffbfffffffffefffff7bffffffffffbfbeffefcfffffffffffffffffffbffffffffffffffffbffffffffffbf3fffffffffffffffffffffffddffffffffffffffffff7ffffffffffff7ffffffffffefeff8fffffffbfffbffffeffbfff77ffffffbffffffffffffffeffbfbfff7feeffffffffdbfffffe77fffff9fdfffedfffffefefffffffbfdffffffffff7fffffffefeeffffffffdff7ffffffafffff7fffbfffffeeffffffff77ecffeffdefffff7ffdffbffff7f7bffff96fffbfdfffdefffaffff7bffdfff7fbdff7fffffefffdffeffaefbfeffdfdffbffffffffffbffeffdfdf77bfdfdbeefbfffffb7f7ffddbffff6fb7fffcfbffffff7bffefffdffeff73fffdff9ffbefbe3fdffffbefeedbffbd6fdf76ffeffdfa4efffafffff9bbfefbff9fffdfdff8ef7f599e7effffb7df2faebefcffe7cfb7ce3daeff7fffdfb5cbdfeff7eb6ebf7fe7f6bb2fefffbff7ffd97fffbffe7bffef7eddffbbff7bb7ffffcddf2fff6a7fffffddeeeeff6cdffffdf7d7baf72fdd8ffffffbb7d4c5d6afbfbfbfc53ebafafff67dfee5f5f472fcd3dbaef76fddd7dd1ffbffbffbf3fdf7fd7ef9ffefbfccfd7aa7abf6ffc9f4df6ffa77cb9e9824 6832 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH126 : gridH126.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R126
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need126 : Fin 14 → ℕ := ![34749, 11, 11, 6075, 7, 1, 20736, 1, 25, 243, 1, 77, 2673, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base126 : Fin 14 → ℕ := ![34749, 9504, 11, 6075, 6048, 1, 20736, 1, 21600, 7776, 1, 66528, 85536, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels126 : Panels := ⟨1, 864, 1359238, [], addDigits 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 8416 0x0, [(0x420800002900000002100012002080000000010880000000000000002000800000000000000080082000080020820000000080080000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1575, 1576, 1577]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1575, 1576, 1580]), (0xf6fb0f5eede46b4d4e6090ee444391c086822882aa268840c82420121c0082233a82babcfafb44675f7cf6676ec473c4964d2c224826d80924121000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000, [1573, 1574, 1575, 1576, 1581]), (0x10000000002000000000000000000000000000000000000000000000000000000000000000002000000000100000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1575, 1578, 1581]), (0x404144104051560a218a08a0826c4c440514010004002b800001019800210408489042d52540036009e4c1402000000000000000000000000000000000000000000000036fd400000000000000000000000000000000000000000000, [1573, 1574, 1576, 1578, 1582, 1585]), (0x10000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1577, 1579, 1582]), (0x1000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1578, 1579, 1582, 1585]), (0x10000000010000000000002000000000000000000001000000000000000000000000000000000001080010000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1578, 1581, 1582]), (0x2000020000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1579, 1583, 1585]), (0x10000080000000010000000001000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1583, 1584, 1585]), (0x80080400080400000008000004000080000002040000000000010000010080000000000000000000000000001000000400000200000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000, [1573, 1575, 1576, 1577, 1578]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1575, 1577, 1578, 1580]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1576, 1578, 1581, 1583]), (0x800020020000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000008000000000000000402000000080000080000000100020800000000100000800000002000000000000002, [1574, 1575, 1576, 1577, 1578]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000, [1574, 1575, 1576, 1577, 1578, 1581]), (0x4000000410000000000104000000010104000440000000000000000001000000001020000000800924000001a48f01cf5f541055e4b75c86f05f3c9ca136ff6db4e459704000a35e4155d8622d16fca4845770dfd445875f3516450fd, [1574, 1575, 1576, 1578, 1582, 1585]), (0x400, [1574, 1575, 1576, 1579, 1582]), (0x20000000000000000000000000000000100000000000000000000000000000000000000000000000000000100000000000080000000800000000000800000000000000000000000000000000000000000000000000, [1574, 1575, 1576, 1579, 1585]), (0x80000000000000000000000000000000000000, [1574, 1575, 1577, 1579, 1580, 1581]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1574, 1575, 1577, 1579, 1582]), (0x420000000000000000000000000000000000000002000000000000000000000000000000000000000000000000080010000, [1574, 1575, 1579, 1581, 1583]), (0x80202000000000000000800000000000000100000000000000002000000000000000000000000000800000000, [1574, 1575, 1579, 1583, 1585]), (0x100010000000000000000000000000000000000000000000000000000000000000000000000420000000002000000100200000002000000000000010802000012000001000000000000000000000800004008000, [1574, 1575, 1583, 1584, 1585]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000, [1574, 1576, 1577, 1579, 1581]), (0x90040211209049221964a01b2904c310804920800000105044104494180008080280002000000008000080000000000200001008201040080012005930b430208a4ea01348a2080d200243040100000a08260200000c810c22030c92e8005a73a08020209a60a0002802a00, [1574, 1576, 1578, 1579, 1581]), (0x1000000400000000000000000000000000000000000000000200000000000000000000010000000001210000000000080000001000080000000000000080400000010000000000000000400000000, [1574, 1576, 1578, 1579, 1582, 1585]), (0x2000000000000000000000080000000000000080000, [1574, 1576, 1578, 1581, 1584]), (0x20000000000000000000, [1574, 1576, 1579, 1580, 1585]), (0x1100010001000000000000000000200000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000, [1574, 1576, 1579, 1582, 1585]), (0x400000000000000000000000000000000000000000000000000000000000000, [1574, 1576, 1583, 1584, 1585]), (0x80000000000000000000000410000000000000000000010000002000000010008000000000000000, [1574, 1577, 1578, 1579, 1582, 1585]), (0x10000000000000000000000000000000000000000000000000000000000000000, [1574, 1577, 1579, 1582, 1585]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1574, 1578, 1579, 1582, 1583, 1585]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1574, 1578, 1579, 1583, 1585]), (0x10000000000040000400000000000000000000000000000000000000000000000000000000008000000000000010048000000000200000000000000000400000001000008040001201000008120100, [1575, 1576, 1577, 1578, 1580]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1575, 1576, 1577, 1580, 1583]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1575, 1576, 1577, 1581, 1583]), (0x80000000000000000000000000000000000000000, [1575, 1577, 1578, 1580, 1581, 1583])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs126 :
    Inputs 5443200000 840 402 1620000 2223880 2 1 need126 base126 gridL126 gridH126 panels126 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows126 : panels126.ok gridL126.out gridH126.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected126 : Needed14_126 :=
  bands doneL126 doneH126 inputs126 rows126
    (xs := needed14_126) (by decide +kernel)

end SunCheck14
end

-- Raster14R127
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL127 : Grid := ⟨6, 1463, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 299, 314, 319, 323, 335, 349, 359, 377, 399, 404, 419, 431, 447, 449, 479, 503, 511, 524, 559, 566, 575, 599, 639, 647, 674, 699, 755, 799, 863, 899, 944, 959, 971, 1049, 1079, 1119, 1343]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (6, [0, 1, 2, 3, 5, 14, 23, 26, 39, 41, 79, 383, 629, 647, 671, 699, 863, 895, 944, 1007, 1049, 1079, 1119, 1133, 1151]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 517, 539, 583, 605, 649, 682, 693, 759, 781, 1089, 1177, 1309]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 104, 119, 127, 134, 159, 174, 179, 188, 209, 215, 223, 224, 239, 251, 255, 269, 299, 335, 349, 399, 431, 447, 449, 511, 524, 629, 674, 699, 767, 944, 959, 1007, 1023, 1119, 1199, 1343, 1349, 1399])], subDigits 0x1 7560 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL127 : gridL127.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH127 : Grid := ⟨8, 1305, (5, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 287, 383, 447, 575]), [(3, [0, 384, 576]), (0, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567]), (4, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 553]), (6, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 621]), (8, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 209, 429, 649, 693, 759, 869, 913, 979, 1045, 1144, 1221]), (7, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 154, 165, 209, 220, 253, 297, 319, 341, 374, 429, 451, 517, 605, 649, 693, 869, 913, 1045])], subDigits 0xd1e6ccdeb4fa49f7bdafffb67b67b7deb59f5dfd93db7ff3fdeff6ff6fbbffffbfd7eddedfbfffdffdfffffffdfbfdd7ffffffff7ff7ff7fffffffff8 9700 0x28080182104200c00803000004000600000000000000000020000000000000000000000001800002004010020000080100200506e4f8350e81d880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH127 : gridH127.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R127
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need127 : Fin 14 → ℕ := ![143, 18711, 11, 1, 1215, 1, 1, 20736, 7, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base127 : Fin 14 → ℕ := ![143, 18711, 11, 1, 9720, 1, 1, 103680, 7560, 1080, 9720, 11880, 11880, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels127 : Panels := ⟨1, 1080, 5637600, [], addDigits 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 7784 0x0, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5220, 5221, 5225, 5226]), (0x77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [5221, 5223, 5224, 5225, 5226])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs127 :
    Inputs 5443200000 840 41 1620000 1675764 0 4 need127 base127 gridL127 gridH127 panels127 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows127 : panels127.ok gridL127.out gridH127.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected127 : Needed14_127 :=
  bands doneL127 doneH127 inputs127 rows127
    (xs := needed14_127) (by decide +kernel)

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
theorem item77_1 : Run 14 5443200000 (5443200000/6) 30005259 30017547 :=
  selected77 (needed14_77[1]) (List.getElem_mem _)
theorem item78_0 : Run 14 5443200000 (5443200000/6) 201910119 207454839 :=
  selected78 (needed14_78[0]) (List.getElem_mem _)
theorem item79_0 : Run 14 5443200000 (5443200000/6) 331420371 335374899 :=
  selected79 (needed14_79[0]) (List.getElem_mem _)
theorem item80_0 : Run 14 5443200000 (5443200000/6) 155119065 160517220 :=
  selected80 (needed14_80[0]) (List.getElem_mem _)
theorem item81_0 : Run 14 5443200000 (5443200000/6) 71986592 77717792 :=
  selected81 (needed14_81[0]) (List.getElem_mem _)
theorem item82_0 : Run 14 5443200000 (5443200000/6) 45342356 50880812 :=
  selected82 (needed14_82[0]) (List.getElem_mem _)
theorem item83_0 : Run 14 5443200000 (5443200000/6) 207761532 212931708 :=
  selected83 (needed14_83[0]) (List.getElem_mem _)
theorem item84_0 : Run 14 5443200000 (5443200000/6) 233083891 238686796 :=
  selected84 (needed14_84[0]) (List.getElem_mem _)
theorem item85_0 : Run 14 5443200000 (5443200000/6) 227780550 227842290 :=
  selected85 (needed14_85[0]) (List.getElem_mem _)
theorem item85_1 : Run 14 5443200000 (5443200000/6) 227912850 227958525 :=
  selected85 (needed14_85[1]) (List.getElem_mem _)
theorem item85_2 : Run 14 5443200000 (5443200000/6) 228020580 228059640 :=
  selected85 (needed14_85[2]) (List.getElem_mem _)
theorem item86_0 : Run 14 5443200000 (5443200000/6) 304679173 310073233 :=
  selected86 (needed14_86[0]) (List.getElem_mem _)
theorem item93_0 : Run 14 5443200000 (5443200000/6) 259627168 261891253 :=
  selected93 (needed14_93[0]) (List.getElem_mem _)
theorem item97_0 : Run 14 5443200000 (5443200000/6) 256719962 258864977 :=
  selected97 (needed14_97[0]) (List.getElem_mem _)
theorem item102_0 : Run 14 5443200000 (5443200000/4) 200419821 214986051 :=
  selected102 (needed14_102[0]) (List.getElem_mem _)
theorem item103_0 : Run 14 5443200000 (5443200000/4) 370519566 385084851 :=
  selected103 (needed14_103[0]) (List.getElem_mem _)
theorem item104_0 : Run 14 5443200000 (5443200000/4) 44548023 58875735 :=
  selected104 (needed14_104[0]) (List.getElem_mem _)
theorem item105_0 : Run 14 5443200000 (5443200000/4) 394282592 408898880 :=
  selected105 (needed14_105[0]) (List.getElem_mem _)
theorem item106_0 : Run 14 5443200000 (5443200000/4) 564350625 578976417 :=
  selected106 (needed14_106[0]) (List.getElem_mem _)
theorem item107_0 : Run 14 5443200000 (5443200000/4) 354721328 369146888 :=
  selected107 (needed14_107[0]) (List.getElem_mem _)
theorem item108_0 : Run 14 5443200000 (5443200000/4) 158022863 166977683 :=
  selected108 (needed14_108[0]) (List.getElem_mem _)
theorem item110_0 : Run 14 5443200000 (5443200000/4) 282614286 294018222 :=
  selected110 (needed14_110[0]) (List.getElem_mem _)
theorem item111_0 : Run 14 5443200000 (5443200000/4) 126343261 137536381 :=
  selected111 (needed14_111[0]) (List.getElem_mem _)
theorem item112_0 : Run 14 5443200000 (5443200000/4) 320516071 333234151 :=
  selected112 (needed14_112[0]) (List.getElem_mem _)
theorem item113_0 : Run 14 5443200000 (5443200000/4) 514642963 527677267 :=
  selected113 (needed14_113[0]) (List.getElem_mem _)
theorem item114_0 : Run 14 5443200000 (5443200000/4) 17696368 27965872 :=
  selected114 (needed14_114[0]) (List.getElem_mem _)
theorem item115_0 : Run 14 5443200000 (5443200000/4) 57897913 69363193 :=
  selected115 (needed14_115[0]) (List.getElem_mem _)
theorem item116_0 : Run 14 5443200000 (5443200000/4) 85741582 99029902 :=
  selected116 (needed14_116[0]) (List.getElem_mem _)
theorem item117_0 : Run 14 5443200000 (5443200000/4) 648723828 655787703 :=
  selected117 (needed14_117[0]) (List.getElem_mem _)
theorem item118_0 : Run 14 5443200000 (5443200000/4) 257348273 268134833 :=
  selected118 (needed14_118[0]) (List.getElem_mem _)
theorem item118_1 : Run 14 5443200000 (5443200000/4) 256524593 257347313 :=
  selected118 (needed14_118[1]) (List.getElem_mem _)
theorem item119_0 : Run 14 5443200000 (5443200000/4) 125453185 137412865 :=
  selected119 (needed14_119[0]) (List.getElem_mem _)
theorem item120_0 : Run 14 5443200000 (5443200000/4) 524826299 535652219 :=
  selected120 (needed14_120[0]) (List.getElem_mem _)
theorem item121_0 : Run 14 5443200000 (5443200000/4) 436370136 447974520 :=
  selected121 (needed14_121[0]) (List.getElem_mem _)
theorem item122_0 : Run 14 5443200000 (5443200000/4) 442486228 457727188 :=
  selected122 (needed14_122[0]) (List.getElem_mem _)
theorem item123_0 : Run 14 5443200000 (5443200000/4) 244253599 254929399 :=
  selected123 (needed14_123[0]) (List.getElem_mem _)
theorem item125_0 : Run 14 5443200000 (5443200000/4) 505812651 506749611 :=
  selected125 (needed14_125[0]) (List.getElem_mem _)
theorem item125_1 : Run 14 5443200000 (5443200000/4) 506862507 507272619 :=
  selected125 (needed14_125[1]) (List.getElem_mem _)
theorem item126_0 : Run 14 5443200000 (5443200000/4) 660736168 667508200 :=
  selected126 (needed14_126[0]) (List.getElem_mem _)
theorem item127_0 : Run 14 5443200000 (5443200000/4) 76502484 84738564 :=
  selected127 (needed14_127[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1.H3 := by
  exact ⟨⟨⟨⟨⟨orient (d := 6) item77_1 (by decide),orient (d := 6) item78_0 (by decide)⟩,⟨orient (d := 6) item79_0 (by decide),⟨orient (d := 6) item80_0 (by decide),orient (d := 6) item81_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item82_0 (by decide),orient (d := 6) item83_0 (by decide)⟩,⟨orient (d := 6) item84_0 (by decide),⟨orient (d := 6) item85_0 (by decide),orient (d := 6) item85_1 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item85_2 (by decide),orient (d := 6) item86_0 (by decide)⟩,⟨orient (d := 6) item93_0 (by decide),⟨orient (d := 6) item97_0 (by decide),orient (d := 4) item102_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 4) item103_0 (by decide),orient (d := 4) item104_0 (by decide)⟩,⟨orient (d := 4) item105_0 (by decide),⟨orient (d := 4) item106_0 (by decide),orient (d := 4) item107_0 (by decide)⟩⟩⟩⟩⟩,⟨⟨⟨⟨orient (d := 4) item108_0 (by decide),orient (d := 4) item110_0 (by decide)⟩,⟨orient (d := 4) item111_0 (by decide),⟨orient (d := 4) item112_0 (by decide),orient (d := 4) item113_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 4) item114_0 (by decide),orient (d := 4) item115_0 (by decide)⟩,⟨orient (d := 4) item116_0 (by decide),⟨orient (d := 4) item117_0 (by decide),orient (d := 4) item118_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 4) item118_1 (by decide),orient (d := 4) item119_0 (by decide)⟩,⟨orient (d := 4) item120_0 (by decide),⟨orient (d := 4) item121_0 (by decide),orient (d := 4) item122_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 4) item123_0 (by decide),orient (d := 4) item125_0 (by decide)⟩,⟨orient (d := 4) item125_1 (by decide),⟨orient (d := 4) item126_0 (by decide),orient (d := 4) item127_0 (by decide)⟩⟩⟩⟩⟩⟩
