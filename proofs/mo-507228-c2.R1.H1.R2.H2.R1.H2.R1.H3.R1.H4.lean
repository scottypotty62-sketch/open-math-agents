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

-- Raster14R128
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL128 : Grid := ⟨13, 1214, (3, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 31, 34, 35, 39, 47, 53, 55, 59, 62, 63, 69, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 242, 279, 383, 404, 419, 431, 639]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 3, 5, 7, 17, 39, 47, 55, 63, 69, 79, 125]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 24, 26, 27, 31, 34, 44, 49, 59, 69, 74, 79, 80, 134, 139, 143, 174, 224, 314]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 24, 26, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 71, 74, 79, 80, 83, 89, 99, 104, 107, 111, 119, 125, 134, 139, 143, 161, 174, 179, 188, 209, 224, 287, 319, 323, 335, 349])], subDigits 0x32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 14688 0x32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8002600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffda00000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL128 : gridL128.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH128 : Grid := ⟨10, 1532, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(7, [0, 320]), (6, [0, 7, 21, 28, 49, 63, 105, 133, 168, 217, 273, 343, 553]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 555, 625, 715, 835, 1115, 1255, 1435]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799, 1119, 1399])], subDigits 0x503488140008081010842842010810802084104400c3a7400e0003458f0e4bb00315823340757ec40c652d67c951521c2175d769906564c8237975dbb02559c29195c31e9a41b3d23e38779578918d0ff9fa65ff7184deb7b7eb3ebf6775cfdfdcb1b6fe778f7bfdffcfff7dff3757fffeafdbcff7bdffff7fdff9fffbdfffbffffffe7fffffff5ffffbfdffffdd5fff7fffeff7dfbffbfffffdbfffefdfffe7ffffefffffffffffffffffffbfffff7ffffdffffdfdfff7ff7ffffffffffbffefffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffdffffffffff8 12384 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000800000000000000000000000000000000020000000000000004000000000000040000000000000020000000000000000000000004002000000000020400400000000004000020404000000400008000080000000100804000080000000020000100510000001000800004400004a00000000000000080c800020000000800000520001800200000021000200020801000084a82800400010000020008041008000000052041000000000801041000008000c004240406001480000000120002024000a02a8000815c00446441300400001220800504200812940005064304308121162222906e24281a0423140c33094726457580937333d0413c990080ce6450c064440e0800280322c05002b907aa206b1154006d5b3813b78c06208d000ae054936d22266064519da09a38c28305a1404a02a22130c5d118791414117c021284b2912152016582a884b2c45108793020ce899d4110805ea9d8ec6eb07456b3906c2b1212d49d000a80c0370a6bc28c399961862cce186a82fd948b31b8afc5d4f6dd1bc87d7fe1cebeeffded5ff5dedeeef6e7e75f5bdb7fedeff78faefdd9e7d7deedd7effdd7eddfb6fffe6df9ffdf9e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH128 : gridH128.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R128
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need128 : Fin 14 → ℕ := ![143, 78848, 891, 1, 5, 27, 1, 1, 189, 5120, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base128 : Fin 14 → ℕ := ![143, 78848, 28512, 1, 4320, 864, 1, 1, 6048, 138240, 1, 28512, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels128 : Panels := ⟨1, 864, 2647296, [], subDigits 0x8 17812 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8002600000000000000000000000000000000000000000000000000000, [3064, 3065, 3066, 3067, 3068, 3069, 3070, 3073, 3074, 3075, 3076, 3077, 3078, 3079, 3080]), (0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd9ffffffffffffffffffffffffffffffffffffffffffffffffcdfff, [3065, 3066, 3067, 3068, 3069, 3070, 3071, 3073, 3074, 3075, 3076, 3077, 3078, 3079, 3080]), (0x32000, [3065, 3066, 3067, 3068, 3069, 3070, 3071, 3073, 3075, 3076, 3077, 3078, 3079, 3080, 3082])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs128 :
    Inputs 5443200000 840 391 1620000 1879581 0 2 need128 base128 gridL128 gridH128 panels128 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows128 : panels128.ok gridL128.out gridH128.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected128 : Needed14_128 :=
  bands doneL128 doneH128 inputs128 rows128
    (xs := needed14_128) (by decide +kernel)

end SunCheck14
end

-- Raster14R129
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL129 : Grid := ⟨7, 1216, (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 18, 19, 22, 23, 25, 26, 28, 30, 33, 34, 38, 40, 43, 46, 48, 52, 54, 58, 61, 62, 68, 70, 73, 78, 79, 88, 94, 98, 103, 106, 110, 118, 124, 126, 133, 138, 142, 148, 158, 160, 166, 173, 178, 187, 190, 198, 208, 214, 222, 223, 238, 250, 254, 268, 278, 286, 298, 313, 318, 322, 334, 348, 376, 382, 398, 418, 430, 448, 523, 558, 628, 638, 646, 698, 798, 808]), [(0, [0, 33, 297, 374, 429, 451, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 62, 63, 69, 71, 79, 80, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 167, 179, 188, 191, 223, 242, 314, 323, 404, 566]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 63, 69, 71, 74, 79, 89, 95, 99, 104, 107, 111, 119, 125, 127, 139, 143, 149, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 255, 269, 279, 299, 335, 349, 359, 383, 399, 479, 511])], addDigits 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 6104 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000100000000000000000000000000000000000000000000000000000000000100100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000004000004004000100000004000000000000000000000000100000000000104000000100000000000000010010000000000000000000000004000100000104101000000100000000000000000000000100004100000824100000100000000000000000000020004100000004104044104124000100000104024004004024024014004004000004000004004000004030024020000020110114000000000004000000001004040900800004801800925421108224500940830321029d101401004608241050040000201010000050000200203fbefffffffbefbfbbefbedbeffefffffefbfdbffbffbfdbfdbfebffbffbefbffbfffffbefbeffffbecffdbfdfffffdfeefeebfffffffffffbffffffffeffbfbf6ff7ffefb6fe7ff6daadeef7ddbaff6bf7cfcdefd62efebbeffb9f7dbefaffbefffdfefefffffaffffdffdfc00100000004100044100120000000000100024004004024024014004004104004000004100100004130024020000020100104000000000004000000001000040800800000800800925521108224500940830321029c10044000460000005004100020101000005000020000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL129 : gridL129.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH129 : Grid := ⟨11, 1594, (11, [0, 22, 33, 44, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 814, 869]), [(0, [0, 99, 297, 396, 594]), (6, [0, 96, 144, 576, 816]), (4, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (3, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 711]), (10, [0, 33, 44, 143, 154, 165, 220, 264, 297, 374, 429, 517, 539, 605, 649, 759, 814]), (2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 203, 245, 273, 308, 329, 413, 497, 553, 693])], addDigits 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff78 9728 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH129 : gridH129.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R129
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need129 : Fin 14 → ℕ := ![3575, 2673, 11, 7, 243, 25, 1, 20736, 1, 1, 42525, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base129 : Fin 14 → ℕ := ![3575, 85536, 11, 6048, 7776, 21600, 2, 20736, 1, 1, 42525, 9504, 9504, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels129 : Panels := ⟨1, 864, 1379654, [], addDigits 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 11332 0x0, [(0x4000000104001104004800000000004000900100100900900500100100000100000100000000100c00900800000804004100000000000100000000040001020020000020020024950844208914025020c0c840a7040100001180000014010000080404000014000080000, [1597, 1599]), (0x400000000000400000000400000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000010000000000000000400000000000000000000000, [1597, 1600]), (0x10000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1597, 1601]), (0xfefbffffffefbefeefbefb6fbffbfffffbeff6ffeffeff6ff6ffaffeffefbeffefffffefbefbfffefb3ff6ff7fffff7fbbfbafffffffffffefffffffffbfefefdbfdfffbedbf9ffdb6ab7bbdf76ebfdafdf3f37bf58bbfaefbfee7df6fbebfefbfff7fbfbffffebffff7ff7f, [1598]), (0x10000000000010000010010000400000010000000000000000000000000000000000000010000000000000000000000040040000000000000000000000010000400000010004000000000000000000000000000000400000400002090400000000000000000000000000080, [1599, 1600]), (0x400000000000000000000000000000000000000000, [1599, 1602]), (0x400400000000000000000000000000000000000000000000000000000000000000000000000000000, [1600, 1601]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1603, 1604])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs129 :
    Inputs 5443200000 840 305 1620000 1483560 2 1 need129 base129 gridL129 gridH129 panels129 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows129 : panels129.ok gridL129.out gridH129.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected129 : Needed14_129 :=
  bands doneL129 doneH129 inputs129 rows129
    (xs := needed14_129) (by decide +kernel)

end SunCheck14
end

-- Raster14R130
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL130 : Grid := ⟨9, 1340, (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 159, 161, 167, 188, 209, 223, 251, 255, 269, 279, 314, 319, 323, 335, 359, 377, 383, 419, 431, 447, 479, 485, 511, 539, 559, 575, 629, 639, 647, 719, 755, 767, 809, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295]), [(9, [0, 275, 550, 825]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 44, 47, 49, 55, 62, 69, 74, 80, 95, 104, 107, 125, 127, 134, 161, 174, 188, 223, 224, 242, 314, 404, 485, 524, 566, 599, 629, 674, 699, 895, 944, 971, 1049, 1133, 1214, 1259, 1279, 1295]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 74, 80, 83, 99, 104, 111, 127, 134, 139, 143, 159, 174, 179, 188, 199, 209, 215, 223, 224, 242, 255, 279, 314, 319, 335, 349, 359, 399, 404, 447, 449, 479, 485, 503, 511, 674, 699]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 99, 107, 111, 119, 127, 134, 139, 143, 149, 161, 167, 174, 179, 191, 199, 209, 223, 224, 255, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 447, 449, 479, 503, 524, 559, 575, 599, 629, 639, 671, 699, 799, 863, 1079, 1119, 1133, 1295])], subDigits 0x5ffc000018fffbffe80000000019bffffffffffffaffbffffbfffbfbebf80000f9bbbbbbbabbaaaaabaebaeaea2a622c940000001004000004000100040000040001001001101004004040040001144000040000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffffffefffffffffffffffffffffffeffffffffffffffbefbfffffbfffebffffffeffbfffffffffffffffffffbfffeffefffefefffffbffffbffffffffffffffff000041000104100000100000004000104040000004044000040040000040045004004040004040004040144444444454455555555555555d5ddd78 7604 0x40000000000000000000000000400400000000000000000000000400000000000000001000000400000040000000000000000040000000400000000000000010000040000400000010440000400000000000000000000000000000000000000000000000400000041440000000000010040000010000000000000010000000000000041040000040001400000010040000000001000000000400010010011010000040000400001400000000000000000000010000001005ffc000018fffbffe80000000019bffbfffffffffaffbffbfbfffbfbebf80000f9bbbbbbbabbaaaaabaaaaaaea2a222c800000000000000004000000000000000000000000000004000040000001004000040000fffffffffffffffffffffffffffffffffffffffffffbffffffbefffffffffffffefffffffffffffffffffffffeffffffffffffffbefbfffffbfffebffffffeffbfffffffffffffffffffbfffeffeffeefefffffbffffbfffffbffffffffff000041000104100000100000004000104040000004004000040040000040045004004040004040004040144444444454455555555555555d5ddd7800000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL130 : gridL130.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH130 : Grid := ⟨13, 1593, (9, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 179, 191, 239, 255, 287, 319, 359, 383]), [(0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (11, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023]), (8, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 399]), (5, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399]), (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 319, 341, 385, 429, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1397, 1573])], subDigits 0x904940105900904101504589945180c055449541401005155951d9d551d5435bc198c9dfd9f95593c995dbc95d95d95dd9539345d15b55cd9555d9dd5545dc4bd16417550f17d751f5c7741915d7d9f14d9dfd51f555d5df557d1ff5dd55b9d555d9d7ddfd5d5d7f77d5ddd5fd55ddf5dfddffff7fd7d5df7fdd7fdf55fdfdddfdd75fd7dddddfdfddf5d3d9d5fddddff5ddddfdff5fdff7775dfdffdffdfdddfffddfdfdfdd5ddffffffff7d5fddfddd7fddf77ddfdf77f5fff7f5ff7ffffffffffffdf7ffffffff7ffdfffd7fffffffffffffffedf7fdffffffffffff7ff7ffffffffffffdffffffffbfffffffffffffffffffffffbdffffffffffff7ffffffffffffffffffdfffffffdfffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffdfffffffff7fffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 16584 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000800400000000004000000000000000004000000000044000000000000000000000000000000000000004000000108000000100400000400800000400040010004000100444010000005210000100000000000010000010000000000020042002044040104040404050400100002211044000404004404000000000100441001250020001800a01800081200210800103013241800001400345649110605f6054c551805045311571700de040c04884616140010020048055a3d4bddf6c40777f9f3e057bf74e6d555c00d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH130 : gridH130.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R130
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need130 : Fin 14 → ℕ := ![143, 11, 155925, 1, 1, 27, 1, 6400, 27, 7, 1, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base130 : Fin 14 → ℕ := ![108108, 8316, 155925, 1, 1, 756, 1, 6400, 756, 756, 1, 24948, 275, 108108]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels130 : Panels := ⟨1, 756, 4020, [], subDigits 0x4 19960 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (0x4100000000000001000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 19]), (0xffffbefffefaefffffeffa003fbffe600000017ffbfbbffe600000000000000000000000000001403fbfe02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18]), (0x5ffc000018fbfbffe80000000019bbebbffffbffbaffaffbfbfffafbebf80000b9bbabbbbabbaaaaaaaaaaaaaa2a2228800000000000000000000000000000000000000000000000000000000000000000000000, [5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]), (0x4000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]), (0x4104000004000140000001004000000000000000000040001001000101000004000040000000000000000, [6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]), (0x1000000000000000000040000000000, [6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (0x41000104100000000000004000100040000004004000040000000000005004000040004040004040104444444454455555451451515d59dd36bffffffeffbfffffbfffefffbfffffbfffeffeffeefeffbffbfbffbfffeebbffffbffff, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (0x40000000000000000000000000000000000000000000000, [7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (0x40000000000000004000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000100000000000, [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (0x4000000000000000000000000040040000000000000000000000040000000000000000100000040000004000000000000000004000000000000000000000000000004000040000001004000040000, [8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs130 :
    Inputs 5443200000 840 313 1620000 2064753 3 0 need130 base130 gridL130 gridH130 panels130 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows130 : panels130.ok gridL130.out gridH130.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected130 : Needed14_130 :=
  bands doneL130 doneH130 inputs130 rows130
    (xs := needed14_130) (by decide +kernel)

end SunCheck14
end

-- Raster14R131
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL131 : Grid := ⟨10, 976, (0, [0, 1, 3, 6, 9, 11, 13, 15, 17, 19, 24, 26, 27, 34, 47, 49, 69, 79, 80, 95, 104, 127, 159, 161, 167, 174, 199, 223, 224, 242, 255, 279, 287, 299, 314, 319, 349, 359, 377, 383, 404, 431, 447, 449, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895]), [(10, [0, 143, 286, 429, 572, 715, 858]), (7, [0, 1, 2, 3, 4, 6, 8, 9, 13, 14, 20, 24, 26, 27, 31, 34, 35, 39, 44, 47, 53, 55, 62, 63, 69, 74, 80, 83, 89, 104, 111, 125, 127, 134, 143, 149, 159, 174, 188]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 47, 49, 53, 55, 62, 63, 74, 79, 80, 95, 99, 107, 111, 125, 127, 134, 143, 149, 159, 167, 174, 179, 188, 191, 199, 209, 223, 224, 251, 255, 279, 287, 323, 349, 383, 399, 404, 419, 447]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 39, 41, 44, 47, 49, 53, 62, 63, 69, 71, 74, 79, 80, 89, 95, 104, 107, 111, 125, 127, 134, 139, 143, 149, 161, 167, 174, 188, 199, 209, 215, 224, 239, 255, 269, 314, 335, 359, 399, 404, 524, 674])], subDigits 0x800000020000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffffffffffffffffffffffffff7ffffffff7dffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffff7ff7fffffffffffffffffffffff7ffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffff7fffdfffffffffffff7fffffffffff000000000800000000820000000000000000000000000000000000800000000000000008000000000000000000000000800800000000000000000000000800000000000000000000800800000000000000000000000000000000000000800820000020000000800000000001 4848 0x800000020000000000000000000000000000800000000820000000000000000000000000000000000800000000000000008000000000000000000000000800800000000000000000000000800000000000000000000800800000000000000000000000000000000000000800020000000000000800000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL131 : gridL131.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH131 : Grid := ⟨11, 1569, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 374, 429, 517, 605, 649, 682, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(7, [0, 128, 192]), (8, [0, 35, 70, 105, 175, 245, 280]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (3, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 555, 625]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 121, 209, 264, 297, 374, 385, 451, 517, 539, 649, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375])], subDigits 0x60508c85420125105a67138bb3d84d37afe1b96256fcc37b57283da1b482b1d4765bcdf1e9fbe38f71fff57363f7c5e974a7bddee7ffff7fdf6ffffeffbfffffdf5fef6fcbfdfffeffffdffffefffffffffffffffffffffffffffffffffffffffffffffffff7fffff 15688 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000400000000200000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000840000000200000008000200000000000000000000001000000000000000000000000004000200000040000020000000000200000020000000400000000500080000000000a00004000040002040000080420200800801000005010000000000000000080010200002084000004548048210a0b000005000022a3840d0b0a802005210004100d53808a01008061800282848828908210110000083b90a96592010111cd3059ca27780920112100841a908202978b7b80138000c0238443319254708c4908e636ac7052ada5225c06a2b56a1fd366bb1d67d5c721acc1d0d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH131 : gridH131.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R131
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need131 : Fin 14 → ℕ := ![146432, 11, 6237, 1, 5, 27, 1, 1, 27648, 35, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base131 : Fin 14 → ℕ := ![146432, 9504, 6237, 1, 4320, 864, 1, 1, 27648, 30240, 1, 28512, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels131 : Panels := ⟨1, 864, 1358544, [], subDigits 0x2 18104 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffff7ffffffff7dffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffff7ff7fffffffffffffffffffffff7ffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffff7ff7dfffffdfffffff7fffffffffff, [1573, 1574, 1575, 1576, 1577, 1579, 1580, 1581, 1582]), (0x800000020000000000000000000, [1573, 1575, 1576, 1577, 1578, 1579, 1581, 1582, 1583]), (0x800000000820000000000000000000000000000000000800000000000000008000000000000000000000000800800000000000000000000000800000000000000000000800800000000000000000000000000000000000000800020000000000000800000000000, [1574, 1575, 1576, 1577, 1578, 1580, 1581, 1582])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs131 :
    Inputs 5443200000 840 376 1620000 966487 3 1 need131 base131 gridL131 gridH131 panels131 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows131 : panels131.ok gridL131.out gridH131.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected131 : Needed14_131 :=
  bands doneL131 doneH131 inputs131 rows131
    (xs := needed14_131) (by decide +kernel)

end SunCheck14
end

-- Raster14R134
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL134 : Grid := ⟨11, 1089, (3, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 127, 134, 139, 159, 167, 174, 179, 188, 191, 224, 239, 269, 279, 299, 314, 319, 323, 359, 383, 399, 404, 419, 431, 479, 511, 524, 539, 566, 629, 647, 671, 699, 719]), [(0, [0, 143, 286, 429, 572, 715, 858]), (5, [0, 2, 3, 4, 7, 13, 22, 23, 25]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297]), (11, [0, 11, 22, 33, 55, 209, 308, 363, 418, 440, 473, 506, 572, 638, 671, 682, 748, 770, 803, 858, 869, 902, 968]), (8, [0, 1, 3, 5, 7, 8, 9, 11, 14, 15, 17, 26, 27, 29, 31, 34, 39, 47, 49, 53, 62, 63, 74, 79, 89, 95, 104, 107, 125, 127, 134, 139, 143, 149, 159, 167, 191, 209, 215, 223, 251, 255, 269, 279, 377])], subDigits 0x4 11104 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL134 : gridL134.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH134 : Grid := ⟨11, 1392, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 209, 264, 297, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221]), [(6, [0, 96, 144, 576]), (0, [0, 99, 297, 594, 693, 891]), (3, [0, 45, 135, 270, 315, 585, 675]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 133, 161, 168, 203, 273, 343, 413]), (9, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 216, 243, 306, 351, 441, 495, 711, 891, 999, 1251]), (8, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 555, 715])], addDigits 0x8040201208009009048049209041249248248200008201208208208249208208048241208208208049241209008048201241209008209208201248249209248049241249049248249249249208208209249008209249209209201248249209249248209241248248049249241249249209208241249249248249049248249249209249249209249048249249249249249248209249049249249249241249249049249209249249249249249249249241249249249248249248249248249249249249249249249249249249249249248209249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249049249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249248249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249241249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249241249249249249249249249249241249249249241249249249049249249049249249249249249241249249249249049249249241241249249049249249249241249249249249249241209249049241241249049249241249049249249249040249249249241249241249049049249241009248249249249249249248249249049249249249249249241049041040049249249049241249209209048240249249249249241049249048241249009 2280 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH134 : gridH134.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R134
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need134 : Fin 14 → ℕ := ![143, 2673, 11, 1, 1215, 1, 7, 20736, 1, 5, 243, 11, 11, 243243]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base134 : Fin 14 → ℕ := ![143, 85536, 11, 1, 38880, 2, 6048, 20736, 1, 4320, 7776, 22, 9504, 243243]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels134 : Panels := ⟨1, 864, 1202814, [], subDigits 0xffffffffffffffffffffffffffffffffffffffffc1 15496 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403, 1404])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs134 :
    Inputs 5443200000 840 281 1620000 3815502 0 1 need134 base134 gridL134 gridH134 panels134 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows134 : panels134.ok gridL134.out gridH134.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected134 : Needed14_134 :=
  bands doneL134 doneH134 inputs134 rows134
    (xs := needed14_134) (by decide +kernel)

end SunCheck14
end

-- Raster14R135
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL135 : Grid := ⟨10, 1478, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 223, 239, 255, 269, 279, 287, 299, 314, 319, 335, 359, 377, 399, 404, 419, 431, 447, 449, 479, 511, 524, 539, 629, 639, 671, 674, 699, 719, 767, 809, 1079]), [(10, [0, 59, 895, 1007, 1259, 1295, 1399]), (0, [0, 143, 286, 429, 572, 858, 1144, 1287]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 539]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 17, 19, 20, 24, 27, 31, 34, 39, 62, 63, 71, 104, 107, 125, 134, 159, 161, 174, 188, 269, 279, 314, 944, 1133, 1259, 1279]), (7, [0, 1, 2, 3, 4, 5, 7, 8, 14, 15, 17, 19, 24, 26, 29, 34, 35, 39, 53, 55, 59, 63, 69, 74, 79, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 188, 191, 199, 215, 223, 251, 255, 279, 287, 299, 319, 323, 335, 349, 359, 399, 431, 447, 449, 479, 503, 524, 639, 647, 671, 674, 767, 799, 809, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1259, 1279])], subDigits 0x1 14364 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL135 : gridL135.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH135 : Grid := ⟨10, 1603, (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 319, 341, 385, 429, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1309, 1397]), [(3, [0, 1024]), (0, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (9, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (2, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955, 1275, 1435]), (7, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955, 1275, 1435]), (6, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399, 639, 799, 1279])], addDigits 0x108400180010042000464284a12100101084021a1206002110400181401c407100629002000c03108500480610000540521080c10208c245890c5380e18061601250b880091265802509024618456900450d8428b006c86620c155160718d01dc5610c66f2e9340d5b4d5517cdb6512237c17754a6e994c248c119ade3e2f70755c45847659844328db579fa57ec8e7fce57d5751bf87791ea6d52cfc5777fcf52d57dd7417df4b1f95741f4f1446610f43d7d577dd471ad1351d575ddf55fdc75de5955b5737fd6f3e5addd7f54dc3de07115c65567515be5f3fbd555cea53dd377b6e73d7b7fffdd5b7dc1e535dc4d75ea73e9675ff477cf47fdd7dd3fdbd5de79e976fddcd7f953f6fd7d3dd77ddc5b7cd6fda4fd5d7f57ee7ffddfddd75f2cffdbff9dfd65b6f577db4bfdfd9f7ddf99d4fa6d4df7d7f7feff85df395dd757d4f75fcb7f9575fffb5dff7bfd7d787dffedf7d2d737dfd37df7ffab1fdbedf77dfbfbcbf9bfdff4d7f77f76fbdd15dd7df3dc77aeff5dfd793d5b5dcdfdffc737d77d7ddbd5e7f77ddf76fef17bf7d5ff3ddd5f7fdcfbfd5fd7ff77fffbffdff71fdbdcf7e7edffffdd77dd7fbaddfdffcffdd77ffcf7dff6ff7f7f7fedf395fb5fdffbecf6ffdfb7bdecfbf775bccb7ddd7f7d975ffe777fdf3dcffffcbff5dc7beff7ddf5f5fff777d7f59ffb7fda53fd7f7dfdb5fdf7b9fdf7bddf79d4b72d9fdbfdb5d9f7f9d7759ffb1df7f37dff7bedbadd5ddfd7ddbefb7dd77f3d7b5bd79cdbdb1bcf757dfb9df6dc2ddffdedfa7d7df9dbf5fd9f7e9e3bbdf6ddffd7fdff7ddffb3fdbd7fed9bd9b57cfb1fd7f77fd7dffeff5fcdb6df7ffcdf9dd7f5fd6be9fdf5fe6df7dfaddfdfafdcdf3f5fd1f99bff5fb6dfed7cddfff7f95c77d3fdf3f8ddb7fbfd5deff7bdaffd5f5ff9b5fb5b9ffffd7ddf57f5fdfd3e7ffff7f97fd7dbedbb5b7ffddffddfdbf9b1df6762f7ffbddf49d54f7f5dfbffb4f9ddfef1f5bc4f79d5ebbdff35f5be5f5ff6fffd3ffd77dcabbb7afffdbdcbef97f1bfbf7f5fd7fb7ffe7bffbcdd6d9edbebbdff5bffe37f9fdffdbbdd5dbbddfcdf7b9dd7f93d6ba9f4f4bfdffefbb54fffeff0dd353f59f5b7df7b9fd33f3d5fd7d4bfaf7bd97ff1ddfffbcbbdbddf77fdb33d5fdf7dbb7df99dc7f69fdb955dfd5ddebf7ef3bfffb3ffd59fd93df71ffd559cbdfa5d6f37ddffecdf1dd7fd6d97f8fff6bf15fef79dbe5b5abda9f9ff977dbd7f5ff25f773dfdbff7bfbfff7ddefeff9fb7df3f777b67bdfb7feff7ffffff7ddafff97dfffdfdfbbfdffffff9fdffbffdafffdbffdfff5ff7bffffffd7ffffffffffddff7fffffdff37ffffbfd7dfffffedffddd57d7fffbdfb7ddffefdfdfdfff7dfffddd77ffdffffffff7dff7fdfffdfffffffdffff7ffeffef7fdffdfffdfdffdfffffffbff7ffffdf7ffff7fffdfffdf7ffffffffffffffffffffff7fffffffffffffffdfbfffdfffffffffdffff5fffffffdfffffffffffffffffffff5fffd7ffffdfffffffff7fdfffffffdfdffffffff7fdefffffffffffffffffffd7fdffdffdf7ffff7fffffffffff77ffff7ffbdffffffff7dffff7ff7ffef7fff7fff7fdffffffbfbffdcf6bf7dfff7fbffffffffffffffdffffffb7d7fffffdb77dff7ff7fffffffffbfffffdffffffffffff7fffbfffdffdefd7ffbfffffffdf6feffffff77ffffeffffffffcfffdeffbfbffbf7ff7ffffffdd57fedbfefff7fcffbfd7bfffffffeee7ffbfffdff7fff7fffffdf3ff7bdfffff7ffffefffdffffddb7ffcffde7ffdffffdaff7bfa7ff7ffffb6ffffff9fdf57ffffffdffdffffdffffbefffbffdfffddf759fdfbffbeffd7ff9bfbfbffffdddffedfbaddf5fdef6bdffffdfefbdff1fbedbbfff7fafdbfd65ba95fbff6f9dddfddddbff46f23ffebbc7b7dc5fcfbe91bc9f7fc7f58dffbfcdfebedd57dbdafe1bffe7f25d979bd767fbd399f465feec7bf7fe3c6fdaed7da9bc3e95cf5d5ed78cb1bfafa7dfbdb64b45c3dd4f9231cbb99e7c3fc5c51ef982c6981f3a39e41549dc53db4b1742ab9a912c6b67cfbb99efbfd4fc7fa5659cf3b5d94af9c878ac3ef126f61b8cb1199df40a0ed0d9040a30bcb2092b729045a1997a38482c94d58ab8a000ce5429020340b091018242d8b0290d40e0a80c1a0088034e024708001c0c169082100b0a0004298e2a3408415e403080a810a4316dc60918a3d44d10d22207a50d581ba74b6f64aa5a7bfd5df1e9290cec95efcd7f4b3d5e2e0b154f773f3da394adcbb7cfd06ec9afd1b57d7e6fd9d4697a2fd1bc9edbb4c4cb291a936da47d69aefab4ad590c439a8d1c1ef512de0f1d9aad248b0b029020058b40845b209452a0a45a48105a2c2c0b848226290a1139845c0800ca3400104590020c004008240888151246210a910100050c8008602b0864a00008d000c05e080028212400080090010603408080610040809 1468 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH135 : gridH135.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R135
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need135 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 193536, 1, 1, 27, 5, 1, 891, 77, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base135 : Fin 14 → ℕ := ![143, 11, 24948, 1, 3780, 193536, 1, 1, 756, 3780, 1, 24948, 8316, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels135 : Panels := ⟨1, 756, 2423736, [], subDigits 0x2 18776 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214, 3215, 3216, 3217, 3218, 3219, 3220, 3221, 3222, 3223, 3224])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs135 :
    Inputs 5443200000 840 331 1620000 3350637 0 2 need135 base135 gridL135 gridH135 panels135 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows135 : panels135.ok gridL135.out gridH135.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected135 : Needed14_135 :=
  bands doneL135 doneH135 inputs135 rows135
    (xs := needed14_135) (by decide +kernel)

end SunCheck14
end

-- Raster14R136
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL136 : Grid := ⟨9, 1263, (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 119, 125, 127, 134, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 566, 599, 639, 671, 674, 699, 767, 799, 1007, 1133, 1151]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 484, 517, 583, 605, 682, 759, 869]), (9, [0, 1, 2, 3, 4, 6, 7, 8, 11, 13, 15, 17, 19, 34, 62, 69, 79, 239, 242, 335, 377, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 209, 215, 223, 224, 251, 255, 269, 279, 287, 299, 314, 319, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 524, 539, 575, 629, 639, 671, 699, 719, 944])], subDigits 0xd757ffdf7df7ff5d97ffd5dfff5f77d5d5fd3f5f75b77d75d7ffbe9f7fe7de7fbff75176f7f5f7ffd5f7fffff7fffdffbf79fdfe7d5d5f7ffff7ffffdf7dbfffffffff77fffe7ffff779fff7fffffffdfff7fffffafffffffffff7fffffffffffefffff7f7ffffffffffffff28a80020800800a268002a2000a0882a2a02c0a08a40828a28004120801821804000ae89080a08002a080000080002004086020182a2a08000080000208240000000008800018000088600080000000200080000050000000000080000000000010000080800000000000000ffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28a88020820800a268002a2000a0882a2a02c0a08a48828a28004160801821804008ae89080a08002a080000080002004086020182a2a080000800002082400000000088000180000886000800000002000800000500000000000800000000000100000808000000000000000000800002000000000000000000000000000000000800000000004000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000a7f7fffffafffffffffff7fffffffffffefffff7f8 6104 0x28a80020800800a268002a2000a0882a2a02c0a08a40828a28004120801821804000ae89080a08002a080000080002004086020182a2a08000080000208240000000008800018000088e000800000002a8000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL136 : gridL136.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH136 : Grid := ⟨9, 1249, (9, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089]), [(5, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (7, [0, 32, 64, 96, 128, 224, 320, 384, 544, 704, 992, 1184]), (0, [0, 25, 50, 75, 125, 150, 175, 200, 275, 325, 375, 425, 500, 575, 675, 875, 1025]), (1, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 497, 553, 623, 665, 833, 1001, 1113]), (2, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799, 1119])], addDigits 0x2605c309100b209a619041e0521e3d0072e41d37a109cdd3062e852016e789d8ae98e9f15c971f813d3ce068a2f2c3dfdf860f58f52b90d1695f694778d62af2f4eb5e4db6996f1848335ab3ddb01caed99fedd7ebab77366788fd1ef9d9ed5eedcb3c74dd53defffccebbe1efff6ed53eb8ebffdade957bbeabeffe6fdebbffff8ffddee7aebdfffbbff9ef3ff1ffefdf7fff7edff3dffbffbf7ade1bffffefd9feffffdfadfefdbefafffffffffebffffb7bff9fdfbefef7fbeffddd7bdfffffffff7fffffd7bdff5fbfff7fbdefb7efdf6fffbffeffbf7dfbffffbffefffffffeff3ffff7febfb7fffffffb3fefffffffffdeffbfffffeefffeffffffffffbffffffffdfbfefbfffffffffffffffffffeefffffefffbf7ffffdfffffffffffef3ffeffefffffffffffdfffffffffdeffffefbffffffffffff7effffffffffffffbffffffffffffeffffffffffff7ffffeeeffffffffffffffffffffff7ffffffffffffffbfffffffffffffffefffffffffffeffffffffeffffffffffffffffffffffffffffeffffffffffffffbfbfffffffffefffffffffffffffdffffffffffbfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffbffeffffffffffffeffffbfffffffffffffffffffffffeffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffbfffffffffffefffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffbfeffffffffefffffffffffffffffffffffffafffeffffffbffefffffffffffffffbfffffffbf6fbffeffefffbfbf7fffbfeffbfffffffffffbffffffffffffffffffffefffffffffdffffffffbffffbbff7fffffffebbfafffebfbffbffffffeffffffbebfefbffb7fffbfffffffbfffffffbfffbfffeffefbeeffefffbffbbbffbeffbffbfefffaaffbffbff3eeffebfbffbff73fffffbfeff6fbffeffbebeeffbb7bff9f3fffffffbfff7feeff6efbffffaebbfeefb7b7dbdebfbf77bbeffffefa7efaffe3ffbebbfaffffebffffbafeffbffbebefaebffffbfbfba2ebebabf6fefffffb3fbff6afa6b7babaffbe6be39d73baffbfb9ffff5eb6fafbaabab3fefef7f1e38b63aebbf4eba7d3bbbbee7af2ebfb3eabbf333fd7f3a28e6e9baffab7e5832e319b7bbb2a26ae2aaf223b9aabaffcbaa6aa6fb3b2e320b1aa9ad786aace33ebf32aaa387a889355f7ae4404f30b7cab786b9adae682aaa8a3e6aa6daa5879a83044818e1ea5c4c8288a08a32a1aa4a88 940 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH136 : gridH136.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R136
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need136 : Fin 14 → ℕ := ![143, 11, 456192, 25, 7, 27, 1, 1, 675, 1, 512, 6237, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base136 : Fin 14 → ℕ := ![143, 11, 456192, 21600, 6048, 864, 1, 1, 21600, 1, 13824, 6237, 9504, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels136 : Panels := ⟨1, 864, 3237408, [], subDigits 0x2 13840 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000080000000000400000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3747, 3748, 3749, 3750, 3751, 3752, 3753, 3754, 3755, 3756]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3747, 3748, 3749, 3750, 3751, 3752, 3753, 3754, 3755, 3758]), (0xd7577fdf7df7ff5d97ffd5dfff5f77d5d5fd3f5f75b77d75d7ffbe9f7fe7de7fbff75176f7f5f7ffd5f7fffff7fffdffbf79fdfe7d5d5f7ffff7ffffdf7dbfffffffff77fffe7ffff771fff7fffffffd58000000000000000000000000000000000000000000000000000000, [3747, 3748, 3749, 3750, 3751, 3752, 3753, 3756, 3758]), (0x8000000000000a7f7fffffafffffffffff7fffffffffffefffff7f7ffffffffffffff, [3748, 3749, 3750, 3751, 3752, 3753, 3754, 3756, 3758]), (0x28a80020800800a268002a2000a0882a2a02c0a08a40828a28004120801821804000ae89080a08002a080000080002004086020182a2a08000080000208240000000008800018000088600080000000200080000050000000000080000000000010000080800000000000000, [3748, 3749, 3750, 3751, 3752, 3753, 3755, 3756, 3757])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs136 :
    Inputs 5443200000 840 262 1620000 1545899 0 3 need136 base136 gridL136 gridH136 panels136 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows136 : panels136.ok gridL136.out gridH136.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected136 : Needed14_136 :=
  bands doneL136 doneH136 inputs136 rows136
    (xs := needed14_136) (by decide +kernel)

end SunCheck14
end

-- Raster14R137
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL137 : Grid := ⟨10, 908, (0, [0, 1, 2, 3, 4, 5, 6, 8, 11, 13, 19, 26, 27, 39, 41, 44, 47, 49, 53, 59, 62, 69, 71, 74, 79, 80, 95, 104, 111, 125, 134, 139, 159, 161, 167, 174, 188, 191, 215, 223, 224, 242, 251, 255, 269, 279, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899]), [(10, [0, 143, 286, 429, 572, 715, 858]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 19, 20, 23, 27, 31, 34, 35, 39, 41, 55, 63, 69, 79, 83, 104, 111, 127, 139, 159, 223, 255, 279, 319, 335, 419, 447, 511, 559, 566, 639, 895]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 35, 47, 55, 62, 63, 69, 71, 74, 80, 83, 104, 107, 127, 134, 149, 161, 167, 174, 188, 199, 223, 224, 255, 287, 299, 314, 319, 323, 377, 447, 449]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 47, 53, 59, 62, 69, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 167, 179, 188, 191, 223, 242, 335, 377, 383, 404, 419, 447])], subDigits 0xbfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea0000000000000000000000000000000000000000000000000000000000000000000005f2fffc0059fffffffefe8 8216 0xbfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea0000000000000000000000000000000000000000000000000000000000000000000005f2f7fc0059ffffdf7ef67ffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7ffdffffffff7ffffffffffffffffffffffffffff7fdf7ffffffffffffff7fffffddf5ff7ffdfffa0d0003ffa600000001018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f2f7fc0059ffffdf7ef67ffffffffffffffffffffffffffffffffffffffdfffffffffffff4020000000000000000000000000000000000000000000000000000000000000000000015ffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200a00800000000008000000000020800800000000000000000000000000000000000008020000000000000bfdfffffffdfffffdf7fffffffffff5dffffffffffffffffffffffea0000000800200000000800000000000000000000000000008020800000000000000800000020000000200000000200000000008000000000000800000000000800828000200000808000000000000800000000000020000020800000020000a200000000000000000000001600⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL137 : gridL137.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH137 : Grid := ⟨11, 1214, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089]), [(4, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122]), (6, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 133, 161, 168, 203, 273, 343, 413, 518, 693, 833]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979])], subDigits 0x14f1149513073658147c39046f1455d550dd5b4fd3cf4534f1fff5b35fbff37d657fe7b7a55ff4d7d39c7f0f8ffdffb5dffd9fdf8fffdf7ffdff7ff4dff7bbf13f7fbbeda8f7fffe77fdf7ff69fdddfdb7fef7fffbfef5f7f777fff7f7f3dff7ff7f7fffffffff5fffffdfffff6f7dff7ff7fffff7fbfd7e7ffdfdffffb7ffffffdffffffffffffff7ffdfdff7ffffffffffbfdfffffff7fffdf5dffffff7fffffffffffffffffffbfffffffffffffffffffffffffffffdffffffffff5ffffffdffff7ffffffffff3fffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff8 9100 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000400000000080000000000000000000000000800000000000000000000000000000000000000020400002000000008000000800000000000000022000000008000000000000000000400000020000400000002002800000001000020000000802000000080000000026000000000000000100000000800008000000000000000001000000120010102000000000000001000000080002121000000000000100040000a200020200044000000000040001000200818c31000900200000008000002102000002010000020080200000260000400020000141c0020020a00004100000218800080004010000200000000000108000a000d000080008000f20000002080000382104000ce020000620100401300b0818803440009024c000000024200850400022880440011100108389c9060ad4a080e02000a01249cc148c8b410c4e0022505a5a09200900d535140900820ab3324a1f220802b990a11898d48080258d93803347408019a8c4006ba6e210615200409df318356cecfa332477945bbcb1890e56c6cccb6902555556c1324e23c2a143f0ec910aedec55a07f7740f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH137 : gridH137.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R137
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need137 : Fin 14 → ℕ := ![25025, 11, 456192, 1, 1, 675, 1, 7, 27, 1, 12800, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base137 : Fin 14 → ℕ := ![25025, 9504, 456192, 1, 1, 21600, 1, 6048, 864, 1, 12800, 28512, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels137 : Panels := ⟨1, 864, 1051620, [], subDigits 0x4 13788 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffff7fdf7ffffffffffffff7fffffddf5ff7ffdfffa0d0003ffa60000000101800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1217, 1218, 1219, 1220, 1222, 1223, 1224, 1225]), (0x5f2f7dc0059ffffd77ef67fffffff7fffffffffff7ff7d7fffdfffff7f7fdffffffffff7ff4020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1217, 1218, 1219, 1221, 1223, 1224, 1225, 1226]), (0x200a008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1217, 1219, 1220, 1221, 1222, 1223, 1224, 1225]), (0x80000000000208008000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1217, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226]), (0xbfdfffffffdfffffdf7ffffffdffff5dffffffffffffffffffffffea00000000000000000000000000000000000, [1217, 1219, 1220, 1221, 1224, 1225, 1226, 1227]), (0x80208000000000000008000000200000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225]), (0x20000020800000000000a2000000000000000000000015fffffff7ffdffffea000000000000000000, [1218, 1219, 1220, 1221, 1224, 1225, 1226, 1227]), (0x2000000000080000000000008000000000008008280002000008000000000000008000000000000000000000000000000000000000000000000000000000000000000000000015ff7fffffffffffffff, [1218, 1219, 1221, 1223, 1224, 1225, 1226]), (0x200000000000000000000000000000000000008002000000000000000000000000, [1219, 1220, 1221, 1222, 1224, 1225, 1226, 1227]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000, [1219, 1221, 1222, 1223, 1224, 1225, 1226])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs137 :
    Inputs 5443200000 840 70 1620000 1636697 3 1 need137 base137 gridL137 gridH137 panels137 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows137 : panels137.ok gridL137.out gridH137.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected137 : Needed14_137 :=
  bands doneL137 doneH137 inputs137 rows137
    (xs := needed14_137) (by decide +kernel)

end SunCheck14
end

-- Raster14R138
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL138 : Grid := ⟨5, 1429, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 224, 251, 255, 269, 279, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 566, 575, 639, 647, 671, 674, 699, 755, 767, 799, 809, 839, 895, 944, 1007, 1049, 1119, 1133, 1151, 1199, 1259, 1279, 1295, 1343]), [(3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 55, 62, 63, 69, 74, 79, 89, 95, 99, 111, 119, 125, 134, 139, 143, 159, 161, 174, 179, 188, 199, 223, 224, 239, 251, 255, 269, 279, 287, 299, 335, 377, 399, 404, 447, 449, 524, 566, 575, 639, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 1119, 1133, 1151, 1199, 1295]), (0, [0, 1, 2, 3, 6, 8, 9, 11, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 39, 44, 47, 53, 62, 63, 69, 71, 79, 83, 89, 95, 104, 111, 119, 134, 139, 159, 161, 179, 188, 191, 209, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 359, 377, 383, 404, 431, 447, 485, 539, 559, 566, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 335, 359, 383, 404, 419, 431, 447, 479, 485, 511, 539, 559, 566, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1279])], subDigits 0x40000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040208000000000000000000009000000008000040000000000000001000000008000000000000000000000000040040000001000049050011000000017fffffffffffffffdf7fffffffffffffffffffffffffffff7ffffbfffffffffffffffeffffffff7ffffffffffffffffffffffffffffbffffffffffff7fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffff7fffffffffffffbfffffffffffffffeffffffffffffffffffffffffffffffffffbffbffffffeffffbefaffeefffffffe8008000040000040200000000000000000000049000000000000040000010000000009000000000000008000000000000000000040040000001000041210011000000017fffffffbfffffffffffffffffffffffffffffbeffffffffffffffffffff 1556 0x400000000000000000000000000400000000000000000000000080000000000000000000000000000000000000000000000000000000000000000400000000010000410100110000000180000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL138 : gridL138.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH138 : Grid := ⟨12, 1769, (10, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 889, 1001, 1113, 1337, 1673]), [(2, [0, 33, 99, 132, 198, 231, 297, 429]), (0, [0, 143, 286, 429, 715, 858, 1001, 1144, 1287, 1573]), (8, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 279]), (12, [0, 11, 22, 33, 44, 55, 374, 385, 451, 605, 649, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 605, 649, 1144])], subDigits 0x40181870482414182c064f011e0d09aa2484952d66508897814ec6f0e813c3aa94ea795136f1b40a3d79d965aeb296f8dbf99d65df3e1e6eabd787722f6de5939ea7579febd9e9b7caf4dcfe6d257fffbe27bdc37fb95a3bffff8eddbfebe5fc7dffdec37fd7ff35ef7affac9fbdffd97f97fff53ecbffffbffefeffe5fffbffbefdbffeffee37fffdffdefffefffbff9ffdddddffeeeefdffbffefefeff7dbf7f7febfbbfbfffdfdddfefffffd5ffefff7ffff7f7bff9f7efffd5ffbff3edefdfffcffffff7fef7ffffffffbffffedffffffbfffeffffffff7fffffffbfffffffffffffbfffffffffff7dfffefffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 18124 0x2000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000102000000000000000000002008000001000004000000020000000100000c0000000202008881403804c088060a205028012028a54ba0bd0a6a750e8310a6854982b436a3514eab78f285c2ed7a4ea7d4db3bd7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH138 : gridH138.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R138
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need138 : Fin 14 → ℕ := ![143, 11, 891, 89600, 1, 27, 1, 1, 675, 1, 7, 456192, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base138 : Fin 14 → ℕ := ![77220, 5940, 17820, 89600, 1, 540, 1, 1, 2700, 1, 3780, 456192, 5940, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels138 : Panels := ⟨1, 540, 5716, [], subDigits 0x8 20344 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffeefffffffe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 16, 17, 18, 19]), (0x800000000000000800000000000000000000000000000000000020, [11, 12, 13, 14, 15, 16, 17, 18, 20]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 16, 17, 19, 20, 22]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 17, 18, 19, 21]), (0x4000000000000000100000000000000000000000000000000000004000000000000000, [11, 12, 13, 14, 16, 17, 18, 19, 21]), (0x11000000017ff7ffffbfffffbfdf7fffffffffffffffffffb6ffffffff7ffffbfffffefffffffff6ffffffff7fffff7fffffffffffffffffffbffbffffffeffffb6da, [11, 12, 13, 15, 16, 17, 18, 19, 20]), (0x800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000000000000000800, [11, 12, 13, 15, 16, 17, 18, 19, 21]), (0x4000000000000000000000000000004000000000000000000001000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 16, 17, 18, 19, 20]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 16, 18, 19, 20, 21]), (0x4, [11, 13, 16, 17, 18, 19, 21, 23]), (0x4000000000000000000000000800000000000000000000000000000000000000000000000000000000000000004000000000100004101, [12, 13, 14, 16, 17, 18, 19, 20, 21])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs138 :
    Inputs 5443200000 840 277 1620000 5508373 4 0 need138 base138 gridL138 gridH138 panels138 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows138 : panels138.ok gridL138.out gridH138.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected138 : Needed14_138 :=
  bands doneL138 doneH138 inputs138 rows138
    (xs := needed14_138) (by decide +kernel)

end SunCheck14
end

-- Raster14R145
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL145 : Grid := ⟨6, 1188, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 23, 24, 27, 29, 31, 34, 35, 39, 44, 49, 55, 59, 62, 63, 69, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(2, [0, 1, 2, 6, 11, 29, 34, 35]), (3, [0, 1, 2, 3, 4, 5, 6, 8, 23, 24, 27, 29, 34, 62, 63, 95, 174]), (0, [0, 1, 2, 4, 5, 6, 27, 34, 69, 71, 104, 161, 209, 215, 242, 279, 287, 314, 323, 335, 404, 431, 485, 503, 539, 566, 575, 629, 639, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1023, 1079, 1119, 1133, 1151]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 63, 69, 71, 79, 80, 83, 95, 107, 111, 119, 125, 127, 134, 161, 179, 209, 223, 242, 251, 255, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 895, 944, 959, 1023, 1079, 1119])], subDigits 0x1 7088 0x10000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL145 : gridL145.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH145 : Grid := ⟨11, 1607, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(11, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155]), (4, [0, 14, 21, 42, 56, 98, 126, 161, 210, 266, 336, 434, 546, 1106]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (2, [0, 25, 50, 75, 150, 175, 200, 275, 325, 375, 425, 500, 575, 775, 875, 1025, 1175, 1375])], addDigits 0x1a0228118910143ac0004a0102006504b12032975880114aac00ac211420561089100248498090a026c04ac21160010909a1122404d0295c024c542a01242244c0da1520e04c0a01403080c0385b4220642900f0328490ab416244640481e0b2115891534ae478088164b444d0eb530320758891148ac488c81b6245612a3132a09118901a422c49ad3156021480bb1063044d0935901407c89a1963444889a1f424444090150b80658b05d4a64402da5b02a17d0b9010aa964098534be04c0d85262edf90c91d0ae80d0591a4b283c2b8000ae9588c81b2269692fb516b495da931961604c0d25d6341698ca1723446d0b97e026404ab21362ac680981f6248440b8560320f80f11b4de574a905743c46c19b1b4f25f51c0520fe9cd8d35b49a57c2e11f40851d2991a0a64790935f2348593da1363454509b1345685907273424c6dadb156364440d2136c642d8d87842286c2f01e0268e809b1d4ea44d8f85707684d8195e47ed741d85d4ae8ed1d91f0fe57d1f95903e9dd3eb5b4b85ed1f93f0241fd2fb3a4a617dbf34b03694dad877276c4c3fb726341790d2524ee469a9a5f42446c2320b47686d0d23b0aed68ad85f4a4ce98d91b07697d8f35e46684c9d81b41e57d1d0172b40fc0db1f0ba1fd2e9330249fdbbb3703c1fc1933b0b21dd8c33a4f687d3bb7f61455c3fa3b0eec4d3fb5f47446d2fb766f6ced0cb1f4a2cad0d85e4f4c680d37a4e6d719c01742e8cd01913476d7d0d85f43e14dbd05f27edfd1d33063c9f913b1b6361ad89a3d0be9b91d83a66e9ecbbb1b63e91d0f85746e4793f96f07e5452e21a4764ed9f35a6725dcbd2770668e929b7f46e5fc0d2176a60cd0d83827c969b79576361fc9da3e2f604d1d07f464949bdb3a2369752f31f0dc86d0d33b034cfc3f01a4b4dfc8821b0f0cad9d9576f0ddd9d03b47e96d9995f4f447c3986f074ced1f13f4561f88d25767cccc1d83a276ded3fb7263086119a3b6fe4799c91f47e8ac2fb334fcdfc0937b07296d1d83d61653d1fb174761b80d03b4765e93d85e47419526b1a466dbd9d22b4781e92585f4748ed8f9736368e59936f4660c9bc95b67e8fc0f3726760e81987f4fc02d1c97b4268ddbfb1b27e1ed1d17d450dfdbda3b6f6c4daf97b0769bc95a3b4665f91f85c4764ed2d83b0760fd9db7f476dfd3783f0768ed35b0b46edcdbd03b6f4ce90db7f6768ed3d12b6be8fc1da3f05ede91da7f652cfd9d9290fe55d9d1334765bd1d83f662c7d3d93b0d69dd89b3f452cfd9d87e2668d99d83b2fe0e9bdb196eaced1ab6f6fe8ed379170f4cac1d81b436ced1fb7d266dfd0c37f6561a41d97b61657d8da2f626de93e91a4765f52d87b4fe1fd1993b676cec3d03b4368b09d1790f2d4d9bb7f2348ccab83b47e8e5bba3a27a5c919a5f27e8ed3ab0b6fe47d99b7345e4ed1db31276dfc1d07f6e659d9da3327e1f91da3b2669e83ca3f47ede59913b4fa4ed3fa3f666d1c25933474cfc99a3b08ecedbd8796b096cbb9530768ed99a3f06acc99f93b2e68e09d32363604c1db576de4e51b3576de0fc189776304fc1801d0fe5fd9db38636dbc1583a2a28089c81f46eded3f83b420c6dbba6f4724ed2d33b47e4dc8d37f4728edbba3a636ca49985e466ced9d97247a06c1f93f4344cdbc1324a68ed089392048fd3333704617498b12266cdc8d9302a4c618fb1b6bec8cba8390ae8f91d01022e4cd16913434d75afa6f0a04cd09107036d4d99b1a2768c0a9a742784ed9d8774ee0ec0db3b6ee0840891b4f8c6d1db520249e40823261680cae27f2828758d3022ae88c299104744491ba1362ac493e010624cac0b9324620449ba36220c09850070321780297c0220601123a2220600c8070728240ab1042844881a134224ec001002268a40095342004007a3940e99d0c0106268b002918032005b0a1a220489840026200500011047044402a196004a52801323084008a6e020800802012060800c8020420480092002 2060 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH145 : gridH145.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R145
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need145 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 189, 1, 1, 691200, 1, 1, 891, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base145 : Fin 14 → ℕ := ![146432, 4752, 14256, 10800, 1, 6048, 1, 1, 691200, 1, 1, 14256, 33264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels145 : Panels := ⟨1, 432, 714096, [], subDigits 0x2 15180 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000, [1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668]), (0xfffffffffffffffffffffffff0000000000000000000, [1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669]), (0xfffffffffffffffffff, [1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs145 :
    Inputs 5443200000 840 352 1620000 6212879 4 1 need145 base145 gridL145 gridH145 panels145 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows145 : panels145.ok gridL145.out gridH145.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected145 : Needed14_145 :=
  bands doneL145 doneH145 inputs145 rows145
    (xs := needed14_145) (by decide +kernel)

end SunCheck14
end

-- Raster14R146
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL146 : Grid := ⟨6, 1243, (0, [0, 1, 3, 4, 5, 7, 8, 9, 14, 15, 19, 23, 24, 27, 29, 39, 41, 47, 53, 59, 63, 69, 74, 79, 89, 95, 99, 107, 111, 119, 125, 127, 139, 143, 159, 161, 167, 174, 179, 191, 199, 209, 223, 224, 239, 242, 251, 255, 269, 287, 314, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 39, 47, 49, 53, 55, 63, 69, 71, 79, 80, 89, 95, 99, 104, 111, 119, 127, 139, 149, 159, 167, 174, 188, 191, 199, 223, 224, 255, 279, 299, 319, 323, 349, 383, 399, 431, 447, 503, 539, 559, 639, 699, 799, 1119]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 34, 35, 44, 47, 53, 55, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 134, 139, 149, 159, 161, 174, 188, 224, 239, 251, 255, 269, 287, 299, 314, 323, 404, 431, 447, 503, 524, 539, 559, 566, 599, 674, 755, 944, 1007]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 755, 809, 839, 971, 1119, 1133, 1214])], subDigits 0x40000000000000000000000000000000000000001000000000000000000000000000000000000000000040040000040000000000000000000000000000000000001000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000040000000000000000000000000000000000000000000040000000000001040000000001240000400000000010000000040040000000000000400001000001000000000001001000010040040041000000000049000010001000000000000000000000000000000000001000000040000000000000000040000000000000000001000011000000040040000000001000000000000000000400040000000000000000000000001000040000040000000040000440000000000000400000050040000000001000000001000000041400000000040001040040001041000000001000011000000000040040000007ffffffffffffffffffffffbffffffefffffffffffeffeffeffeffffbeffefffffffbffb6bbffefffeffefffffffffe50041000001041000010000440000041411557ffffc01c1040041001041040000000001240000400040057fafffffffbfefbfffffbffbfffffffffffffffffaffffffffbeffefbffffffffbfffeffffffffffb6ffffefffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffbfffffbfffffffffeffffeeffffffffffffffffffff94010400000010400004000510000010504555fffff0070410010400410010000000400494400100010016 2732 0x40040000040000000000000000000000000040000000001040040000040000000400001000000000000000000000000050040000040000000000000000000000000000000000040000000000000000000000000000040000000000000040000000000000040000000001240000400000040000000000000000000000000000400040000000000000000000000000000040000040000000040000440000000000000400000000001000000000000000000000000040000000000040000040000001000000000000000000000000040000000000001401000000000040000400000000000050000000000000040000040000040000000000000000000000000000400000050041000000041000000000440000041411557ffefc01c1000000001001040000000001240000400040018000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL146 : gridL146.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH146 : Grid := ⟨11, 1942, (3, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 179, 191, 239, 255, 287, 319, 479, 719, 1151]), [(9, [0, 25, 50, 75, 125, 175, 200, 275, 375, 425, 575]), (10, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (1, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287, 1617]), (7, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 319]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 209, 539, 693, 869, 1045, 1089, 1309, 1397, 1573, 1639, 1749]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 187, 253, 264, 693, 814, 869, 1045, 1089, 1309, 1397, 1573, 1639, 1749])], subDigits 0x11019090803418019058ae44e8c4fcd72a8a7bf2322379a31b33baf1ae31b9a18769beb94986fccbffcf7d3fae37be9eefbefb7d7f9e7bbff7bfbeff7bffffdff1ffffffe7ed3ffffff3deefffff6fbfffffb7d7ffbfffffffdfffbfdffff7ffffffffffffff77ffff6fffffffbfffffbdffbffffffffffbfffffffdfffffffeffeffffffffffffffffbffffdffffefbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 19524 0x2000000000000020000000000000000000000000000020000000100000000001042004080000410044080000000000800000000000000400000000000008008000040804080000000000000080200000400000000000000000000000000000000028000044120818020100040900108208000240b0002145410410521630044d4110ec842874544594727e5548954df1f670d55cd7d2e43c73d539b0e34d5c5bd90404058080c04040484344100765401cb7589344571d617dadf4351c75d4d99d3d5c45441df517975d5531f175bf7dff5dd7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH146 : gridH146.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R146
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need146 : Fin 14 → ℕ := ![3575, 11, 891, 1, 7, 691200, 1, 1, 27, 1, 25, 6237, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base146 : Fin 14 → ℕ := ![3575, 4158, 12474, 1, 378, 691200, 1, 1, 378, 1, 9450, 12474, 4158, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels146 : Panels := ⟨1, 378, 737805, [], subDigits 0x2 22904 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1962, 1963]), (0x35df7dfffffdf7dffffdfffd77fffff7d7dd55000007fc7df7d77dffdf7df7ffffffdffdb5dfff7fff7ff5000000000, [1952, 1953, 1954, 1955, 1956, 1957, 1958, 1960, 1961, 1963]), (0x8000008000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1957, 1959, 1961, 1962, 1964, 1970]), (0x200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1958, 1960, 1961, 1963, 1967]), (0x200000000000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1958, 1960, 1961, 1963, 1969]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1958, 1960, 1962, 1963, 1969]), (0x8000000000, [1952, 1953, 1954, 1955, 1957, 1959, 1960, 1961, 1962, 1964, 1966]), (0x200000000000000000000000000000000000000000000200002200000000000000000000, [1952, 1953, 1954, 1956, 1957, 1958, 1959, 1961, 1964, 1965, 1966]), (0x8000000000000000000000000000000000000000000000, [1952, 1953, 1955, 1956, 1957, 1959, 1961, 1962, 1964, 1965, 1966, 1970]), (0x2000000000000000000000000000000000200000000000000000000000000000000000000000, [1952, 1954, 1956, 1958, 1959, 1960, 1961, 1962, 1963, 1965, 1967]), (0x80000000000800000000022aafffdf0030000000000000000000000000000000000000002ff5ffffff, [1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963]), (0x8000000, [1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1963, 1964]), (0x8000000000000000000000000000000000000000000000000000000000000000000000, [1953, 1954, 1955, 1956, 1958, 1959, 1960, 1961, 1962, 1963, 1967]), (0x8000000000000008000000000248000080000000000000000, [1953, 1954, 1955, 1957, 1958, 1959, 1960, 1962, 1967, 1968]), (0x8000000000000200000000000000000000000000000000000000, [1953, 1955, 1956, 1957, 1958, 1959, 1960, 1962, 1964, 1967]), (0x8000000000000, [1953, 1955, 1956, 1957, 1958, 1959, 1960, 1962, 1966, 1967]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1953, 1955, 1956, 1958, 1959, 1960, 1962, 1963, 1967, 1970]), (0x8000000000000000000000000000000000000000000000000000000000000000, [1953, 1955, 1957, 1958, 1959, 1960, 1961, 1962, 1964, 1966, 1967]), (0x2008000000000200000000000000000280000000000000200000000000000000000000000000000000000000000000, [1954, 1955, 1956, 1957, 1958, 1959, 1960, 1962, 1963, 1964]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1954, 1955, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1965, 1968, 1969]), (0x2000000, [1954, 1956, 1957, 1958, 1959, 1960, 1961, 1963, 1965, 1968]), (0x200000000000000000000000000000000000, [1954, 1956, 1958, 1960, 1961, 1962, 1963, 1964, 1965, 1967, 1968, 1971])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs146 :
    Inputs 5443200000 840 115 1620000 5674893 3 1 need146 base146 gridL146 gridH146 panels146 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows146 : panels146.ok gridL146.out gridH146.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected146 : Needed14_146 :=
  bands doneL146 doneH146 inputs146 rows146
    (xs := needed14_146) (by decide +kernel)

end SunCheck14
end

-- Raster14R147
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL147 : Grid := ⟨4, 1243, (0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 671, 674, 699, 719, 755, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 23, 24, 26, 31, 34, 35, 41, 55, 59, 63, 69, 83, 95, 99, 111, 125, 134, 149, 159, 161, 209, 279, 399, 449, 503, 524, 566, 575, 639, 699, 895, 899, 1007, 1049, 1119]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 41, 49, 53, 55, 62, 63, 69, 80, 83, 89, 95, 99, 107, 119, 149, 159, 174, 179, 199, 215, 223, 224, 239, 255, 314, 323, 335, 383, 399, 404, 431, 447, 479, 524, 559, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 1007, 1049, 1079, 1119, 1133]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 53, 55, 59, 62, 63, 69, 71, 79, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 188, 191, 209, 215, 223, 242, 255, 269, 279, 287, 314, 319, 359, 377, 404, 447, 479, 485, 503, 511, 539, 559, 566, 629, 639, 647, 671, 755, 809, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133])], subDigits 0x100000000000000000000000000000000008 4584 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffe7e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181e0000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL147 : gridL147.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH147 : Grid := ⟨11, 1942, (8, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 191, 239, 255, 359, 383, 479, 511, 575, 1279]), [(9, [0, 25, 50, 75, 125, 175, 200, 275, 375, 425]), (1, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287, 1617]), (10, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287, 1617]), (7, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 781, 869, 1045, 1089, 1309, 1397, 1573, 1639, 1749]), (0, [0, 11, 22, 33, 44, 55, 88, 253, 264, 319, 429, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1309, 1397, 1573, 1639, 1749])], subDigits 0x45f77ce59a0111d5446932b1a6fcd85da35b4c384bfdb7b6096999de59fbcf39f7fd7efd73fefb9feffdf7fffdfcffddfb7afe7faffdffff9ffff7fefffffbfffeffddffff7ffeffffbfff7ffffffffffffffffff77ffffffffbffffffffbffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 19548 0x8000000000000000000000000000000000000000000000000000000040000000000000001000000008000000000002000000000001000080008080800000400000000400400044484028220000063102000a090900810c8080008600400000a8200000c05040404020202020000011111000000880000004000040820200204000200000400000000028000000003490100000101940000024a0140002000220c100010a6aa49280b3a398a301e0b0a9bf8afbfedeeffdf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH147 : gridH147.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R147
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need147 : Fin 14 → ℕ := ![3575, 11, 6237, 1, 1, 691200, 1, 1, 27, 7, 25, 891, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base147 : Fin 14 → ℕ := ![3575, 4158, 12474, 1, 1, 691200, 1, 1, 378, 378, 9450, 12474, 4158, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels147 : Panels := ⟨1, 378, 737805, [], subDigits 0x4 22936 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x3ff3f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1951, 1952, 1953, 1954, 1955, 1956, 1959, 1960, 1961, 1962, 1963]), (0xc0effffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffff, [1952, 1953, 1954, 1955, 1956, 1957, 1959, 1960, 1961, 1962, 1963]), (0x20000000000000000000000000000000000, [1952, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs147 :
    Inputs 5443200000 840 355 1620000 5676778 3 1 need147 base147 gridL147 gridH147 panels147 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows147 : panels147.ok gridL147.out gridH147.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected147 : Needed14_147 :=
  bands doneL147 doneH147 inputs147 rows147
    (xs := needed14_147) (by decide +kernel)

end SunCheck14
end

-- Raster14R148
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL148 : Grid := ⟨5, 787, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 174, 188, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 349, 359, 377, 383, 399, 404, 447, 479, 503, 524, 539, 559, 566, 575, 599, 647, 674, 699, 719]), [(2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 413, 441, 497, 518, 553, 560, 623, 665, 693, 749]), (0, [0, 8, 9, 11, 17, 25, 28, 33, 38, 47, 57, 73, 101, 105, 121, 153, 155, 173, 203, 233, 236, 249, 273, 308, 313, 317, 329, 353, 371, 377, 398, 425, 441, 473, 479, 497, 505, 533, 553, 560, 569, 623, 633, 641, 665, 713, 749, 761]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 89, 95, 104, 107, 111, 119, 134, 139, 143, 159, 161, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 287, 314, 319, 335, 359, 404, 431, 447, 511, 539, 575, 647])], 0x400000000000000000000000000000000000002000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000002000010000000000000000080000000000000000000000000000000000020100040840c001040900041344044705014109a1330c80c444267a0430d06482c40c04547cf28a28200204808a00223ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff155fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffdfefffbf7bf3ffefbf6fffbecbbfbb8fafebef6deccf37f3bbbd985fbcf2f9b7d3bf3fbab830d75d7dffdfb7f75ffddceaa00000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL148 : gridL148.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH148 : Grid := ⟨11, 1306, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 71, 79, 83, 89, 95, 104, 111, 119, 125, 139, 159, 167, 179, 191, 209, 223, 251, 287, 314, 319, 335, 359, 383, 447, 479, 559, 639, 719, 839]), [(0, [0, 11, 22, 33, 44, 869, 979, 1045, 1144, 1221]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023]), (11, [0, 11, 22, 33, 121, 759, 781, 869, 979, 1045, 1144, 1221]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 100, 155, 235, 310, 355, 715]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 79, 111, 127, 139, 159, 255, 279, 319, 447, 559, 639, 1119])], subDigits 0xeb7dfe75fdef7bcdfffdff7bffffffdffffffffbfffffffffffffffdfef7fffffbffffffffffffff7dfffffffffffffffffffffffffffffffffffffffff8 13516 0x80000100000000000200000800008021400105000051010104314846118e6958671ae631e00000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH148 : gridH148.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R148
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need148 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 27, 7, 1, 691200, 1, 1, 891, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base148 : Fin 14 → ℕ := ![146432, 5940, 17820, 2700, 7, 540, 7, 1, 691200, 1, 540, 17820, 5940, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels148 : Panels := ⟨1, 540, 708412, [], subDigits 0x8 15324 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xeaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1311, 1312, 1313, 1315]), (0x1557ffffffffffbffffffffffffffffffffffffdfefffbf7bf3ffefbf6fffbecbbfbb8fafebef65eccf37f33bbd985fbcf2f9b7d3bf3fbab830d75d7cffdfb7f75ffddc, [1312, 1313, 1314, 1315]), (0x800000000000000000000000000000000000000000000000000000000, [1312, 1313, 1314, 1316]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000100000000000000, [1312, 1314, 1315, 1317]), (0x80000000000000000000000000000000000020100040840c00104090004134404470501010921330c80c444267a0430d06482c40c04545cf08a28200204808a00223, [1313, 1314, 1315, 1316]), (0x4000000000000000000000000000000000000020000000000000000000000, [1313, 1315, 1316, 1318]), (0x20000000000000000000, [1314, 1315, 1316, 1317])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs148 :
    Inputs 5443200000 840 232 1620000 6180067 4 1 need148 base148 gridL148 gridH148 panels148 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows148 : panels148.ok gridL148.out gridH148.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected148 : Needed14_148 :=
  bands doneL148 doneH148 inputs148 rows148
    (xs := needed14_148) (by decide +kernel)

end SunCheck14
end

-- Raster14R149
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL149 : Grid := ⟨11, 1125, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 79, 80, 95, 104, 107, 111, 119, 127, 134, 139, 159, 188, 223, 239, 242, 251, 255, 279, 319, 404, 447, 485, 559, 629, 639]), [(0, [0, 143, 286, 429, 572, 715, 858]), (8, [0, 25, 50, 75, 125, 150, 175, 200, 275, 325, 425, 500, 575, 650, 875]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 264, 341, 583]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 165, 187, 264, 319, 385, 451, 484, 517, 539, 583, 605, 693]), (5, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 308, 343, 371, 441, 553])], subDigits 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 9504 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL149 : gridL149.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH149 : Grid := ⟨11, 1498, (9, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 216, 243, 279, 306, 351, 441, 495, 621, 711, 891, 999, 1251, 1431]), [(0, [0, 99, 297, 396, 594, 693, 891, 1287]), (5, [0, 32, 64, 96, 224, 320, 384, 544]), (11, [0, 77, 154, 308, 385, 539, 616, 693, 847, 1078, 1155]), (2, [0, 25, 50, 75, 125, 150, 175, 200, 275, 325, 425, 500, 575, 675, 775, 1025]), (3, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711]), (6, [0, 3, 9, 12, 18, 21, 27, 39, 45, 57, 72, 81, 102, 117, 147, 165, 207, 237, 297, 333, 417])], addDigits 0x8240249009040208008048208209240240040241249241048240248248249241209048249241201249208049049049249209041248241248249249041249209049248249249241241249248249249249049248249249209248209241249249248249249249249249249249249249249241249049249249249249249249249249249249249249249249249241249240209249049049049249249249249209240049249049209249249249249249249249241249249249249249249049249249241248249249249249249249249241249249049249209249249249249249249049209249249249049249249249249248249249249249249249249249249249249249249248209249249249249249249249249249249249249249249249249249249248249249249249249249249249249249249249249249249248249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249049249249249249249249209249249249049249049209249249249249249249249049249241249241249249249249001249209249241249249249248249241049248201248041249249009249209248201248248249248209209249249248249048041049041201201241240048040048009008001241208240200009048209001001000200240041 1856 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH149 : gridH149.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R149
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need149 : Fin 14 → ℕ := ![143, 2673, 11, 25, 243, 7, 256, 81, 25, 1, 243, 11, 77, 868725]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base149 : Fin 14 → ℕ := ![143, 42768, 11, 10800, 3888, 7, 6912, 1296, 25, 1, 3888, 11, 33264, 868725]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels149 : Panels := ⟨1, 432, 647136, [], subDigits 0x8 16108 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff, [1502, 1503, 1504, 1505, 1506, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519]), (0x2000000000000000000000000000000, [1502, 1504, 1505, 1506, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1521])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs149 :
    Inputs 5443200000 840 2 1620000 11873124 0 1 need149 base149 gridL149 gridH149 panels149 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows149 : panels149.ok gridL149.out gridH149.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected149 : Needed14_149 :=
  bands doneL149 doneH149 inputs149 rows149
    (xs := needed14_149) (by decide +kernel)

end SunCheck14
end

-- Raster14R150
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL150 : Grid := ⟨8, 1267, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 20, 23, 24, 27, 31, 34, 35, 39, 44, 47, 55, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 149, 159, 161, 179, 188, 191, 199, 215, 224, 239, 242, 255, 279, 287, 299, 314, 319, 323, 359, 383, 399, 404, 419, 431, 449, 479, 485, 503, 511, 539, 559, 566, 575, 599, 629, 639, 699, 719, 755, 767, 799, 809, 839, 895, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199]), [(5, [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 24, 39, 49, 53]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 165, 264, 297, 374, 429, 451, 484, 517, 605, 649, 682, 693, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (6, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 518, 553, 623, 665, 693, 749, 833, 889, 938, 1001, 1043]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 53, 59, 62, 63, 69, 71, 74, 83, 99, 104, 125, 134, 143, 149, 174, 319])], subDigits 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000002 7860 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL150 : gridL150.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH150 : Grid := ⟨10, 1667, (1, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 511, 575, 671, 767, 895, 1007, 1023, 1151, 1343, 1535]), [(9, [0, 99, 297, 396, 594, 693, 891, 1287, 1485]), (10, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287, 1573]), (0, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711, 999, 1143, 1251, 1431]), (3, [0, 3, 9, 12, 18, 21, 27, 39, 45, 57, 81, 93, 102, 117, 165, 189, 207, 237, 333, 381, 417, 477, 669, 765, 837, 957, 1341]), (8, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 154, 165, 209, 220, 253, 297, 319, 341, 374, 429, 451, 517, 605, 649, 693, 759, 869, 913, 1045, 1144, 1221, 1309, 1397])], addDigits 0x8200009040010010002002000800000084000020040044300040828208048250219058640112c805280a00a4424001442100d0c0611491c80ac629081651638cd9ee1cb35f0dd322594ae541401cb84908a0852092182c32db798f59e5b9674bad7d3badc68f79e19534cfbbf7cfac56fff9eb5da6b65fc7ceb3f5fe7defbdf7fffdf9afb6f77cffeffdffb3fcfbffbffcbffdfeaf7dbff5e7b7dfeff7ffdff9efbeffcdffeffef5e9dffbd7edf9fdbdf9bffeffddfff7fdfffaff5f9ffdaffffbfffffffffffdbffff7befffef7effffffffffffffffdffffeffffffbfffbffbfffdfff7ffffffffffffff6ffffffddffffffe7ffffffff7fefdfffff7ffffff77ffff7fffffaffffffffff7fbffffefffbfbfffffefffffffffffffbfff7fffffffffffbffbfffffffffffffffffffff7fdfffefffffffffffffdffffffbff7f7fffffffbfffdffbfffffffffffffffafffffffffffffffffdb7fffffffffffffffbffffbffffffffffffffeffffffeffffefffffffffffffbfffef7ffffffffffeffffbffffffffffffffffeffeffffdfefbfffffbffffeffffffeefeffdeffffffffffbffffffffffffffffffffffffefbfffffffffeffbffffff7bffbeffffbffffffeffffffffffffbefffffffffff3fffffffffffffffeffffffffefeffffffffffffffffffffffffefbf7fffffffffff7effffff77fffffffffffffffffffffffffffffdfefffffffffffffffffff7ffbffffffbffffff3ffffefffffffffdfffffbffefffffffffffffffffff7ffebffffffffffffffffffffffffbfbf7dffffffffffffffffffe7fffffffffffffffdeefffffffffffffeffbfffeffbffeffafbefffffffbfffff7ffeef7df7fdfffffffffdffffefbfffe3fffbfffffeff7ffdf7bfbbfafb3efafffff7ffbff3fbffffcfbffffffffffdbefbf74fff7bfdffffff6fffdfdfefeff7fdbdbfbfff9ffbff77edbfffffdfffffffbfff7ecbffdef1f7bffffff6bfeffafd7df7f3fdff7ffffffbfff1febfffdeffbfffffffff7f7ff7ffffdefffb7effda7fff2ffdffebf2ffbfffffffebdffbfaffbfbffbfff7ffefdefdfedfffffffeffffe3ff7ff7fef9ffffffbdffffefffffbfff7fefffefffffffffdeffefff7bbfffff3d7fffbddfff7f77ffffdbffffefffffdcfd3fafdfbbdf7fe7fbff7ffe7fe5fdfbfffeffeffbffefef7ffffcfdffbf7dfbfbffb7fdfdddfbf7fffffff7fbfffffbbbfdffffff7fdffdfffffffffbbfffe3ffff7fffffff7f53f8fe5ffffbfffeeffdfff7effbffef7f77fefdffffffbfefffb7dbffffeffdfffffffef9fdffff2dbffdf7fffffd7ffffdedff7fb9da7fdfffbfffb77eff7dd9bfff767bfffaf7fdedcdbfefdfd7ffe7bffffffeffdff6ff77ffdfbf7ff9be6febb3dffbfffffbaff8dfbfbebd7c1bbffffbf5fefdefb5e35c0f9c69bf75feff9f89b1fc9ba759af3d3fbbcef677fddeedb7bffddeb7eff37cfbbf93f1fe77e8ac7ffb9efebf96faeaf539fdb6fedfbab5f2f2d27d4cb9b5bf9ff7f673fb9e59a7f01ea6d5f3dcf6ac9f98c729ad16addefbcf8af96f9f7ac33a87f3d2decffd7bb9bc679d22ecfb977cfddafefbedd96732f52d0619dfebdd7a71ff8cf618c3b9de63f3d3fdf11e05d082befe337fbabfb935e38881d0ab9b6beec758ffa0b4b31006b9cbe9fb805a639a33051ad7ebbe7dddfea63e869c32135f5d70f2198f77ff96d2ee4c1b77eec06baddb2f68fe5d88776abe5dfdbb3cf38c7849901b6bde31e89ae16bdf4b993fe6cb9e172be1553c329ce700e12fb7f772773b0ba80232b45f6ffc775ebbcc7b7355f05c17ebdf4c2ab050e49e735c53d26e3a0e255cab2eaa6443807f7a43cd7b8b17f2bf78046a7e6bc6c23a8730c679a2611f4a6bfc6d8d22a57e88f1cf20c17c1f43abec586bb99004c4e82b4eb86710cb3d36aba9955daf60302982b963bc13e585d929a62be390522a3620e622c8bd1c81202420a5222825dcdeabc0703409c13a4058024b086fbaab2c81d03d9093182262ad8a1641246a098e5542244a6542b1ec274aeb0365783c58e3c636bb968062aaa8298c2198c424886b1198301b0b86986f8cf3b8592b2406a269032a0da380e22f2146a1b12436867d92b71228e028446a28e675c9e27cf045600c0ea941c290355e038d1980030041e0bf832486c149a9d08e80a08d80942480f90d15d0b592b003a1b809000f20a2520888b18e144008072188334a6f12972f23682501a82a17285186104505000480100ca1286c03a0f80500a1100253a4487a02cd3d08804200104c51810000d037230022000b6901087012223d0429042a09430a412c00036920000408292842020000400d04b0840020250020c000a82000100800a2000000a000152c824005029120000004010225020000835024000000022114040024022804000020204020100000620080000000042a048201060c014000400000c142080000400100000084040000080200822910110000902c00800028000020000140861004004065000200200184628100000920000040440804c2300280088402008800222c4225048800261000000040098200101000004001040040050088020200040a002012084002100000000500000002010c020004200000100004000005104000800080020100000000004000080100000100000004000000000420000000400004000000400004000000000001000100000000104000000000500000000000000800000004000000004004 564 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH150 : gridH150.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R150
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need150 : Fin 14 → ℕ := ![34749, 78848, 11, 243, 5, 1, 81, 1, 7, 1244160, 1, 11, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base150 : Fin 14 → ℕ := ![34749, 78848, 11, 1215, 135, 1, 405, 1, 7, 1244160, 1, 1485, 13365, 19305]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels150 : Panels := ⟨1, 135, 677669, [], subDigits 0x8 21476 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7fffffffffffffffffffffffffffffffff, [5021, 5022, 5023, 5024, 5025, 5026, 5027, 5028, 5029, 5030, 5031, 5032, 5034, 5035, 5037, 5038, 5039, 5040, 5041, 5042, 5045, 5046, 5048, 5049, 5051, 5052, 5053, 5055, 5056, 5059, 5060, 5061, 5062, 5063, 5064, 5065, 5066, 5067, 5068, 5069, 5070, 5071, 5072, 5073, 5074, 5075, 5076, 5077, 5079, 5080, 5081, 5083, 5084, 5086, 5087, 5088, 5089, 5090, 5091])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs150 :
    Inputs 5443200000 840 111 1620000 11710683 2 3 need150 base150 gridL150 gridH150 panels150 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows150 : panels150.ok gridL150.out gridH150.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected150 : Needed14_150 :=
  bands doneL150 doneH150 inputs150 rows150
    (xs := needed14_150) (by decide +kernel)

end SunCheck14
end

-- Raster14R151
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL151 : Grid := ⟨13, 1295, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 899, 944, 959, 971, 1049, 1119, 1133, 1151, 1214, 1259]), [(2, [0, 891]), (11, [0, 891]), (13, [0, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 959, 1007, 1079, 1119, 1133, 1151, 1199, 1259, 1279]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1119, 1133, 1199])], addDigits 0x10110010010010440004100000050001401035301300213180301190318210b4c10120900931838120901b80811102910300c8c105905c0010438081080411184403591100080000190102000841000011084500481002400605001040401401040205008001001031428041100041101221001000100040000004000410008000500000200010409500001000200000040012002001012081001010418002450050002011011411c22490d924964b30c2e3a0da99ec9b99b89a9fad9b3d29faf96cf8fb2cbe8bacca99ae9ecb6e9ecbad9acfadbae96e9eebeebad9faabfb3ebeabfeffcbbfea9daafee9efbfef6e9afb7fe9bfbe8ebefe3adbedaea22bbca2eaae8b0eaef228e04a009290000442b000480092404400002081930c10502070004240838424830800000e5540c204040800020000000044080400484000400804004c0944040010086040480448080048052018004002000000440000280a85000c020886d728210020000900000000000280080000000000000480000400000020804000000820400800000000000000820000000000000020000002080002000080000000000000000804000004000000000000000000400800000004400020000404000c008001000000800000800000000000020000000000000000800000000000000000200000000000000000422020000400000000100800020404804100000024001000000210000000800a008002000000008002040042000000000000008000000002800c0020208a000082a34a00088a02888b10000084000086a028a028280a0800b040208aa028008aa086004000000c8200010020000002000010000088086020400000024004104000021500802800834520000094106020b30004004020c30c24d26d06d320b44f2c141025a6017426406060622083c2000a8012045340640304b1412004902064404060024006900115104106004100614104010010400402000114001000012400000000400000002000020100400000000020400000000000000000000000000000400100000000020100000040000000000100000000003044000000004000000000000000000000000000000000000010000000000000000000000000002100001200000000000100000000800000000000000000000000000040000000000000000081009800000000200201000009001000000000000091000208001040040040000001000001000001080101021000000000000000000000001000800810000000000000d02800000000000000080000002800004024000002009000008800000000000002100008000000020040000008000810008000000000000000000000020000002840000000010000000008000000000000000000200000000000000000000000000000000008000008000000000000000000000040000000004000000000200000000000000000000000110000000000400000100000011000040010000100010000000000000000000000000000000100000002104010000000000040011040400400000000000110040150110008000010012000084100001100010000100044040440104000540906000c0040010010010600001000011010010010081410002000040004100000004001000000004095000000000000000400000000010120800010104100004000500060110014104200909024144b30004020d210c40110b080930d183821f05044409304a483080a000e144342860009088fada6e86214ca4ebad8f026fc0ca6aa5eff43b7829d2a7ee169eccb6a82ebfda8bb9ec6be0c0695edae222b9c8240ac8b8a86d22822008820200008210000000a0000000020010060000420420c0200080040000080000000002080000000050040082490082003402400480002000003000000002004002000008010000000040020200009802800001090020010002060400c438c00f24c0453209c4f241414242601640040600042208a00000091020012c06443860051200511a22000481880c10a0102100002028008004100a6102010c00502000b060000320104800802604152c00640182a280245811004015001000080801081010008c12080110001000012086004042010c0001401008004042201001401020002100000183001000004100000000044040454040000410000040000405580000000200041048000002001010088061050450400400052002011001410080c0260a418090008092c4050008117010a00018f288b0404040020209210a00a20a0c12b00db08a50c88cda8e9c26326cbab208120a9802aaa12660282082c420ca0012a82f048a07804261a26a05f40b0292fbe93c40213a0a4824801c34f25524d0fd320944f8d31922d2f21e60240600cc02086800801000b4c114164834428e1800c1020249260000240030000140000030800014110048000384014020001043400100526100000004010000002000040814000080800001421000400902000020c02008072842400012808c90c1e000303000982a40d24040910005000020028922d49970110901f31d0cf8146c8e5050ef0aa103a402046860a694c530482832b04e050347241469b4d611018c0135564002020810020022820905024050100004120004020014010900134900020104800140141920120820a000009201000008 464 0x2455f0ff1d4111000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL151 : gridL151.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH151 : Grid := ⟨11, 1625, (0, [0, 11, 22, 33, 44, 55, 66, 88, 99, 121, 143, 154, 209, 220, 264, 297, 374, 385, 451, 539, 583, 649, 759, 880, 913, 979, 1089, 1144, 1177, 1375]), [(5, [0, 14, 28, 56, 98, 168, 182, 308, 518]), (4, [0, 9, 27, 36, 54, 81, 117, 171, 216, 243, 306, 441]), (7, [0, 9, 27, 36, 54, 81, 117, 171, 216, 243, 306, 441, 891, 1251]), (3, [0, 5, 10, 15, 25, 30, 40, 55, 65, 85, 100, 130, 135, 175, 205, 265, 400]), (11, [0, 11, 22, 33, 44, 55, 66, 88, 99, 121, 143, 154, 913, 979, 1089, 1144, 1177, 1375, 1474]), (8, [0, 5, 10, 15, 25, 30, 40, 55, 65, 85, 100, 130, 135, 175, 205, 265, 310, 400, 415, 535, 625, 940, 1255])], subDigits 0x31f38fffe7e33dedf7fffbffcf7efff7bff7e3bf7bbeeffffdfe7fbcf3df7f7bf6bfbcffffcfbffff7fadbffdaeffbf367fff77fff77ffeffb69fffffb7dd77ffbfffff5bffdbffaedfbffffff5fffffff7fbfffffffffff3fffdfbffffffeffffbfdfffffbffff7fffeffeb6bfdfebfffffffffffe7ffffffffbfbbf7ff3ffff7fffff7fffff6f77fff7f7ffffbfffffbfffffffffffffffffffff8 15712 0x4000000000000100000000000004000000000000000000000004000100800800000004000000100000000000000100000000000000800000004000800800004000020000824800104020000900820004904000024000100040028004920120800800260920020024120105044000d2028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH151 : gridH151.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R151
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need151 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 27, 1792, 1, 27, 5, 1, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base151 : Fin 14 → ℕ := ![143, 8448, 891, 1, 3840, 6912, 5376, 1, 6912, 3840, 1, 891, 8448, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels151 : Panels := ⟨1, 768, 1248000, [], subDigits 0x1 18584 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x10000000000000, [1625, 1626, 1628, 1639]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1626, 1634, 1643]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1628, 1638]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1629, 1638]), (0x100000000, [1625, 1627, 1634, 1645]), (0x24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1635, 1638]), (0x8000000000000000, [1625, 1627, 1635, 1645]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000, [1625, 1627, 1636, 1643]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1637, 1644]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1639, 1643]), (0x401000011000000000080000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040200a080000000000, [1625, 1628, 1632, 1643]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1628, 1633, 1638]), (0x4000000004000000000, [1625, 1628, 1639, 1641]), (0x40000000000000000000000000000000000000000000000000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000, [1625, 1628, 1639, 1643]), (0x800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1629, 1630, 1638]), (0x20000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1629, 1631, 1638]), (0x10000004100000000010000100000000000104000140100000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040005000001000000, [1625, 1629, 1633, 1644]), (0x100000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110040150010000000, [1625, 1630, 1634, 1645]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1631, 1638, 1642]), (0x100000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1632, 1635, 1643]), (0x800000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1632, 1639, 1643]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1635, 1639, 1643]), (0x20000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000, [1625, 1642, 1644]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1628, 1638]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1629, 1638]), (0x4000000000000000000000000, [1626, 1627, 1629, 1640]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1634, 1643]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1635, 1638]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000001080000001000000000000000000000000000000010000000000000000000000000000000000000002000000, [1626, 1627, 1636, 1643]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1638, 1642]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1638, 1645]), (0x400000000000004000000000000000000000000004000000000000000000000, [1626, 1628, 1629, 1639]), (0x800, [1626, 1628, 1630, 1639]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1628, 1630, 1644]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000, [1626, 1628, 1631, 1638]), (0x400000000002000000000000000000100000100000400000000000000000000020000000100800d20c042000248a0000020a800220000460202000c0204800128006000207000021a0420000080010420000000000000020000000, [1626, 1628, 1632, 1643]), (0x4000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1628, 1633, 1644]), (0x800000000000000000000000000000000000000000000000000, [1626, 1628, 1636, 1640]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000800004, [1626, 1628, 1636, 1643]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1628, 1637, 1644]), (0x100000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000, [1626, 1628, 1638, 1645]), (0x1000a00000100080000000000001000000000000000000800000000000000000000800000000000000800000000000800000000000200000000000004000000000000000000000000000000000000000, [1626, 1628, 1643]), (0x4004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1629, 1631, 1638]), (0x10000000080000001000000000000040040400000000000000000400000000100002000010000010000000000010000000000400041000000040000000000040110000000000000004000000000101000000101040000000000000000000101, [1626, 1629, 1633, 1644]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000, [1626, 1629, 1636, 1643]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1629, 1640, 1642]), (0x4000000000000000000000000000000000000, [1626, 1630, 1632, 1642]), (0x10000000000400000000000010000000010000100010000000000000000000000000000000100000002000000000000000040010040000000000000000000000000000000000, [1626, 1630, 1634, 1645]), (0x2004000000000000000000020000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000, [1626, 1630, 1638]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1630, 1641, 1643]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1632, 1635, 1643]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000, [1626, 1632, 1639, 1643]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1633, 1644, 1645]), (0x800000000002000002800000000800880810000000000002a00820000800000000000008802800820000000000000c8000000000000002000000000080086000000000020004000000020100000800000000000000002020800000000020000, [1626, 1639, 1643]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1640, 1641, 1643]), (0x40001001000001000000000000000008000100000200000000000000000800100001000004000000000001040000000000000000000000000000, [1626, 1643, 1645]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1631, 1643]), (0x800000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1635, 1638]), (0x8000000000000000000000000000000000000000000008000000000000000001000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1636, 1643]), (0x800000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1638, 1640]), (0x1000000000000000000000000000000000000000000000000208000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000, [1627, 1628, 1639, 1643]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1643, 1644]), (0x100000000000000000000000000000000000000000100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100040, [1627, 1629, 1633, 1644]), (0x10000000000000001000000000000000000000000000000000000, [1627, 1630, 1634, 1645]), (0xc00524c045320944f0410102426016400406000402082000000000200104064030400410004102020004000004002000010000002000000410004000010400402000104000000010400000000400000000000000000400000000000000000000, [1627, 1630, 1638]), (0x800000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1631, 1633, 1643]), (0x200000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1631, 1639]), (0x200000000000000000000000000000000000000000000000000000000, [1627, 1632, 1635, 1643]), (0x200000000000000000200000000000000000000000000000, [1627, 1632, 1640, 1643]), (0x100000000000000000000000000000000000000000000000000000000, [1627, 1634, 1644]), (0x8000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1635, 1639, 1643]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1635, 1643]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000, [1627, 1637, 1638]), (0x8000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1639, 1643, 1644]), (0x8000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1639, 1643, 1645]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000020001000000000000000000000000000000000000000000000000000000000000000000, [1627, 1640, 1644]), (0x100000009000000000000800800000000000004800004000000000040000000004008000000000000000000000000000000000000000000000000800000000000000000040000040000000000000000000000000000000000000000040000000, [1627, 1641, 1643]), (0x8000000000000000200000000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1629, 1639, 1643]), (0x80000000000000000000000000000080000000000000080000002000000010082000008088080080000000002008000000000a2102000800000000800000002000080080020000280040010282802018000000000000000000, [1628, 1630, 1632, 1643]), (0x4000000000000000000000000000000, [1628, 1630, 1639, 1641]), (0x200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000, [1628, 1630, 1639, 1643]), (0x1000000000000000000000000000020000000000000000000000000000000000000000000000020000000020000000000000000020000000000000020000080000000000000000000080000000000000000000000000000000, [1628, 1631, 1632, 1643]), (0x800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1631, 1633, 1643]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1631, 1635, 1638]), (0x800000000000000000000, [1628, 1631, 1637, 1644]), (0x80020000800000000080000000000010000000400000400000000000000000000000020000000000400400000000000010020000000000000000000000020000000000000100000000400002000010020000010100000100000004000430, [1628, 1631, 1639]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1632, 1635, 1643]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1632, 1639, 1643]), (0x800000000, [1628, 1632, 1640]), (0x800000000000000000000000000000000000000000000000000000000000000000200000000000000000000000, [1628, 1632, 1640, 1643]), (0x40000000000000000000000000000000000000000000000000000000000000000000001000040000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000, [1628, 1634, 1636, 1643]), (0x10000000000000000000000000000000002000000000010000000000000000000000000000000000000000000000000000000000000008000000000000000000000, [1628, 1635, 1645]), (0x800000000000000000000000000000000000000000000000, [1628, 1636, 1640, 1643]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1640, 1641, 1643]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1640, 1644, 1645]), (0x8000200000000000008000040000000000000000000000000000000000000000000004100000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000, [1628, 1642, 1644]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1629, 1630, 1631, 1638]), (0x40000000000000000000, [1629, 1630, 1641, 1645]), (0x20000000000000000000000000000000000000000000000000000, [1629, 1630, 1643, 1644]), (0x100000000000000000000000000000000000000000000040000000000000000000000000000008000000000000000000000200000000, [1629, 1631, 1633, 1644]), (0x200000000000000000000000000000000000000, [1629, 1631, 1643, 1644]), (0x400000000000000000404000000000000000000000000000000000000800000000000000004000000000000000000000000000, [1629, 1632, 1640]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1629, 1635, 1639, 1643]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1629, 1636, 1639, 1643]), (0x100000000000000000000000000000000000000000000000, [1629, 1637, 1645]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1629, 1639, 1640]), (0x40000000000000000000000000000000000000000000000000001000000000000008000000000000000000000000000000002000000000000000200000000000, [1629, 1643, 1645]), (0x800000000000000000000000000000000000000000000000000000008000000000000000000000000008, [1630, 1631, 1641, 1643]), (0x200000000000000000000000000000000000000000000000000000000000, [1630, 1632, 1640, 1643]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1630, 1635, 1639, 1643]), (0x200000000000000000000000000000000000000000, [1630, 1637, 1640, 1644]), (0x2000000000000000000000000000000040000000400002000000400000000000000000000000000000000004100000000000000000000000010000000000000000000000000000000000000000000000000000000000000000400000000, [1631, 1633, 1638]), (0x8000, [1631, 1634, 1641, 1645]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1631, 1635, 1643]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000, [1631, 1636, 1641, 1643]), (0x4000, [1631, 1641, 1642]), (0x200000000000000000, [1631, 1642, 1644]), (0x4000000000000000000000000400000000000000000000000000000, [1632, 1634, 1639]), (0x420090900004423000400092004400002080930c10102070004040830424830800000e14404204000800020000000004080400484000400804004c0940040010086040480448080048052018000002000000440000280880000c020886d2282, [1632, 1642, 1643]), (0x1000001000000000000000000000000000000520020020108000109030021004800000900131828120100100800102800300888104801c000001808000001000400009000000000, [1632, 1643, 1645]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1633, 1637, 1645]), (0x800000000000000000000000000000200000000000000000000000000000000, [1633, 1643, 1644]), (0x80001000000000200001000008001000000000000091000000000040000040000000000001000000000100000000000000000000000000001000000000000000000000002000000000000000000000000000000, [1636, 1638, 1643]), (0x800000000000000000000000000000000, [1636, 1639, 1640, 1643]), (0x400000000000020000000000000000000000000000003040000000000000000000000000000000000000000000000010000000000000000000000000000000001000000000000100000000000000000000000000000, [1637, 1639, 1644]), (0x100000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1637, 1642, 1644]), (0x400020000000000000100000000000004100000000000000000010000000000000000000000000000000000000000000000000000000000, [1638, 1640, 1645]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1638, 1643, 1645]), (0x2000000000000000000000000000000208000000008000000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000, [1639, 1641, 1643]), (0x200000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000, [1641, 1643, 1645])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs151 :
    Inputs 5443200000 840 106 1296000 306472 0 1 need151 base151 gridL151 gridH151 panels151 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows151 : panels151.ok gridL151.out gridH151.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected151 : Needed14_151 :=
  bands doneL151 doneH151 inputs151 rows151
    (xs := needed14_151) (by decide +kernel)

end SunCheck14
end

-- Raster14R152
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL152 : Grid := ⟨10, 1152, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 107, 119, 125, 127, 134, 139, 143, 149, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 239, 242, 251, 255, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863]), [(6, [0, 512, 1024]), (0, [0, 143, 286, 429, 572, 715, 858, 1001]), (7, [0, 1, 2, 3, 4, 6, 7, 9, 14, 24, 35, 44, 47, 53, 69, 74, 80, 104]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 20, 26, 31, 35, 47, 55, 59, 62, 63, 69, 80, 89, 107, 125, 127, 134, 143, 159, 167, 179, 188, 191, 209, 215, 223, 255, 269, 319, 335, 359, 377, 383, 404, 431, 447, 511, 559, 647]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 26, 27, 29, 31, 34, 39, 44, 47, 55, 59, 62, 63, 69, 71, 79, 95, 107, 111, 119, 125, 127, 139, 159, 161, 188, 191, 223, 251, 255, 279, 319, 404, 419, 431, 447, 503, 511, 559, 566, 639, 671, 809, 895, 959])], subDigits 0x4 9448 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL152 : gridL152.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH152 : Grid := ⟨11, 1267, (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), [(7, [0, 5, 15, 35, 75, 155, 315, 635]), (1, [0, 33, 99, 132, 231, 297, 495, 627, 1023]), (10, [0, 33, 99, 132, 231, 297, 495, 627, 1023]), (4, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 511, 639]), (2, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045])], subDigits 0x41561282380c05918461045029102371b72190ba51da52503a654cb39763d455c3b5daabc1daef4de3f77996d1bf1541f84109d548188521af6493d05992d142dd7b746f34a1be2d3477e7bd9c797bdcef7dffcfbfcd77cffffb7ffb79fffffbfedddff6feffefdffffff7ffffeffbffffcf79ff6feff77edeffff9fc7f5efcef9ffff77ed7ffff3fdfffff3eefffebb7efff6fdffddfebe7ff7f7fe3f6bfbfe9fffbffbeffdffffffeafafbfdfffef7ef67fff7cff7fff3fffd7ffbdf77fffeeffffbfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffffeffffeffffffffffffffbffffffbffffffffffffffffffbffffffffbfffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbffffffeffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 8444 0x1000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000040000000000000004000000008200000040000000200040000000000000000000000080000000000004000000010250000000400010001010000100400000002000046600208020400002001000000440400880203602041042052028114680a0040a0840002488620280400843402005108814042905980220830e5209041e4dac907644b442e1450863808a047b006318ebc0b048a98e8aa3a4720de25a2132b0febdfc18324a3aaee03daeb5274739e8bbdbbef4ed4f0cfee3b6ba6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH152 : gridH152.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R152
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need152 : Fin 14 → ℕ := ![143, 77, 891, 25, 1, 27, 256, 1, 4725, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base152 : Fin 14 → ℕ := ![143, 10395, 31185, 4725, 1, 945, 256, 1, 4725, 1, 1, 31185, 10395, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels152 : Panels := ⟨1, 945, 1197315, [], subDigits 0x8 14276 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1268, 1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs152 :
    Inputs 5443200000 840 202 1296000 645281 0 1 need152 base152 gridL152 gridH152 panels152 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows152 : panels152.ok gridL152.out gridH152.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected152 : Needed14_152 :=
  bands doneL152 doneH152 inputs152 rows152
    (xs := needed14_152) (by decide +kernel)

end SunCheck14
end

-- Raster14R153
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL153 : Grid := ⟨12, 1063, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 399, 404, 431, 447, 449, 485, 503, 511, 524, 539, 559, 575, 599, 639, 647, 674, 699, 755, 767, 799, 839, 863]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 143, 154, 165, 187, 209, 220, 253, 264, 286, 319, 341, 374, 385, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 83, 104, 107, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 224, 314]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 80, 89, 95, 99, 107, 111, 125, 127, 134, 139, 143, 159, 167, 174, 179, 188, 191, 199, 209, 215, 223, 239, 269, 279, 319, 399, 809])], subDigits 0x4004920496db6d34d96da69e4b6dbfedb7ffeff7ffeffffffff7ff7ffffffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffbbfbbffffffbbd6f9e7d53055b8576fafbff5eff6fdf7fb7d9fff75fffd57ff7f7b7b96de000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000000000000000000000000000000000044000000000000000000000008000000000000000000000008000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbbfffffffffffffffffffffff7fffffffffffffffffffffff7fffffbffb6de000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000000000000000000000000000000000044000000000000000000000008000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000800000800000000040000000000000100000800000000000000000040001044000000000000000100008008004040000800000001000008004004004921ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002 6496 0x40049217fffffffffffffefffbffffffbfffefffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfbbffffffbbd6f9e7d53055b8576fafbff5eff6fdf7fb7d9fff75fffd57ff7f7b7b96de496db6d34d96da69e4b6dbfedb7ffeff7ffeffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfbbffffffffd6f9e7d53055b8576fafbffdeff6fdf7fb7d9fff75fffd5fff7f7b7b96dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfffffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000000000000000000000000000000000044000000000000000000000008000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000100000800000000000000000040001044000000000000000100008008004040000800000001000008004004004920c96db6d34d96da79e4f6dbfedf7fffff7ffffffffffffff7ffffffffffffffffff7fffffffffffffffc00000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL153 : gridL153.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH153 : Grid := ⟨11, 1474, (7, [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 15, 19, 23, 24, 29, 31, 39, 47, 49, 59, 63, 74, 79, 95, 99, 119, 149, 159, 191, 199, 239, 299, 319, 399, 479, 599, 799]), [(0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (2, [0, 33, 99, 132, 231, 297, 495, 627, 1023]), (11, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (5, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399]), (9, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955, 1275]), (8, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399, 639, 799, 1279])], subDigits 0x2aedeeec50e2a548ec0aa62ba806c0aea8084ebaa629a8caec86aa88c69a86ace87febd6fddedfdd87fcfdd73595f7dd7f71b57fbdd7d597fdd956dfdd759fdf79de571df6795e879dc0f1dc17016d719c2dbb5e72378f5f777df964df75fc7d7df6f7f5f7ff77f6f57df75ffdf7dc7ffdd775defffffffefffeefefefffffffefbfff7fbbef7ebffdbd5f7b9a1d07ffd1d4155535b39a14151d7ef3b755a75fffffd97fffdfffff5fdffdffff77fdffff5f775ddffdde5ff5d07d4f77fbfffffcef77d675fef77cfffbfefb7feef7fc7ff3f765fc6bfdf67dffe7fbfd3fff7ef5f76ddfdbe6df7f7ff77dfff7dff7dedff7df7fddde7d3ddb79f7b79f77f7ffffdfff7ffffdfddfffffff9ef7feffffdfffbdfd7ddcfffdfdff5ffff7fff7fffffff77f7ffffffffffffffffd7fffffffff7f7fff7f77fffffffffffffffffffffffdffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffdf7ff7ffffffffddf7fffffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff8 11444 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000480000000000000001000000000000000000018000000000000000000000000000000000000000000000000000000000002000020080600082400010150500606f09450000001001101010100001050051014041040004040000000000000000000000000003704a80000080808888198000088aa0a8c8a239c2a1cbeff9f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH153 : gridH153.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R153
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need153 : Fin 14 → ℕ := ![1001, 11, 891, 1, 5120, 27, 1, 7, 27, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base153 : Fin 14 → ℕ := ![108108, 11, 24948, 1, 5120, 756, 1, 756, 756, 3780, 1, 24948, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels153 : Panels := ⟨1, 756, 1063, [], subDigits 0x2 15840 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x9b492496593492c30d849200904000004000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1, 2, 3, 4, 6, 8, 9, 11, 14, 15]), (0x400000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1, 2, 4, 8, 9, 11, 12, 13, 15, 16]), (0x40000000000000080020000002000080000080000000400000000000000000000000000000000000000000000000000000000000000000000000220220000000014830c1567d523d448282001080481040241300045000150004040421000, [2, 3, 4, 6, 7, 8, 9, 11, 14, 15]), (0x24b6db69a6cb6d34f25b6dff6dbfff7fbfff7fffffffbffbffffffffffffffffffbfffffbfffffffffdffffffffffffff7ffffbfffffffffffffddfdddffff7ddeb7cf3ea982adc2b37d79ffaf7db5efbf9becfffba7ffeabff9fbdbdcb6f, [2, 3, 4, 8, 9, 11, 14, 15, 17]), (0x2002490, [3, 4, 6, 7, 9, 11, 12, 15, 18]), (0x400000000000000000000000080000400000000000000000020000800000000000000000080004000002020000400000000800000002000000000, [3, 4, 8, 9, 11, 12, 14, 15, 17]), (0x22000000000000000000000004000000000000000000000004000000000000, [4, 5, 7, 8, 9, 11, 12, 13, 15, 16])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs153 :
    Inputs 5443200000 840 196 1296000 531001 1 0 need153 base153 gridL153 gridH153 panels153 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows153 : panels153.ok gridL153.out gridH153.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected153 : Needed14_153 :=
  bands doneL153 doneH153 inputs153 rows153
    (xs := needed14_153) (by decide +kernel)

end SunCheck14
end

-- Raster14R154
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL154 : Grid := ⟨10, 1426, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349, 1399]), [(10, [0, 1001]), (9, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1375]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 242, 251, 255, 269, 279, 287, 314, 319, 323, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 559, 566, 575, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1119, 1133, 1151, 1199, 1259, 1279, 1295, 1349, 1399])], addDigits 0x800000820000a48a20800028a20820a0c220804028220288000808028220208008802000000008248020020208244820800200008a4480400800c0048400088080080252a882020400022020804403fdff7fefdfdff5ffdf7ffffffff7fefdffdfffffffbdffdffffffdedfffffffb7fffffdd75df7f7fdf7fffdfdffdffdfffdfddfdffff76f7dd7fffdfffffffffdfffffffd9ffd7ffffff5bb7d7fffefffff7bf7fbff7ff7fffdffff7fffffffdaddf7dfdfffffddfdfffbbfe000000000800020000000800000800020002000800022020000002000820000880000802000020020080002022000020000002000000000822800020800000020802000000020800000020c800000000000000200808000208000200000000020000a20000000000020208000008028000800088000000000040218800068200820800820000001020800008020008a48a20800228220800a0c220a04028220288000908220220208008802028020008268820020200240828800300008a44a0400800c204a400088080080052a800020400022022804c03fdf77d6fdf5ff57ffb7ffffdffb7def5fb7ffdff7db5fdf5fff7ffeddf7ffdfbfdffff59559f7b7dd7f975975b3d9f5fbfd7595d77f574d3dd75d75d5fd75f0ddbdb7df75977d7ddf5d74b37d55d7cdf5975b17dbfd75b3d935977d37d7ff7d9ad577dfdf3f9fdd75d5793dc00000000000000000000000000080000002000002002 9368 0x8020000000000000000000000000008000200008000000000010000200008200000000008001000000004200000000000008000000020000000000000000000008100008000000000000000000000000000000000800008000100000000000000000000200000000000000000200000000000000000000000000020000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000200000000020000000820008000000204000000020000000000028000208200000000000220000800008000000800000000200801020a00808208000000000200200000000024000000000000200000000000000020000008000000000000000200000020000008000200000000000000200008000020000000000008008000000000000000000200000000000000000040000000000000000000000000000800000000a00200000000000000000200000000000200000020000000000000000000000008000008008000000200000020000028200200008820000000000008000020008000008000000000000208000020000200000200000000000040000000008000000020000000200801020200800208000020000000000000000204000000008000200000004200000208a20808020000200008200000020a00200008a0000000000002820c02024000024002820020084002220800020084880400080800020080c02000000522000020004022020004403fff77d7fd77ff577df7ff7fdffb7fe75fff97df75df5ff5dfff7fdefdf7ffff77dfff75975df7f7dd75df7df5f3ddf7fbfd7ddfd77ff76f7fd7ddfdf7ff77fdff7fdfff7db77dffdfdffdbb7df7ffcfffff5bb5fbff7ff3dfb7bfff77f7ff7fdad575dfdfbfffddfdf7fb3fc0200801020200a0024800802000820820484800000420228000802020000020480000022aa60840028860a60a40240000020a6a20808082c028800202020a0d024240208a40020200828b44822228200860a4a80400884806002882c020000025220820200060228a0a86421fdff7fefd7dff5ffdf7ff7fdfff7dffdffddfff7dfbddfdffff7fdfdf7dffff35ffff7dd75df5f7ddf7fffdfddfdffdfffdfddfdffff77f7dd7fffdfffffffffd7fdffffd9fdd7ffffff5bb7dffffffffff7bf5fb7f7ff7dffdffdf7fffffffdaddf5dfdfffffddfddfdb3fe0208829028200880040000020048000a04820208804a222a000802022820020c80000806204024020084806806406000000004a0800a002c00882882200000300c020200000a00020820904000820020860006220820040264028220000008220080a20004020008022a28200008028000800280008000020040010a00000200820800a20000021020800000020000820000008200000000200000804008000000008100000200000000000000000000008808000000000800000100000000000000004000840000808000000000000000000000000008000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL154 : gridL154.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH154 : Grid := ⟨9, 1324, (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799]), [(7, [0, 64, 128, 192, 256, 448, 640, 1088]), (3, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122]), (8, [0, 25, 50, 75, 125, 150, 175, 200, 275, 325, 375, 425, 500, 575, 675, 875, 1025, 1175]), (4, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 133, 161, 168, 203, 273, 343, 413, 518, 693, 833])], addDigits 0xfa4facefddbe12fc6d64ec766eade78727ee8f7e7f6dffffe3e7e7ed7ffbadafff32fff7ffefff8ff7b7fbfff373f9fbbdfd7fda5e7fffdcfdfbffdf7fff3fffdfdffeffffdffffefffff7ffffffffffffefffffff7fefffffffdffff7fffb7ffffffffffffffffff7fffffffffffffefffffff7f7ffdfff9ffdfffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffeffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffbffffdfffbffffffffdfffffd7fffefffffffffbfffffffffbfaffdfffbfdfdfffffffbf77f7ffffffffffffffffbf7faffffffbf7e7ef3ffff7fffdfffffffdfff7fdfbf5957f299ef7ab6fafb5fff9efffffefff5f79fdffbfff7fdf4fffefffdf7ffffffff7ffedfffbdfeffdbdffdf6bfaeffdff7f7f6f7fdfbe5bfbdbfffffddf5ffffff7faeffefff7bbdedfffd7afdfaf36dbdffff7f7fdaff7b7feffff5feefdf7bffccfffbfef9dc5f3ffecf8b23feef3f5e7f3d4fbedee6ebfffbdef5ba977edec9fbeecebeb71d1af39ffe99afbdbffe92e7cfbdd7b99cf2 2696 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH154 : gridH154.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R154
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need154 : Fin 14 → ℕ := ![3575, 11264, 891, 1, 1, 675, 7, 1, 27, 1024, 25, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base154 : Fin 14 → ℕ := ![3575, 11264, 28512, 1, 1, 21600, 6048, 1, 864, 27648, 21600, 28512, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels154 : Panels := ⟨1, 864, 2292150, [], subDigits 0x1 13388 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200a00000002000000000001000020000008020020000800000000800000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2654, 2655, 2665, 2667]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2654, 2656, 2658, 2667]), (0x8000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2654, 2656, 2659, 2664, 2666]), (0x8000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2654, 2656, 2660, 2666]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200, [2653, 2654, 2665, 2666, 2667]), (0x20000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2655, 2660, 2665, 2667]), (0x400000000000000000000000040000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000, [2653, 2655, 2662, 2665]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2655, 2664, 2665, 2667]), (0x20000000800020000000000000000000000020100200000000000000008000000000000000000000200000000000000000000000000000000000100021000020200000000000000000000000000000, [2653, 2655, 2665, 2667, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2656, 2658, 2660, 2662]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2656, 2659, 2662, 2666]), (0x8000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000, [2653, 2656, 2665, 2666, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2657, 2658, 2659, 2661, 2666]), (0x200000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2658, 2659, 2660, 2662]), (0x1000000000000000120000000000082000000000000008000000000081001000001001001001000000001280002000900020000080000040100008000000000020804000000800021800080000001001800a008000000000000000000008002000a0808, [2654, 2655, 2656, 2657, 2667]), (0x200200000000000000000000800000000220800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000, [2654, 2655, 2657, 2659, 2667]), (0x800000000000800000000000000000008000000000000000000000000, [2654, 2655, 2657, 2661, 2667]), (0x1000000000000000000100800000000002000000000000800000000080000000000000000800000000020000000000100000000000100000000000200002000000100000000000000, [2654, 2655, 2665, 2667, 2668]), (0x8000040008000000000000000000000000000000100000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2657, 2658, 2660]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2657, 2658, 2662]), (0x20000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2658, 2659, 2660]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2658, 2660, 2661]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2658, 2662, 2667]), (0x100000000000000000000000000000000000000000800020000000000000000000, [2654, 2656, 2661, 2666, 2668]), (0x800000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2662, 2666, 2668]), (0x200000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2663, 2666]), (0x800000000000000000, [2654, 2656, 2663, 2666, 2668]), (0x20000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2664, 2666, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2665, 2666, 2668]), (0x800000, [2654, 2657, 2659, 2665, 2666, 2667]), (0x800000000000000000000000000000000000000000000800000000000208000000000000000008000000000000800000000000000000000000000000000000000000000000008000000000000000000000000000020000000000008000000000000000000000000000008000, [2654, 2657, 2664, 2666, 2667]), (0x8000000000000000000000000000000000000000, [2654, 2661, 2665, 2666, 2667]), (0x200000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000, [2654, 2662, 2664, 2666, 2667]), (0x800000000000000000000000000200000200000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000008000000000000000000000000000000000000000000000000, [2654, 2664, 2665, 2666, 2667]), (0x8000000000000020000000000000000000000808300009000000000008000000000088200000000200000020000000020100800000000000000001000000000000, [2655, 2656, 2657, 2658, 2667]), (0x200000000000000000000000000000000000000000000000000000000000000000000, [2655, 2656, 2657, 2659, 2667, 2668]), (0x20000000000000000000000000000000000000000000000000000000000000000000000020000000, [2655, 2656, 2657, 2661, 2667]), (0x200001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2656, 2664, 2665, 2667]), (0x200820020000000000000000200000000000000000020000000000200000000000000000000008000008000000000000000000000000000000000000000000000200000, [2655, 2656, 2665, 2667, 2668]), (0x8000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000, [2655, 2657, 2658, 2659, 2667]), (0x200000000000000000000000000000000000000008000000000000000001000000000000000000000000, [2655, 2657, 2659, 2660, 2667]), (0x200000000000000, [2655, 2657, 2659, 2661, 2667]), (0x200000000000000000000000000000000000000000000000000000, [2655, 2657, 2659, 2665, 2667, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000, [2655, 2657, 2660, 2662, 2665]), (0x8000000000000000000000200000000000000000000000000000000000000000000000000000000000000000, [2655, 2657, 2660, 2666, 2667]), (0x200000000000000000000000000000000000000, [2655, 2657, 2661, 2666, 2667]), (0x7f7ddf5bf5d7fd5df6dffdff7fedf79d7ed65f7dd76d77557ffdff7b75d7ff7cd77ffdd65567d6df75d65d65d64f67d7eff5d6575dfd5d34f75d75d757f5d7c374f65f7dd65d75f77d75d2cdf5575f37d65d6c576df5d6cf64d65d74df5ffdf66b55d77f7cfe7f75d75564f7, [2655, 2657, 2664, 2667]), (0x200000000000000000000000000000000200000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2658, 2665, 2667, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2660, 2664, 2665, 2667]), (0x200000000000000000000, [2655, 2663, 2665, 2667, 2668]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2664, 2665, 2667, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2665, 2666, 2667, 2668]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2657, 2658, 2661, 2665]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2657, 2660, 2665, 2667]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2658, 2659, 2660, 2664]), (0x8228820000800000000008000000808008000020000000000000000000000000009000800000001000800000000021020100000200000000200000000148800008000008808001100, [2656, 2658, 2665, 2668]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2659, 2660, 2665, 2666, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2661, 2664, 2666, 2667]), (0x800008000000000000000000000000000008000000000000000000000200000000000000000000000000000000000000000000, [2656, 2661, 2665, 2666, 2668]), (0x8000000000000000000000000000000000000, [2657, 2658, 2659, 2661, 2662, 2665]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2657, 2658, 2662, 2664, 2667]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000, [2657, 2659, 2660, 2661, 2665]), (0x8000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2657, 2659, 2660, 2665, 2666]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2657, 2659, 2662, 2663, 2664]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2658, 2662, 2663, 2664, 2667])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs154 :
    Inputs 5443200000 840 295 1296000 1011111 3 2 need154 base154 gridL154 gridH154 panels154 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows154 : panels154.ok gridL154.out gridH154.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected154 : Needed14_154 :=
  bands doneL154 doneH154 inputs154 rows154
    (xs := needed14_154) (by decide +kernel)

end SunCheck14
end

-- Raster14R156
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL156 : Grid := ⟨8, 1497, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 111, 125, 127, 134, 139, 149, 161, 174, 179, 188, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 449, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349, 1399, 1439]), [(8, [0, 891]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 62, 69, 71, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 139, 143, 149, 161, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 255, 279, 299, 314, 319, 323, 335, 349, 377, 383, 399, 419, 447, 485, 503, 511, 539, 559, 566, 575, 599, 629, 647, 671, 699, 755, 767, 799, 809, 863, 895, 959, 1439]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 53, 55, 62, 63, 71, 79, 80, 83, 89, 104, 107, 119, 127, 134, 139, 143, 159, 161, 179, 188, 191, 209, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 809, 839, 863, 895, 944, 959, 971, 1023, 1079, 1119, 1133, 1151]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 71, 79, 80, 83, 89, 95, 104, 107, 119, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 223, 239, 242, 251, 255, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343, 1439])], subDigits 0x400000000000000000000000000000000000400000000004000000000100000000000000000400400000080000002 10964 0x4000000000100000000000000000400000000000000001f7dfffffff7fffffffffdfeffffb7fffdffdffffffffffffffdbffffdfffffdfffffff7ffffbfffffbeffffffff7dffffffffffedffffffbfffffbffff9bffffffffefffffbffbfffedfffb7fbffffff7ffefffe000000000022c00001014e001efb7fe05e1dffff7fffdfffbfdbfbfedfffffdfffffff7ffffbfffffbeffffffff7dfffffff7ffedffffffffffffbffbfdbffffffffff9fffbffbfbfedffff6ffffffbffffefbfff7dfffffff7fffffffffdfffffff7fffdffdffffffffffffffdffffffffffffffffffffffffffffffffffffffff7dffffffffffefffffffbfffffbffff9fffffffffefffffffffffffdfffb7fffffffffffefffe002000000080000000002000000080002002000000000000002000000000000000000000000000000000000000082000000000010000000000000400002000000000000000000000002000080000000000010000080000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000004000000000100000000000000000400400000080000001f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffebfffffdfffefffffffffffffffffbffffffffffffffffe082000000080000000002010000480002002000000000000002400002000002000000080000400000410000000082000000000010000000400000400006400000000100000400400012000480400000080010001ffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffefffffffffffffffffbffffffffffffffffe082000000080000000002000000080002002000000000000002000000000000000000000000000000000000000082000000000010000000400000400006000000000100000000000002000480000000000010001ffdfffffff5d3ffffefe91ffe004001f81e0000080002000400404002400002000000080000400000490000000000000000080000000000400000020010400002000004000400404010000000400004080000400002000000022c10001016e101effffe07e1fffff7fffdfffbffffbfefffffffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffbfffffffffffff9ffffffffbffffffffffffffbffffffbffffdfffffffdd3ffffebe917fe004001f81e0000000000000000400002000002000000080000000000410000000000000000000000000000000000000000400000000000000400400010000000000000000000000000000000000000000000080010000000000000000000000000000010000000000000000000000000000000000000000000000002000000000000000400000000000002000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000004000000000100000000000000000400000000000000001f7ffffffffdd3efffefeb16fe000801fa1e20000800020004020040000000000000000000000000000000000000820000000800100000004000004000020000000000040000000040020000900000040000104000820000000a2c00001416e901fffffe07e2000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL156 : gridL156.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH156 : Grid := ⟨13, 1541, (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 286, 319, 341, 385, 429, 484, 517, 539, 583, 649, 781, 814, 869, 880, 979, 1045, 1089, 1177]), [(13, [0, 143, 286, 429, 572, 715]), (0, [0, 143, 286, 429, 572, 715, 1001, 1144]), (6, [0, 16, 32, 64, 112, 192, 208, 352, 592, 1072]), (7, [0, 25, 50, 75, 125, 175, 200, 275, 425, 575, 650, 875, 1325]), (5, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441, 711, 891, 1431]), (8, [0, 9, 27, 36, 63, 81, 135, 171, 216, 279, 351, 441, 711, 891, 1431])], addDigits 0x94010523893091db1534530d34c04c17dd45869a0418126012eb4f37530be2214936d3cffaf90c2a6d9662c214b2c1041053048ccfbd17d90dfe9b00c5008dfd422e357ffcb03c1ef26304b1fed86b1253e48f4c377507d6d39da7774e75dce911cd8db6db7032f3fcb8ce5ff3d71064692d15fa1939976f3dbe9ef1fa57f1e7217ef77aba5135f19f5e1c2e7da51d0bf2d46f6d693c7ae11e72bfc4659673d3c3f5a121fff79b9ffcc339b6799c37afcbaf2d98fd3beef1e79deaff6377f7551edb96f5f324bffd6c74cb7efdbf8436b7ae5a1b2d3d535ef3dfeefacbfdebff97f84f8fb7c71ff656cfe9a77d265b3bf2f79ff1ff9a5fd3fffcf7f3d0d396fd825dfde7fae17d7dff6ffe7bff7ffffd4db3cd5952f75db3c73ff89bddf7ebff31ffd77919b071ffadc7ceefffdf0fd3de7c769f3fdf9d66db7ddded9eeffcfbde77fdfffddfffbdeb3db5b7ff7e065f7fdf3fcbfe7ef65dafb5fbbf5fff37ede7f7f3de7f5fff3cf42fdeff576f36ff3ffbd39dfff5afb57e5b9dedadb79f5ca3cf57fe8df6dffa79feb5a4bfff73f7ffbc77bfcfb5d7f5f9f7f5bb3fb7fddffcfbfd5ffe6ffefaebdbf3dfbef597ffbf8f997fdfb7f087d6f5db5775f7ee6fdf7bfddf797fbd7ff7ff0df3f6fdf7ffced9fd34ffe5cf67ff5ef3fe7ff35bfaffffbffe7b1ff2dfb4dbbfbcff5cbfbf9fedffcf7fefffffb9ff79bb6a5efff67cf7ff53fffffdffef3ffbef33364e3ff7f8f9ddffffe1fb7fdfcff7f7fbf7bddb6f9fffb5ddff1ffbcfffbdffbbffffbd77f7beffffc4cbefffe7f97fdfddcfb5ffbf77ebffe67dbcfeff7fdffbfff7ff85fbdfeeede6dff7ff7bf3ffffb5f6efdb7bbdb5b5f7efdd79eaffd19edbff5f7bf6d79ffffe7ffff7cee7fdfeb7feff3efef767f7ffbfff9e7fabffcdffffdd7b7e7bf7def2eff7b1f72ffbf6fe14fadebb7e6fbffdddfbef7fbbef2ff7efffffe3be7fdffefff9db3fe69ffcb9eeffdbde7bd7fe7bef4fffe7ffcf737e5bfe9b77f79febd7fbf7fdbffdeffdffbfbf3fcf356dcbdffedf9fffeb7ff7fffffce7ff7db66280c6fef99f3bbffefc3f6ffbf9feffff7ebf8f6df3ffe63bbfb1ff79fef73ff77ffef7cfeed7dffff89979ff7cef2ffbfb99f6bdf6effd2eddcfb79fdfeffbff7bfedfb0bb7ffdddbc5bfef7ff7e7ffff7eeddfbce75b6bebebdf38d3d5ffa33df77eacf3e97b3ffbfcfeffea99c9bbed67bdb65dfd6ecfffff77df36ff57fe9b7bffba7694d7bf28e55fe943e45ef7edf521b5bd37b4df7df89bf7deff4fd05eebddf6dbc23cffafedfff1be614d7fc971ddffd5bcf7edfc97cf1fff4bff9e46d8b7cd36efeb7bd72eb7efb972cf9efafd6fae3bbe6ada87bfd9f630ff57dfaf637fb9c3bebb68c0838fe93b3a667afdf87a8ff4f26ea9fefd719a9bc7fba4767f60fad3ade07bfeb49c6dddcf2fb4fbb232fabeb9da4fb3f222ad7b6fdbbb78739e663fbedfe79e37b5bba15efe7b3a3825c1ebe6cc9e2acf8058b79c6b20752d3b671a7383f0329cef90446d2e214cf99dbfbd0371367d8af2becfbe84c9f862eeb0c3cf6afbf0679af142db8abf8730b0f92cfeaf3afdba84b6b328fc92efa9030e81cbe9fa0abd237f52300e9bb388adea130ee1ab7d32502733b30ead8 3900 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH156 : gridH156.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R156
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need156 : Fin 14 → ℕ := ![143, 11, 22275, 1, 1, 189, 256, 25, 27, 1, 1, 891, 1925, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base156 : Fin 14 → ℕ := ![96096, 7392, 22275, 1, 1, 6048, 5376, 16800, 6048, 1, 1, 891, 1925, 96096]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels156 : Panels := ⟨1, 672, 4491, [], subDigits 0x2 13300 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 7, 8, 9, 13, 15, 17, 18, 20, 22]), (0xfbefffffffae9f7fff5f48b7f000000fc0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 8, 9, 11, 13, 15, 17, 18, 20, 22]), (0x1160000080a7000f7dbff02f0effffbfffefffdfedfdff6dffffefffffffbffffdfffffdb7fffffffbefffffffbfff6ffffffdfffffdefdf4dffffeffff7cfffdffdfdff6fffdb7dffffdfbfff7dff, [7, 8, 9, 10, 12, 13, 15, 17, 18, 22]), (0x200000000000000000000000040000000000000000000000000000000000010008000001000000000000000000000000000000000000000, [7, 8, 9, 10, 13, 15, 16, 17, 18, 22]), (0x200000040000000, [7, 8, 9, 10, 13, 18, 21, 22, 23]), (0x8000200000000000000000000000200001000001000000040000000000208000000000000000000000000000000000000000200000000000000200200008000000000000000000000, [7, 8, 9, 13, 17, 18, 20, 21, 22]), (0x8000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000200000000000001000000000000000000000000000000000, [7, 8, 10, 11, 12, 13, 15, 17, 18, 20, 22]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 22]), (0x1000000000000000000000000000000000000000000000000000000000000000, [7, 8, 10, 12, 13, 15, 17, 18, 20, 21, 22]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 10, 11, 13, 18, 20, 21, 22, 23]), (0x2000000000080000000000000000200000000000000000, [7, 9, 10, 12, 14, 16, 18, 19, 21, 23]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 11, 16, 18, 19, 20, 21, 22]), (0x200000000000000000000040001000200002000000000000000000000000000000000000000000000040000000000000000000000000000000002000000002000000000000002000000200, [8, 9, 10, 11, 13, 15, 17, 18, 20, 22]), (0x8000000000000000, [8, 9, 10, 12, 13, 15, 17, 18, 20, 22]), (0x1000000000000000001000000040001001000000000000001000000000000000000000000000000000000000041000000000008000000000000200001000000000000000000000001000040000000000008000, [8, 9, 10, 12, 17, 19, 20, 21, 22]), (0x200000000000000000000000000000000000000000000000000000000, [8, 9, 10, 17, 18, 19, 21, 22, 23]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [8, 9, 11, 12, 14, 17, 19, 20, 21, 22])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs156 :
    Inputs 5443200000 840 58 1296000 1562597 3 0 need156 base156 gridL156 gridH156 panels156 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows156 : panels156.ok gridL156.out gridH156.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected156 : Needed14_156 :=
  bands doneL156 doneH156 inputs156 rows156
    (xs := needed14_156) (by decide +kernel)

end SunCheck14
end

-- Raster14R159
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL159 : Grid := ⟨13, 975, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 511, 524, 559, 629, 639, 671, 674, 719, 767, 799, 809]), [(1, [0, 275, 550, 825]), (0, [0, 143, 286, 429, 572, 715, 858]), (13, [0, 143, 286, 429, 572, 715, 858]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 359, 377, 383, 404, 419, 447, 479, 485, 503, 511, 539, 559, 575, 629, 639, 647, 719, 767, 971]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 485, 503, 511, 539, 575, 599, 639, 671, 674, 755, 809, 899])], subDigits 0x1000000000000000000000000000000000000000000000000000000c01020000000200000400000000804000000000000000000000010000080000000000000040000000002000010000080001800000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000200000000000008000000000000008000000000000b70f5df1d7fd1fddfd33f5dbf575f9f5dd35fdf3fff75e3d37ffeffff73fafef3fffbbdffbfffff7ef7dbe7fef35f73ff7e7fb2bff7ffbffff7fbfffb6fb3bf3ffeff6eefafe3ffefbfd7fb7ff67fffff6fff7dfdfbd7f7f7ff7f77dfffff08a0000800000000000c80000080000800800080000820020800000000000000000000000000000000000000008008000000000000000000000040004900000000000000000100000000000000000000000000000002000000080002000003fefffffffffdfffffb3ffffff77fbf7ff7ffffffff7d7fdf7ffefffff7ffffffffffffffffffffffffdffffefffff7fffe7fffffffffbffffffbfffb6ffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffff7fffffdfdf5fd7fffffffff7fffffffffffefefbfffbffffffffffffffffffffff5ffffffffffeffffffffffffffffffffffffbffeffffffefffffefbff7fffff7fffffffffffffffdf7ffffffff7fffffffc2d0a2062802e0a202c08a240a0a0602224a020c000081c0c002100088c47010c020c420040400081182418010ca0cd0289806d480802480008042806104cc0c001209132521e20b4c0298e9109800080900883021e28a80821808b22841c 6804 0x4100400000000010000000000000000800000000000000000000000000000000000000000000000000000000000000800000000020000000000000000000000001010000040000000000000000000000200000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7fffffffffffffff7f7ffff7ffffffdffdffffffff7fbfffffffffffffefefffffbfffffffffffefffff7fff7dffffffffffefffffffffffffbfffbeffbfffffffffefffff7ffffffdf7f7ffe7fffff7ffffffdf9dffff7ff7ff7ffffff8000000000000000008000000000000020000000000080000000000000000000000000000000000000000000008000000000000000000000000000004100400000000010000080000002080800080000080000002002000080080080000000080000000000000000080000800000000020000000000400000000000001010000040000400000010000080000200000000001000000000000040000000000000000000000000000000000000100000000000000040000000000000000003f6fffffffffdffdf7337fffd777fbd7dd75fd7ffff7d7bdf7ffefffff7defebffbf9fff3bffceb76bfdfe5fef7dff7fffe7ffedffffffffffffbfffb6ffbffbffefd7effe5f7f7efbff57f7df67ffff7fffff7ddf9d6ffffff5d76f7ffff409000000000200208408000200804200000008000000000000010000082000400402000c00031488402012010000080001800020000000000004000410040000000281000a00080000020082000000080000082000010000002201080000d7997551d7e436cd74736540555dd4f04824dd4367d65c2414826cd7d134200d35f681555d040057eb01be0000b58c1020800200800020800000028061000800000200122021220a480018a1100000080000801001a20a00021800322841b2ae6aaae281bc9b28b8c9abfaaa22b0db7db22bc9829a3db6b7f9328aecffff28a29feaaa6ffffa815fe41ffffc28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL159 : gridL159.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH159 : Grid := ⟨10, 1370, (2, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 179, 191, 239, 255, 287, 319, 359, 383, 479, 575, 639, 719, 767, 959, 1151]), [(5, [0, 128, 256, 896]), (0, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023]), (4, [0, 25, 50, 75, 125, 175, 275, 375, 575, 775, 1175]), (3, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319]), (6, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399, 639, 799, 1279]), (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 319, 341, 385, 429, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1309])], subDigits 0xa4c28503b204664e280c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000264c001a1108a2a801b08030841a028e30caebbbbfeeaaa8846660aee8fece8aefeaeafee6faa3eaefeeea6feefecff6ffeeefeeffbfffefffeebaeefffeebefefffefbfeffffeefeffeeedfffffeeefffaffbffeffffdfffffffeffffefffffffeffffffffefbebffaefefffeeeffffefffebfbefeffbfffffeffeefebfeefffbfeefeffaffffffeeffeefeefefffffeefeeffffefbffffefefeefaeffefffebfefffaeffefbffffbfffefbfffebfeffeefbfefffffefefeeffaefefefeefefeffefffffeaffefffeffffeeeefffeeffeaafbffffeffeffebbffeefffefabeffffeeffffbfffffffffeffffffffefffffbeeffffbfefffffffffbffffffffffffaffffbfffffaffffffefffffffbffffffafffffbfbfffeffffffbffffffffeffffffefffffffffffffffffffeffffffffefffffffefeffffffeefffffffffeffffeffffaffafefffffffffffffeffffffffafffffefffeffffffaffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffeffbffbffffffffffeffeffeffeffffffeebfeefeefeffffffffefffffffffffffffeffffefffbffeffbffffffffffffffefffffffffffffffeffefeefffffffffeffffffffffffefffffefffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefffffffffffffffffffffffffffffeffffffefffbfffeffffffffffffffffffffffffffffeeffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff 7068 0x400000000000000000000000000000000000040000000000000000400000000000000000000000000000400000000000000000000000400000000000000000000000000001000000000000000000000004000400000000000000000000000000000000000000000000000000000040001000040000000000000004000000000044000000000400000000000000000000000000400000000000000000000004000400000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000001000000000000000000000000000000010000040001000040000000000000000000010000000010000000000000000000000000000000000000000000000000000000000110000100000000110100014101001010010000000000000000100010100000000000400000001000000100000000000000005000004000040040000000000110000000040100540001400000100010000001001000000010010001000000004010000010010400000000000000000010000010040404100000000001000040000000000000000000004040000040000000444000400410440044440400004440014040444040044540400404404144050044040401514441115145445554494554444044444455555456d405e3545552555c53546551d275544556565f5d57f551c69fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH159 : gridH159.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R159
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need159 : Fin 14 → ℕ := ![143, 275, 891, 1, 7, 27, 25, 256, 27, 1, 1, 155925, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base159 : Fin 14 → ℕ := ![143, 275, 24948, 1, 756, 756, 18900, 48384, 756, 1, 1, 155925, 8316, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels159 : Panels := ⟨1, 756, 2071440, [], subDigits 0xffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffc 15036 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000800000000000000040000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2741, 2742, 2744, 2745, 2747, 2748, 2749, 2751]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2742, 2743, 2744, 2746, 2747, 2748, 2749, 2755]), (0x15095551d7e4164d743365405555d0d04824dd4367d6542414806cd75130000935960155190000176a01be0000358000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2742, 2744, 2745, 2747, 2748, 2750, 2751, 2753]), (0x401000000000200000400000000804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2743, 2744, 2745, 2747, 2748, 2749, 2750, 2755]), (0x200000000000000800000000000000000400400000400000408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2743, 2744, 2745, 2747, 2748, 2750, 2753]), (0xc0000008000080080000000082002080000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000, [2741, 2742, 2743, 2744, 2745, 2747, 2748, 2750]), (0x208020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040010000001000001040080000080000000000000000080000000080000000, [2741, 2742, 2743, 2744, 2745, 2747, 2748, 2751]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2742, 2744, 2745, 2747, 2748, 2750]), (0x28668aae281bc93083001abf82222b059551203c98210399637d83282e49cfe28a091eaa22fbcea000fc405fef40736fdf67fded7fffdb7fffffbd7f96ffb7fbffedd7edde5e5d74b3fd4756cf67fff777ff7f6dde1d65ff7de5d74d57be4, [2741, 2742, 2744, 2745, 2747, 2748, 2750, 2751]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008000000000000008000000000000, [2741, 2742, 2744, 2746, 2747, 2748, 2749, 2750, 2754]), (0x200000000000000000000000000000000000000000000000000000000000000080000010000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000, [2741, 2743, 2744, 2745, 2747, 2748, 2749, 2750, 2751]), (0x10000080000000000000000000000002000010000080001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2743, 2744, 2745, 2747, 2748, 2749, 2750, 2755]), (0x8000000200000000000000000000000000000000002000000002000800031000400002000000000000000020000000000000000000000000000000000800080000020002000000080000082000010000002200080000, [2741, 2743, 2744, 2745, 2747, 2748, 2750, 2751, 2753]), (0x200000000000000000000000000000000000000000000000000000000, [2741, 2743, 2744, 2745, 2747, 2748, 2750, 2753, 2755]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2743, 2744, 2745, 2747, 2748, 2751, 2752, 2753]), (0x800000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000008000000000080008000000000000200000000000008000000, [2741, 2743, 2744, 2746, 2747, 2749, 2750, 2751]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2743, 2745, 2746, 2747, 2748, 2749, 2750, 2752]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2743, 2745, 2746, 2747, 2749, 2750, 2752, 2753]), (0x2000000000000000000, [2742, 2743, 2744, 2745, 2746, 2747, 2748, 2749]), (0x8000000000000000000000000000000000000000, [2742, 2743, 2744, 2746, 2747, 2748, 2749, 2750, 2751]), (0x80000000002000000000040000000000000101000004000000000001000008000020000000000100000000000000000000000000000000000000000000000000010000000000000004000000000000000000, [2742, 2743, 2745, 2746, 2748, 2749, 2751]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2742, 2743, 2745, 2747, 2748, 2749, 2750, 2751, 2755]), (0x800000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000, [2742, 2744, 2745, 2747, 2748, 2749, 2750, 2751, 2752]), (0x2000000000000800000000000000000000000000000000000020000800420000020800000040000010000000000041020800200800020800000028020000800000200022000220a480010a1100000080000801001800a00021000202841b, [2742, 2744, 2745, 2747, 2748, 2749, 2750, 2751, 2753]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2742, 2744, 2745, 2747, 2748, 2749, 2750, 2751, 2755]), (0x200000000000000000000000000000000000000000001000000, [2743, 2744, 2745, 2747, 2748, 2749, 2750, 2751, 2753]), (0x1000000000000000000000000000000000000000000000000000000, [2743, 2744, 2746, 2747, 2749, 2750, 2751, 2756]), (0x800000000000000000000000000000410000000000000000000000000000000000000000000000000200000008000000000, [2743, 2744, 2746, 2747, 2749, 2750, 2752]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2743, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs159 :
    Inputs 5443200000 840 409 1296000 2331959 0 2 need159 base159 gridL159 gridH159 panels159 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows159 : panels159.ok gridL159.out gridH159.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected159 : Needed14_159 :=
  bands doneL159 doneH159 inputs159 rows159
    (xs := needed14_159) (by decide +kernel)

end SunCheck14
end

-- Raster14R160
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL160 : Grid := ⟨8, 1190, (0, [0, 1, 2, 6, 7, 8, 9, 11, 13, 14, 15, 20, 23, 24, 27, 29, 31, 34, 35, 55, 59, 62, 63, 80, 89, 95, 99, 104, 107, 111, 134, 149, 159, 167, 174, 188, 191, 199, 215, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 359, 404, 419, 447, 479, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(2, [0, 1, 2, 3, 4, 6, 7, 11, 13, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 49]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 24, 34, 35, 44, 49, 62, 69, 74, 104]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 31, 34, 41, 44, 53, 63, 69, 71, 79, 111, 127, 139, 159, 167, 179, 223, 239, 255, 319, 383, 447, 639]), (8, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 759, 814, 869, 913, 979, 1089, 1144, 1177])], subDigits 0x57fffffffffffffffdb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7fc004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003803ffc 5476 0x57fffffffffffffffdb7fffffffffffffffffffffffffffffffffc7fc004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003803ffc0000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL160 : gridL160.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH160 : Grid := ⟨12, 1559, (10, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711]), [(1, [0, 99, 297, 396, 594, 693, 891, 1287]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (12, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715]), (7, [0, 15, 45, 90, 105, 195, 225, 405, 465, 825, 945]), (2, [0, 55, 110, 165, 275, 330, 385, 605, 715, 825, 1100, 1265]), (4, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567, 999, 1143])], addDigits 0x4240602a74019c6c473048880441964691a02009520a0a4c90ac6719e8e5096408a0202092e1082058c1460af288994f4a2000bf80204a380091c6049061658412189c6162805307a0ca40f812146d0304d6040120468da42da030b97416018ce6059430482380925c4b8401866a044a5fc09065b1054d52de10e2045212c49b53d9812d924840d98420b76d0096298086e87584c892449934811816901000e2e421deae249557509728aa822df406d2f6011015308bae439024154808d24a89a14842b62d05445bf86e0809c60292cf19e0d8a06e5221cc8320483bc451a6485a80d2218251b762199ea05892168202102521bb4a893ec245a68f192271845651a8c80234a52936d8313c5b22459db865984a4916e743241db85e00280ec906cd834edb2b021bca8c3944acad4547b47a20948e88044b876d0b36fb81c6dc3c2cb906415fdc812702911ea6bb264465481bf7d050be200b24c7192cd876addb58e53b6d0096597236e9a8662038e75386a518f6f3e826f23a2192a455d4e5d2206f7294e382a499cd735b4c9c83a63a886598d14d92d46c11eef98cef11945ab752ebe7e95784e97a629921017be2a3b7a8a17edb02b653fac4837eeacb264890075213efbd2c2f17c2c192e70530cc3238af90b06396546166c0dbc9472b663fa64d64334dee8ea530d613ad7d4805dd31ee320efa030f79aa40b94d273608e80abc88265d5d069b3642a56d5eb92ec95845b61249ae2c75618e495d8599234a693e0938a2cb3de48f252a98ce175a0cb7e44d9776c9a6e831308f3fa4990a441b8ce0103eaa024289e265ba0869d0842b74e49947501184c5208ae37d829965c6834c9d1a44220e22f96437171c8432e226088031f4dcb25091289b044f8208659a26059ca86121d85079e003ad15966cdba6465359d2826b3c084172048c5081ba09659c988db2b45cf680fa8892901bc4f540cb1a79761159142ce9372cbb2099320013d51c10ba60ba4b91936dea4a6cbc6249332c0d2455e70200a46e1b257d50385e906868c248e022410b2d5123e925a4603122dd228699f4c8077640e9a4d1002d9a66482844093020a982e11e54cdb69628b2901902d89966c1144c0a2029ba28405440853241a11311a68099246081369a002e91900489628eb22791025d902206910444b2000b20241120d003a48a9074832248b2e6c0076c0002458a04d930088206c0824551 2660 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH160 : gridH160.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R160
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need160 : Fin 14 → ℕ := ![143, 2673, 275, 1, 243, 1, 1792, 2025, 1, 1, 243, 11, 275, 243243]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base160 : Fin 14 → ℕ := ![77220, 53460, 29700, 1, 4860, 1, 1792, 8100, 1, 1, 4860, 11, 29700, 243243]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels160 : Panels := ⟨1, 540, 3570, [], subDigits 0x4 9696 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffff1ff001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23]), (0xe00ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea0000000000000000920000000, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23]), (0x15ffffffffffffffff6dfffffff, [7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs160 :
    Inputs 5443200000 840 218 1296000 3767057 3 0 need160 base160 gridL160 gridH160 panels160 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows160 : panels160.ok gridL160.out gridH160.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected160 : Needed14_160 :=
  bands doneL160 doneH160 inputs160 rows160
    (xs := needed14_160) (by decide +kernel)

end SunCheck14
end

-- Raster14R162
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL162 : Grid := ⟨6, 1188, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 20, 24, 26, 27, 29, 34, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 74, 79, 80, 83, 95, 99, 104, 107, 111, 125, 134, 139, 143, 149, 159, 167, 174, 188, 191, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(2, [0, 1, 2, 6, 11, 29, 34, 35]), (3, [0, 1, 2, 3, 4, 5, 6, 14, 20, 23, 24, 29, 63, 74, 99, 167]), (0, [0, 1, 2, 3, 6, 8, 34, 41, 53, 80, 143, 209, 223, 242, 279, 314, 319, 323, 359, 383, 404, 419, 431, 485, 511, 539, 566, 629, 639, 647, 671, 755, 767, 809, 839, 863, 895, 944, 971, 1007, 1023, 1079, 1119, 1133, 1151]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 47, 53, 55, 63, 69, 71, 80, 95, 107, 111, 119, 125, 127, 139, 143, 159, 167, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 447, 479, 485, 503, 511, 539, 566, 575, 629, 639, 647, 671, 755, 767, 809, 839, 863, 944, 959, 971, 1007, 1023, 1079, 1119])], subDigits 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000004 5236 0x10000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL162 : gridL162.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH162 : Grid := ⟨11, 1514, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309]), [(4, [0, 7, 21, 28, 49, 63, 105, 217, 273, 553, 889, 1113]), (11, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155, 1309]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (2, [0, 5, 10, 15, 30, 35, 40, 55, 65, 75, 85, 100, 115, 155, 175, 205, 235, 275, 310, 315, 415, 475, 625, 635, 715, 835, 955, 1255])], addDigits 0x8201502180088210c004140800000a04500900a2a8518210402980280104821410020106094100241000a0520840122004302105020842829144014428220022345002011a0801408d104084428a2042024500a80182081480d15c2ac008a01440140400001a020500891422a8028811542b04702900023c418291022801488f042034570a21420b0550250122a8578a714620c438a915a834540a201e0b4138a7042084528ac048210468251582a0548a01002900008c11828046088144224460a81102304508911a2b845a8b1442ac4688e012ab4472a955a28c5588d0522b0568a615e234538a915a2b85582c11c20c468ae14e2b5570a205aabc5128d15e289568ad1442b4468aa05a230552291182811488d1542b4468a8540210512a511a2a05688c1582b8470a914423c4682f5502385728f1562bc558a945a2a0560a415c23d578af31eaac568ac148a34458af55e2ac568ae1168b45708d15a29d16aac15eaa5538a615e03c53aa915a2b9458ad14e2a4d68aa5160945300d11a218560ab14a2a0070ae356ab4571ab552a30452ad51c62d569af258ea1570ad7122b45508d15e2a9548ae152abc4788a15a238562ad10ae85578af15a2b546bab51ea3dd5aa311c2bc5788d55c2855718f156234c78ab5482b0172a735a2b05718b1522b0451a455803c539a5118eb55728c75661c5790f15eca957086754cbd530ad35aab9d4aad15c295d7a8e15c62c560ae55c29cd798f14e625c588f15c0b4519a75562b457a2b1582b04490711e8b4c78ab546210c72af35e23c569af156aa4461ae55e6385582d55e6bd579a774eaac4708935aab1d78a371e61dd7aaf35ae85d68ac15a234d7ba715c6add7aaf75a2bdc798f5566b446bab55c2bdd3987116a905780b75629456ba711e03cd79af112eadd3a2f756a3c569af35c239d71ae55e6bc570ac35e6ad558a535c62c5788d31eeadd70ac35e6bdd72ad35e6ad568af316825d798f14e6bc57a2d55c295549af154ab4c7bab55e6bcc5b2f54ea9cd6bab35eab857a8b65e2bcd79a155ca39d788f756e94571ab75e23dd79a975e63d57baf7526bd5792f310a9d550ab31ee3d538ae15eabd5798e34e63d552ab3546b1d79af15e6a577aaf55a69dc5bad51c2a0d6b8b50e69d57aa655263cd23a975c225d7ae7156aacc71af3528bdd3bad756b2d569a57de8bd451ad5d6e9d57b2d34ec3d77ba7150fbd6788f35efbc57a2d34ea1dd5b8f154e95d7aeb75ee3d759a535c2b9d7b8b754eb4d73af5d229cd5be77586b5d3baf7546b45792f15aa39d5aab71ebbc539a755aba45198d7d66bd553af7deaad769af59e6bd7318d35ae2d7502935cf25d7aaf39efb5c7ae97426bd97bef15e62df78e671e795f73ae5d66bcd4b2f55e6acd4a675deea4c3bed75eeb854bad70ee28f688b5d4ba4d718f75eab956aad74efb5d49c75dcabd77b8b35ae3d673ad542bb1f588f3defb553ae97defbd473cd3061b5b7aef7526bdd5ae135a73d76baf5067ad773c55d2ab445b8d5dc2b0f5bef79ce94d4be774ebac5138b7d6e0c541af7d6aa1d588d71eeb5f78ad75622d55beb346a3df588631eeb4d78a06c6ebd75bef3cefbd55bcb156eadc7aae746fb9f4bef14a631f6bae54e789d7bad5dc288f71eb5deea4b4b8b5dc33df7bc935ea1d573ed55afb9558a771afbd7788b7daebcc7aa975e3a9709af356fad572ab556e9c4632d11eabdf7aae1526bd47a8a5d22bd57be371e6a9d7aaf7565bc57a8f79e20df62a114eaa5f688f55afad53aed75e2bd44bad55eebc779a5712fb5d58aa7422bd53b4171eab9f78a73d8eac47a8d3c6eb57522f50e23dd70ae152ea5d78ac25e69cf0bab74ea05d4987758aad452a975eab4d2aa955423c5588e55ccb05528a756abdd59ad55ee981588755a2bd47aac35a29d573ad45eab157a0c152ebc5328d754eadd7ba350ea25d7a8e746e3557aae45a62c562a715e684c5a8e11eaad462ae1500b85622b15caacd28ad10eebd4488c702eb4c22ab11cab8d7bad15aab85788e75a298548ad14e23dd72aa554e84478a914aa394322b10a2a950a8b6422a4570af552a9446aaf0082b1548ac11088c5788f74228dc0aa531e0bc5682d55883c579a8356abc86aa911c2a8548a81002a8430a275a23804aa701c215d68a9040a14478a4356235d29ab44c2a0d688a10c8a4500a915e03c443a210c2b8948061180b44702844601854a2a51e2805782311428d060a5146210040a900c23491aa20102801388004221c540821422b04582a01808c450a41162004002a1402085408201a020430a40060304002d00221012805148024020010020005480801e0101408011022403080004220000a000a22c5402c1400a8000a201681000020000280008201020a80202 1424 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH162 : gridH162.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R162
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need162 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 189, 1, 1, 691200, 1, 1, 891, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base162 : Fin 14 → ℕ := ![146432, 2970, 8910, 1350, 1, 1890, 1, 1, 691200, 1, 1, 8910, 20790, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels162 : Panels := ⟨1, 270, 413532, [], subDigits 0x1 16716 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x3fffffffc00000000000000000000000000000000000000000000000000000000000, [1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556]), (0x3fc000000000000000000000000000000000000000000000000000000000, [1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556]), (0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1552, 1553, 1554, 1555, 1556, 1557])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs162 :
    Inputs 5443200000 840 352 1296000 5957891 4 1 need162 base162 gridL162 gridH162 panels162 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows162 : panels162.ok gridL162.out gridH162.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected162 : Needed14_162 :=
  bands doneL162 doneH162 inputs162 rows162
    (xs := needed14_162) (by decide +kernel)

end SunCheck14
end

-- Raster14R164
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL164 : Grid := ⟨10, 1214, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 44, 49, 53, 55, 62, 63, 69, 71, 74, 83, 104, 107, 111, 127, 139, 161, 174, 179, 188, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 431, 447, 449, 485, 503, 511, 524, 539, 559, 566, 575, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 17, 19, 20, 24, 26, 27, 31, 34, 44, 62, 63, 69, 71, 79, 80, 89, 95, 104, 127, 174, 188, 215, 224, 239, 251, 279, 319, 335, 349]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 17, 19, 23, 24, 26, 27, 34, 44, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 99, 104, 111, 127, 134, 139, 149, 159, 161, 167, 174, 188, 199, 209, 223, 255, 279, 314, 319, 349, 383, 399, 404, 419]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 26, 27, 29, 31, 34, 39, 41, 44, 53, 62, 69, 79, 80, 107, 111, 125, 127, 134, 139, 143, 159, 161, 188, 215, 223, 242, 255, 269, 279, 314, 383, 404, 419, 431, 447, 479, 485, 503, 511, 559, 566, 575, 629, 639, 647, 719, 755, 767, 809, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151])], subDigits 0xfffffffffffffffffffffffffffdff5fffffffffffffffffffffdf7fffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffdffffffff8 11204 0xfffffffffffffffffffffffffffdff5fffffffffffffffffffffdf7fffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL164 : gridL164.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH164 : Grid := ⟨10, 1243, (4, [0, 3, 5, 6, 8, 12, 14, 18, 26, 30, 33, 38, 54, 62, 78, 110, 126, 138, 158, 222, 278, 318, 446]), [(3, [0, 256]), (0, [0, 77, 154, 231, 308, 385]), (7, [0, 35, 105, 245, 525, 1085]), (10, [0, 66, 462, 594, 693, 858]), (1, [0, 33, 99, 132, 198, 231, 297, 429]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 205, 235, 275])], addDigits 0xc08100c0001bc218001204440007129840000000000000000000000000000000000000000000000000000000000000000000000000000000000810240c0c2231100c032035ae9844 8048 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH164 : gridH164.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R164
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need164 : Fin 14 → ℕ := ![143, 77, 891, 25, 1024, 27, 1, 1, 4725, 1, 1, 891, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base164 : Fin 14 → ℕ := ![143, 83160, 35640, 5400, 138240, 2160, 1, 1, 37800, 1, 1, 498960, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels164 : Panels := ⟨1, 1080, 6444360, [], addDigits 0xffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff8 14016 0x0, [(0x8000000000000000000000000000000000000000000000800000800000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5967, 5968, 5969, 5970, 5971, 5972, 5973, 5974, 5975, 5976]), (0x200a00000000000000000000020800000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5968, 5969, 5970, 5971, 5972, 5973, 5974, 5975, 5976]), (0xfffffffffffffffffffffffffffdff5fffffffffffffffffffffdf7fffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [5969, 5970, 5971, 5972, 5973, 5974, 5975, 5976, 5977])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs164 :
    Inputs 5443200000 840 412 2160000 1605115 0 1 need164 base164 gridL164 gridH164 panels164 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows164 : panels164.ok gridL164.out gridH164.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected164 : Needed14_164 :=
  bands doneL164 doneH164 inputs164 rows164
    (xs := needed14_164) (by decide +kernel)

end SunCheck14
end

-- Raster14R165
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL165 : Grid := ⟨13, 1335, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 419, 431, 447, 449, 479, 485, 503, 539, 575, 599, 629, 671, 755, 809, 1151]), [(1, [0, 275, 550, 825]), (13, [0, 143, 286, 429, 572, 715, 858, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 47, 53, 55, 59, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 323, 383, 404, 447, 479, 485, 511, 539, 575, 639, 647, 671, 839, 895, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1279]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 99, 104, 111, 125, 127, 134, 139, 159, 161, 167, 174, 179, 188, 199, 209, 215, 223, 224, 239, 242, 255, 279, 299, 314, 319, 323, 349, 399, 404, 419, 431, 485, 511, 524, 539, 566, 575, 599, 671, 767, 839, 959, 1079])], subDigits 0x80000080000000080000000000000008402002000000000080080000002080000000000000000000000000000000000000000000800080080000080000000000000100000000000000000500000000000000000000000000000000000000000000008000000000000000000000000000000000000000000008800000000000000000200000000000000fffffffffffff7fffff7ffffffffffffffffffffffff7bfdffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffff7fffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 9880 0x80000080000000080000000000000000402002000000000080080000002080000000000000000000000000000000000000000000800000080000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000000000000000000fffffffffffff7fffff7ffffffff7fffffffffffffff7bfdffdffffffffff7ff7ffffffdf7fffffffffffffffffffffffffffffffffffffffffff7fff7ff7fffff7fffffffffffffefffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL165 : gridL165.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH165 : Grid := ⟨8, 213, (4, [0, 3, 9, 12, 18, 21, 27, 39, 57, 72, 81, 102, 117, 147, 165]), [(2, [0, 25, 50]), (8, [0, 99, 154]), (3, [0, 4, 8, 12, 16, 28, 40, 48, 68, 88]), (0, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98]), (1, [0, 3, 9, 12, 18, 21, 27, 39, 57, 72, 81])], 0x1018000010000000002098410090ada39003aee30e3bbe704f7ba9396bee6bbff9ea6abf2affdfaeda39b09a0d32c248a05009000000000000000000004040014061810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH165 : gridH165.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R165
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need165 : Fin 14 → ℕ := ![143, 275, 891, 1, 7, 27, 25, 256, 27, 1, 1, 155925, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base165 : Fin 14 → ℕ := ![143, 275, 114048, 1, 8064, 3456, 28800, 2304, 3456, 1, 1, 155925, 1596672, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels165 : Panels := ⟨1, 1152, 19989504, [], addDigits 0x7ffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000003ffffffc 18068 0x0, [(0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [17352, 17353, 17354, 17355, 17357, 17358, 17359, 17362, 17363]), (0x80000000000000000000002000000000080000000000080000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [17352, 17354, 17355, 17356, 17358, 17359, 17360, 17362, 17363]), (0x80000080000000000000000000000000402000000000000000080000002000000000000000000000000000000000000000000000800000080000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [17353, 17354, 17355, 17356, 17358, 17359, 17360, 17361, 17363]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000, [17353, 17354, 17357, 17358, 17359, 17360, 17361, 17363]), (0x8800000000000000000000000000000000, [17353, 17355, 17356, 17357, 17358, 17359, 17361, 17362, 17363]), (0xfffffffffffff7fffff7ffffffff7fffffffffffffff7bfdffdffffffffff7ff7ffffffdf7fffffffffffffffffffffffffffffffffffffffffff7fff7ff7fffff7fffffffffffffefffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffff, [17354, 17355, 17356, 17358, 17359, 17360, 17361, 17362])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs165 :
    Inputs 5443200000 840 409 2160000 2363603 0 4 need165 base165 gridL165 gridH165 panels165 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows165 : panels165.ok gridL165.out gridH165.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected165 : Needed14_165 :=
  bands doneL165 doneH165 inputs165 rows165
    (xs := needed14_165) (by decide +kernel)

end SunCheck14
end

-- Raster14R167
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL167 : Grid := ⟨5, 1081, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 314, 319, 323, 335, 377, 383, 399, 404, 447, 449, 479, 503, 524, 539, 559, 566, 575, 629, 639, 647, 671, 674, 699, 719, 755, 767, 895]), [(3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 35, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 99, 104, 111, 125, 127, 143, 159, 167, 174, 179, 191, 223, 251, 255, 279, 314, 335, 377, 431, 447, 449, 809, 1007]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 23, 26, 29, 34, 35, 39, 41, 44, 47, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 127, 143, 159, 161, 215, 242, 269, 279, 314, 319, 323, 335, 359, 383, 404, 431, 447, 479, 485, 503, 511, 566, 575, 629, 639, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 20, 23, 26, 27, 29, 31, 34, 39, 44, 53, 55, 59, 62, 63, 69, 71, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 143, 159, 161, 167, 179, 188, 191, 209, 223, 239, 242, 255, 269, 279, 287, 314, 319, 335, 359, 383, 404, 419, 431, 447, 485, 503, 511, 539, 559, 566, 629, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079])], subDigits 0x3e800000000000000000000000000555f77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdf7bbffffdffffffffc17ff7ffffffff7ffffffffffffffaaa080100000004100000000000000000000000000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000000000004000020844000020400000000000800000004800000004000000000008100000004100000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff000000020800000020000000000004800000000800000000000000004008100000004100000000000000000000000000000000000000000000000000000000000004000000000020000004000000000004000000000000000000400000000fffffffdf7ffffffdffffffffffffb7ffffffff7ffffffffffffffffbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffbffffffffffffffffffbffffffffffbfffffffbbffffffbfffffffffffffffffffbffffffffbffffffffffffefffffffbf 688 0x20000000000000000000000000000000000000000000000ffbfffffffbc00000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL167 : gridL167.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH167 : Grid := ⟨11, 1628, (2, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 24, 29, 31, 35, 39, 44, 47, 49, 59, 63, 71, 74, 79, 89, 95, 99, 119, 127, 143, 149, 159, 179, 191, 199, 224, 239, 287, 299, 319, 359, 399, 575]), [(9, [0, 25, 50, 75, 125, 175, 200, 275, 375, 425]), (1, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (10, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (7, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 264, 484, 539, 693, 781, 814, 869, 979, 1045, 1089, 1309, 1397]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 341, 484, 539, 649, 781, 814, 869, 979, 1045, 1089, 1309, 1397])], subDigits 0x17effdffbbb7fffade77efffff3bffffebdffdfff6fffffffb3bffffffdffffffffbff7fffffffdffffffffffffffffffffffffffff 16496 0x2000000000000000000000800002000000000000000000000000000000000000000008000000000000000000100000004000000020080000100000000a000022888000810010c00c8028080a0010040200180200802001008014828060024800120820109c020040860820a8060190150300ca0a8088263c40d832013066201162388621a0141f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH167 : gridH167.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R167
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need167 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 691200, 1, 1, 27, 1, 175, 891, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base167 : Fin 14 → ℕ := ![3575, 8316, 24948, 756, 1, 691200, 1, 1, 756, 1, 18900, 24948, 8316, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels167 : Panels := ⟨1, 756, 1235092, [], subDigits 0x4 18556 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4000000044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1633, 1635, 1637, 1638]), (0xffbffffdf7bbffffdfbffffffc17fb7fffffffb7fffffffbffffffaaa080000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000, [1634, 1635, 1637, 1639]), (0x3e800000000000000000000000000551f77efffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbffffffffffdffffffbfffffffffffbffffffffffffffffffbffffffff, [1634, 1635, 1637, 1640]), (0x20800000020000000000000800000000800000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1634, 1636, 1637, 1638]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1634, 1636, 1637, 1639]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000004000000000004000000000000000000400000000, [1634, 1636, 1637, 1640]), (0x100000004100000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000, [1635, 1636, 1638, 1639, 1640]), (0x400000000000000000004000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1635, 1637, 1638, 1639])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs167 :
    Inputs 5443200000 840 235 2160000 5989390 4 1 need167 base167 gridL167 gridH167 panels167 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows167 : panels167.ok gridL167.out gridH167.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected167 : Needed14_167 :=
  bands doneL167 doneH167 inputs167 rows167
    (xs := needed14_167) (by decide +kernel)

end SunCheck14
end

-- Raster14R168
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL168 : Grid := ⟨6, 1555, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1349, 1399, 1439, 1511, 1535]), [(5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 111, 127, 134, 139, 159, 161, 209, 223, 242, 255, 269, 279, 319, 323, 335, 377, 383, 419, 431, 447, 511, 559, 639, 647, 895, 1023, 1079, 1119, 1279]), (0, [0, 1, 2, 3, 6, 8, 9, 11, 13, 15, 17, 19, 20, 23, 26, 27, 29, 34, 35, 39, 41, 44, 53, 55, 59, 62, 63, 71, 79, 80, 89, 95, 104, 107, 111, 125, 134, 143, 159, 161, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343, 1439, 1511, 1535]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 251, 255, 269, 279, 299, 314, 319, 323, 335, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 566, 575, 629, 639, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1259, 1295, 1343, 1349, 1399, 1439, 1511])], subDigits 0x4000000040000000000004000000000000040000000800000000000040041000000004008004000040840000005000000000000000000200200000000000000208000000008000008000000008008200008b000200000000200000082002008400000000000000000010000200400000002000200000000000000000000000000000000400000000080002080000400400040090018482000840000042042080018082700300200000103ffff7fbffd76ffffffffdfed5400000800020000000000000003003eff2500000000000032dfffff7ffffffbfffffbffbeffffffffbfffdfbffffb7fbffffffbffff48060000a0004000000400000000000004004004080120000020806000004004002000800020020002144000020000400000004000002000024c0000000000000400400008000000400000410410400400040000040080480400040040000b7f9fffb5f6ffe7b7dfbf7bdffffbdfbdb7fbe5b758edcffdedf7fafc000480400089080000002082aabbfff7dffdfbfffffffbfffffcffc1205affffffffdfff8d20000080000004000004104120000002c0002440000400400040040000b7f9ffff5fffbffffdfbffffffffffffdb7fbffbffffdfffffdf7fbfff7ffffbffffdfffdfdffdfffdfbbfff7fffdfbfffffffbffffffffffffbfffffffffffffbfffffdf7ffffffbfffffbffbeffffffffbfffffbff7fbffb7fffdf3ffff48060004a09041848204084000004204240041a482712300212080703ffff7fffff76f7ffffffff7d5544000000000400000004000003003edfe500000000200072dfffffffffffffffffffefffdffffffd7ffffbffffffffffffbfffffff48060000a00040200204000200000000048040040808200008208040008040040008b000200002000014400082002048400000400000000000050000200400000402000208000000400000400410000000040002040080400480002040000f7fdfffb5f6fbedb7dfbf7bfffffbdfbdb7fbe7b758edcffdfdf7f8fc0004d100008908040a000092aebbfff7dffdfb7bfffffbfffffcffc1000afffdffbfffff8d200000008ea810866100403063c2114680000610480010001000000400b7f9ffff5fffbffffffbfffffffffffffbffbffbffffdfffffdf7f9fffffbffbffffffffffdffdffffebbfffffffffbfffffffbffffffffffffbfffffffffffffbfffffff7ffffffbfffffbffbeffffffffbff7ffbff7fbf7bffffffaffff08020004a09041848204084200004204248041a48a712300212080703fffbffffff76f7fffffffffd5544000800020400000004000001003effe500000000200072e 1568 0x2400080000000000000000f7fdfffb5f6fbefb7ffbf7bdffffbdfbfbffbe7b758edcffdfdf7f8fc0804d300008b080608000092afbbfffffffffffffffffffffffeffc1245affffffffffffcd240020808ea810866104507167c25146c000065040041048104204040000000004009041848200084000004204000001808a790300280000303ffffffffffffffffffffffed5400000000000000000000000003003effe500000000000033000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL168 : gridL168.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH168 : Grid := ⟨11, 1599, (5, [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 15, 19, 23, 24, 29, 31, 39, 47, 49, 59, 63, 74, 79, 95, 99, 119, 149, 159, 191, 199, 319]), [(1, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023]), (2, [0, 25, 50, 75, 125, 175, 200, 275, 375, 425, 575]), (10, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (4, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159]), (0, [0, 11, 22, 33, 44, 55, 77, 99, 121, 165, 517, 539, 693, 781, 814, 869, 979, 1045, 1089, 1309, 1397]), (11, [0, 11, 22, 33, 44, 55, 77, 99, 121, 165, 187, 209, 253, 341, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1309, 1397])], subDigits 0x416f8d56d4756f574db87f7ae254bfbd527bf7ddefbf7afcffedffffdfffffffffdfbfffffffffbffffeffffffffffffffffbfffffffffeffffffffdffffffffffffffffdffffdfffffffffffffbfffffffffffffffffffffeffffffffffbfbf7fffdff7bf7fffffffb7ffffffdfffffffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffff 15164 0x200000000000000000000000000000000000000000000001000000000000000000000000000040001000000000001000200008080000004008002100080200200001200000040a4860388020000a4004000130204c000b00862120869c0388d00561814d26b2614298c8002b642683dc76846c881b89a21f2e0096f5ac327a228170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH168 : gridH168.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R168
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need168 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 27, 7, 1, 691200, 1, 1, 891, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base168 : Fin 14 → ℕ := ![146432, 8316, 24948, 18900, 1, 756, 756, 1, 691200, 1, 1, 24948, 8316, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels168 : Panels := ⟨1, 756, 1215064, [], subDigits 0x2 17904 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1608, 1609, 1610, 1611, 1612, 1614]), (0x8020000a000000000040000000000000400400400002000002080400000000000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1608, 1609, 1612, 1613, 1616]), (0x2000000000010000000000000000000000000000010000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1610, 1611, 1613, 1614]), (0x80000000000000000000000000000000000000000000000000000080002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1610, 1612, 1617, 1618]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1610, 1613, 1617, 1618]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1612, 1613, 1614, 1616]), (0x40000000400000000000000000000000000400000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1612, 1613, 1616, 1619]), (0xb7f9fffb5f6fbe5b7dfbf7bdffffbdfbdb7fbe5b7586dcffd6df7f8fc0000000000000000000000028abbfff7dffdfb7bfffffbfffffcffc1000afffdffbfdfff8d0000000000000000000000000000000000000000000000000000000000, [1607, 1610, 1611, 1614, 1615]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1610, 1611, 1615, 1616, 1618]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000010000200400000000000000000000000000000000000000000000000000000000000000000, [1607, 1610, 1612, 1614, 1615, 1618]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1610, 1612, 1614, 1616, 1618]), (0x400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1611, 1612, 1613, 1616, 1617]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1608, 1609, 1610, 1612, 1614, 1616]), (0x10000000000000000000000200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000080000000000000, [1608, 1609, 1610, 1613, 1614, 1616]), (0x40090010480000840000042040000018082700300200000103f7fb2cbffd74f7f9f5ffdf6d5000000000000000000000000001003edb2500000000000032dbffdf7f7157eb799efbaf8e983daeb93ff7d9afb7fb67b7efbdf2fbff, [1608, 1609, 1610, 1613, 1614, 1617]), (0x80000, [1608, 1609, 1610, 1613, 1617, 1618]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1608, 1609, 1611, 1613, 1616, 1617]), (0x400000000000000000000000000000000000000000000000000400000000000002000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000, [1608, 1609, 1612, 1613, 1615, 1616]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1608, 1609, 1613, 1614, 1615, 1616]), (0x80000000008000000010000, [1608, 1609, 1613, 1614, 1617, 1619]), (0x2000000000000000000000, [1608, 1610, 1612, 1613, 1614, 1615]), (0x80000000000000000, [1608, 1611, 1612, 1613, 1616, 1617]), (0x800000000000000000000000000000000000000000000005100000000040800000004000000000000000000000000000000000000000000000000000000008ea810866100403043c2114400000210400010001000000400, [1609, 1610, 1611, 1613, 1614, 1617]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000002000000280000000000000000000000000, [1609, 1610, 1611, 1614, 1615, 1617]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1609, 1610, 1611, 1614, 1615, 1618]), (0x2000000000000000000000000000000000000000080000000002000200000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000080002000000, [1609, 1610, 1612, 1613, 1617, 1618]), (0x400000000000000000400000000000000000000000400400000000000000000000000000000, [1609, 1610, 1613, 1614, 1616, 1617]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1609, 1610, 1613, 1614, 1617, 1618]), (0x2000000000000000000000000000000000000010000000000000000000000000000040000000, [1609, 1610, 1614, 1615, 1616, 1617]), (0x40000000000000000000008000000000000400410000000040000040000400400000040000, [1609, 1612, 1613, 1615, 1616, 1619]), (0x80000080000000000000000089000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000, [1610, 1611, 1612, 1614, 1615, 1618]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1610, 1611, 1614, 1615, 1616, 1617]), (0x400000000000000000000, [1610, 1611, 1614, 1615, 1617, 1618]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1610, 1613, 1614, 1616, 1617]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1611, 1612, 1613, 1614, 1615, 1616, 1617])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs168 :
    Inputs 5443200000 840 232 2160000 6352403 4 1 need168 base168 gridL168 gridH168 panels168 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows168 : panels168.ok gridL168.out gridH168.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected168 : Needed14_168 :=
  bands doneL168 doneH168 inputs168 rows168
    (xs := needed14_168) (by decide +kernel)

end SunCheck14
end

-- Raster14R169
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL169 : Grid := ⟨13, 1141, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 34, 35, 39, 41, 44, 47, 49, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 399, 404, 419, 447, 479, 485, 503, 511, 524, 566, 671, 699, 755, 767, 809, 839]), [(2, [0, 891]), (11, [0, 891]), (13, [0, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 34, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 199, 209, 223, 224, 242, 269, 279, 287, 299, 314, 323, 359, 447, 503, 524, 671, 699, 719])], addDigits 0x8 13816 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000020000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000040000000000000000000000000000020000000000000000000004000000000000000000000000080000004000000000000800000000000000000000000000000000000000000000000000040000000000000000000000000002020040000000000000080000000000000000000800000000000000000008000000000000000000000000040000008004000000000800000000000002000000000020200000000022000000000000000000020000000000000004000010000000000000200000000800202080100800600004122200008010000002680110020400a010002202080900200440821002016008018028000082080002408891001094600000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000400000020000000000000000014060844006101b00400a209c481504849006a04008280540360400940108c028451168002082905400c42887886126208018580ae70221402030618e359d11a728ef44f9bf758e4117a8f17a4fd95b9977c4f89f89f17e69dcd31f562aec97bb475c4f89e93b5760751e19975e6785d11074cebcd68996300a006810500020000080100080420200002004000002020000000002200000010000000010002000000000000000c0000100000000000002000000400a000010100020000000100000020000200000000000000000000000000000010000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL169 : gridL169.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH169 : Grid := ⟨8, 1633, (0, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 23, 27, 31, 35, 47, 53, 55, 71, 95, 111, 161, 223, 287, 323, 377, 431, 503, 566, 647, 671, 755, 863, 1007, 1133, 1295, 1511]), [(3, [0, 16, 32, 48, 64, 160, 208, 272, 496]), (1, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 306, 495, 711]), (8, [0, 11, 22, 33, 44, 55, 66, 187, 781, 869, 1177, 1221, 1375, 1474, 1529]), (4, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 279, 306, 351, 495, 621, 999, 1251]), (2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 119, 133, 161, 182, 203, 245, 273]), (5, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 26, 27, 31, 35, 41, 47, 55])], subDigits 0x3 12636 0x8008000000208000000000001040000000040240240020000000000000040000020000008008000000000040000000200000000001200000020000000028009029000b0080b35fc00000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH169 : gridH169.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R169
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need169 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 27, 7, 256, 27, 5, 1, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base169 : Fin 14 → ℕ := ![143, 11, 891, 1, 480, 4320, 3360, 3840, 4320, 480, 1, 891, 5280, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels169 : Panels := ⟨1, 480, 3135360, [], subDigits 0x4 19168 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xa000010100020000000100000020000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000, [6532, 6533]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6532, 6538]), (0x800400000000080000000000000000000000002020000000002200000000000000000002000000000000000400001000000000000020000000, [6533, 6538]), (0x4000000000000000000000000000002004000000000000000000000000000000000000000000000000000000800000000000000000000000004, [6533, 6539]), (0x2000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6533, 6540]), (0x10000000000000000000000000000000000000000000000, [6533, 6541]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6533, 6547]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6533, 6560]), (0xe359d11a728ef44f9bf758e4117a8f17a4fd95b9977c4f89f89f17e69dcd31f562aec97bb475c4f89e93b5760751e19975e6785d11074cebcd689963, [6534]), (0x14060844006101b00400a209c481504849006a04008280540360400940108c028451168002082905400c42887886126208018580ae70221402030618, [6535]), (0x400000000000000000000000000000000004000000200000000000000000, [6536]), (0x800202080100800600004122200008010000002680110020400a0100022020809002004408210020160080180280000820800024088910010946000, [6537]), (0x8000000000000000000080000000000000000000000000000000000000000000000, [6539, 6540]), (0x2000000000000000000000000000000000000000, [6542, 6553]), (0x2000000000000000080, [6543, 6553]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6546, 6554])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs169 :
    Inputs 5443200000 840 1 810000 197420 0 4 need169 base169 gridL169 gridH169 panels169 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows169 : panels169.ok gridL169.out gridH169.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected169 : Needed14_169 :=
  bands doneL169 doneH169 inputs169 rows169
    (xs := needed14_169) (by decide +kernel)

end SunCheck14
end

-- Raster14R170
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL170 : Grid := ⟨11, 1391, (1, [0, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 20, 24, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 71, 74, 80, 83, 95, 99, 104, 107, 111, 125, 127, 134, 143, 149, 159, 161, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349]), [(0, [0, 891]), (11, [0, 143, 286, 429, 572, 715, 858]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 431, 447, 479, 485, 503, 511, 629, 755, 895, 944, 1023, 1151]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 559, 566, 575, 639, 671, 674, 699, 755, 799, 863, 895, 899, 944, 959, 1049, 1119, 1133, 1259, 1295, 1343])], addDigits 0x8000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000008000000000000000000008000000000000000000000000000000000000000000000000800000000000000000000000000000000008000000008000008000000000000000000000000000000000000000800000000000000000000000000000800000808000008000000000000800000000000000000000000008000000000000000000000008000000000000000000000000000000000000000000000000000000000000008008000000008008000000000000000000008000008008000000800000000000008008008008000008800008000000000008000000000000008800000000000000000000000000000000000000008000800000000000000008000000000000000000800000008000000000800000008000000000000008000000000000800000208000000800000000280000000000800800000800000800000000000000800008000000808000000000000000000808000000800000200000800000808000000008000000000000000000008000000000000000000000a00000200000000800800808000020000008a08000000000820000000000088800000000000000000000000000a00008008000000000000008000800000000008800800800000000000000000008000000080008000808208000000800000800200208200800080800020000000000000000008000000000200000000000000000000000008800000800000800000080200800800800000000200808800a20a00008000800028800a00000800000000000028000000000080000000000008808808800000200000028a800000200000080080800000202800800200808000000200000000000000000800000000800000002000000000800000000000002000020000000002000020000008002890002000a0200220000000280000020000200000000080800200000000200008200028a800002000002002200080002000800200000020002000a02002002800020000820008000802002080802020200802212000800000000000000000a02022082880000000820002200800002000000000c02800030000010220000828200800800000412000020000c00000010c00000000000000200000020020800000800c00020840808e00404800000000c00601410800211820800424430820022000410080000800400400080428080020000c00800800020810200900a00c208148060a0422804800220e00021800c24610021200020480004010001404000820800c00a20820080064a180a082888080088200000220010042200201564400002002002006220002122400440206044000000400403002100500000000060100020000004411080002200017d77455574157527715535554013155515431155551515511415014116550411554535110154575437836555555515415711556531142775f555375200001000014000400620020202000a0020002202820a002000420200200240000010000000000000000000822028222028662a0200a2408002000004000000000040004000000000004000000010400000004000400000000000000400000000400000004000000000000010000400000000000000000000000010000000000000000000010000000014400000400000400050000000004000100004500000000010000000000000000000000001400000004004 576 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL170 : gridL170.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH170 : Grid := ⟨11, 1566, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 286, 297, 341, 374, 385, 451, 484, 517, 682, 759, 880, 913, 979, 1045, 1144, 1177, 1221, 1309]), [(4, [0, 45, 135, 270, 315, 585, 675]), (5, [0, 16, 32, 48, 64, 112, 160, 208, 272, 352, 496]), (7, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 351, 621, 999]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 182, 217, 245, 329, 497, 665]), (11, [0, 11, 22, 44, 55, 66, 77, 99, 121, 869, 880, 913, 979, 1045, 1144, 1177, 1221]), (9, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 130, 135, 175, 205, 265, 310, 355, 400, 715, 835, 940])], subDigits 0x1bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 14932 0x800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH170 : gridH170.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R170
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need170 : Fin 14 → ℕ := ![3575, 11, 891, 1, 7, 675, 256, 1, 27, 1, 25, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base170 : Fin 14 → ℕ := ![3575, 5280, 891, 1, 3360, 21600, 3840, 1, 4320, 1, 2400, 6237, 5280, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels170 : Panels := ⟨1, 480, 754462, [], subDigits 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 16508 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4100000000000100000000000000000000000100000000000000000000000000000000000000000000000, [1573, 1574]), (0x4000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000001, [1573, 1575]), (0x4000000000000000100000000010000000001000000000000000000004000000000000000000000000400000000000, [1573, 1577]), (0x1000000000000000004000000000000000001040000000000000000000000000000000000000000001000, [1573, 1579]), (0x10001000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000, [1574, 1575]), (0x1000000000000000000000000000000000000100000000000000000000000000000004000000000000000000000000, [1574, 1577]), (0x1000000000000000000000000000000000001000000000000000000000000000000000000000, [1574, 1578]), (0x1080000000000000000080080008000000080000000100000000000000000000000000000000800000800000000002000000000, [1575, 1577]), (0x40000000800080000000000000000000800000000000000800000000000000000000000000002080000000080080000000800000000000, [1575, 1578]), (0x800000000000000000000000000002000800000000000000001000000000800000000000000000000000000000000000001000000020000000000000, [1575, 1579]), (0x800000008000000000000000000000000000000000000000000000000000080000000000000000000000000000, [1575, 1580]), (0x800000000000000000000000000000800000000000000000000000000000000000000080000008808000000000000000, [1575, 1581]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000002000008000000000000, [1575, 1582]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000, [1575, 1583]), (0x8000000000000000000000000000000000000000000020008000000000000000000800000, [1575, 1584]), (0x8000000000000000000000000000000, [1575, 1586]), (0x20000000000000000000000, [1575, 1588]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [1575, 1589]), (0x5f5dd1555d055d49dc554d555004c5554550c45555454554450540504595410455514d44405515d50de0d9555555455055c455594c4509dd7d554dd4, [1576]), (0x2000000000800400000000050010000080000000080800084000011000080000000000010040004010000000001000000000000110040000080000, [1577, 1578]), (0x100000000000000000000000800000000000000000010000080080000000000000000000000000000000000000000, [1577, 1579]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1577, 1580]), (0x8008000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000, [1577, 1581]), (0x8000, [1577, 1582]), (0x8000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1577, 1586]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1577, 1589]), (0x80000000002003000002000001000012000000000000001000000004000001000000000000000000000002000000000200080000080002002, [1578, 1579]), (0x2000000002000008000000000000000000002000080000000800000000000000000000000000000002000000000000000000000000, [1578, 1580]), (0x2000000000000000000000000002000000000000000002000000000000080000000000000000000002000000802000000002000000000000, [1578, 1581]), (0x80000000000000000000000000040000000000000000000000000000000000000000000000000000000000000, [1578, 1582]), (0x2000000, [1578, 1583]), (0x2000000000000000000000000200000000000000000000000000000000000000000000000000, [1578, 1584]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000200020000, [1578, 1586]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000020000000000, [1578, 1588]), (0x200, [1578, 1590]), (0x80000000000000080000002000000000000003000000040000040080000080002000000001040000000001000000001000000000000000, [1579, 1580]), (0x2000000000080000000000000200000000000000000000000000000000, [1579, 1581]), (0x2000000000000000000000000000000000000000000002000000002000000000000008000000000000000000000000000000000000000, [1579, 1582]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1579, 1584]), (0x200000000000, [1579, 1585]), (0x808000008000000000000000000000000000000000008000000000000000000000000000000000008000000000000000040000000000000000, [1580, 1581]), (0x800000000000000000000000000000000000000000000000, [1580, 1582]), (0x2000000000000000000000000000000000000000000000000000000000000002000000002000000000000000000000000002000000000000000, [1580, 1583]), (0x20000000000000000000000000000000000000000000000000, [1580, 1584]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1580, 1588]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1580, 1589]), (0x8000000000000000000000000000000000000000000080000000008000008000000000000000002000000000008000000000000000000000000000, [1581, 1582]), (0x8000000800000000000000000000000000000002000000000000000000000000000000000000000000000000, [1581, 1583]), (0x20000000000000000000000000000000000000000000, [1581, 1584]), (0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1581, 1585]), (0x8000000000000000000000000000000000000, [1581, 1588]), (0x200000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1581, 1589]), (0x8000000000000000200000000808000000000000000000800000000000000000000000000000000, [1582, 1583]), (0x20000000000000000000000000000000000000000000000000000000000000000000, [1582, 1584]), (0x8000000000000000000000000000000000000000000000000, [1582, 1585]), (0x20000000000000000, [1582, 1588]), (0x220000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000, [1583, 1584]), (0x2000000000000200000000000000000000000020000000000000000000000000000000000000000, [1583, 1585]), (0x20200000000000000000000000000800000000002000000000000000000000000000000000000000000000000000000000000, [1583, 1586]), (0x200000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1583, 1587]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1583, 1588]), (0x20000000000000000020000008008000000020000800000000000000000000000000000, [1584, 1585]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1584, 1587]), (0x8000000020000000000000000000020000000000000000000000000, [1584, 1588]), (0x200000000020000000000000200000, [1584, 1590]), (0x20000000000000000000000000200000000000000000000000000000000000000, [1584, 1591]), (0x20000000000000000000200000000000000000000000000020000000000000000000000000000000000000000000000000000000000, [1585, 1586]), (0x8000000000000000000000200000000000000000000000000000000000000000008, [1585, 1587]), (0x200000000000000000000000000000000000002000000000000000000000000000000000000, [1585, 1588]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1585, 1589]), (0x200000000000000000000000000000000000000000000000000000000000000000000, [1585, 1590]), (0x20000000000000000000000000000020000000000000000000000000000000000000000000000000200000000000000000000000, [1586, 1587]), (0x20000000000000000000000000000000, [1586, 1589]), (0x200000000000000000000000000000000200000000000000000000000000, [1586, 1590]), (0x20200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1586, 1591]), (0x20000000000000000000000000000000000000000000000000000020000000200000000000000000000000000000000000000000000000000000, [1587, 1588]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1587, 1589]), (0x20, [1587, 1592]), (0x20000000000000000000000000000000000000000000000000000000, [1587, 1594]), (0x200000000000000000000000000000000000, [1589, 1590]), (0x200000000000000000000000000000000000000000000000000000000000000200000000000000, [1589, 1591]), (0x200000000000000000000000000000000000000000000000000000000, [1590, 1592]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1593]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592]), (0x200000000000000000000000000000000000000000, [1592, 1593]), (0x200000000000000000000000000000000000000000000000, [1592, 1595]), (0x200000000000000000000, [1593, 1595])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs170 :
    Inputs 5443200000 840 10 810000 343947 2 1 need170 base170 gridL170 gridH170 panels170 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows170 : panels170.ok gridL170.out gridH170.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected170 : Needed14_170 :=
  bands doneL170 doneH170 inputs170 rows170
    (xs := needed14_170) (by decide +kernel)

end SunCheck14
end

-- Raster14R171
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL171 : Grid := ⟨10, 1921, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 99, 104, 107, 111, 119, 134, 159, 161, 174, 188, 191, 199, 223, 251, 255, 269, 287, 299, 319, 335, 349, 359, 377, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349, 1399, 1439, 1511, 1535, 1574, 1599, 1619, 1679, 1700, 1727]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287, 1573]), (6, [0, 1, 2, 3, 4, 5, 8, 9, 15, 17, 29, 31, 44, 49, 111, 127, 143, 167, 188, 199, 255, 314, 323, 383, 399, 419, 447, 503, 524, 575, 599, 629, 647, 699]), (7, [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 14, 15, 19, 20, 24, 26, 27, 29, 31, 34, 35, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 80, 89, 95, 99, 107, 111, 127, 134, 139, 143, 149, 161, 167, 174, 188, 191, 223, 224, 251, 255, 279, 314, 323, 349, 377, 404, 419, 431, 447, 479, 524, 566, 575, 599, 674, 799, 895, 1007]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 39, 44, 47, 53, 55, 59, 62, 63, 69, 71, 80, 83, 95, 104, 107, 111, 125, 134, 139, 143, 159, 167, 179, 191, 209, 223, 239, 242, 255, 269, 279, 287, 323, 335, 377, 383, 404, 419, 479, 485, 503, 511, 539, 559, 566, 629, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1343, 1439, 1511, 1535, 1619, 1700, 1727, 1791])], subDigits 0x797ffe0005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff711 17280 0x797ffe0005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff711000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL171 : gridL171.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH171 : Grid := ⟨11, 1291, (4, [0, 5, 8, 15, 30, 50, 180, 330]), [(10, [0, 330, 594, 825]), (11, [0, 176, 352, 704]), (0, [0, 77, 154, 231, 308]), (1, [0, 33, 132, 198, 297]), (3, [0, 16, 48, 160, 352]), (2, [0, 50, 75, 125, 150, 200, 275])], addDigits 0x29645224 8624 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH171 : gridH171.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R171
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need171 : Fin 14 → ℕ := ![143, 77, 891, 25, 1024, 27, 1, 1, 4725, 1, 1, 891, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base171 : Fin 14 → ℕ := ![143, 266112, 114048, 86400, 27648, 69120, 1, 1, 4725, 1, 1, 1140480, 304128, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels171 : Panels := ⟨1, 3456, 16080768, [], addDigits 0x7ffffffe 13280 0x0, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff868001fffa00000000000000000000000000000000000000000000000000000000000000000000000000000000000008ef, [4654, 4655, 4656, 4657]), (0x797ffe0005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff710, [4655, 4656, 4657, 4658])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs171 :
    Inputs 5443200000 840 412 6480000 5869651 0 1 need171 base171 gridL171 gridH171 panels171 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows171 : panels171.ok gridL171.out gridH171.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected171 : Needed14_171 :=
  bands doneL171 doneH171 inputs171 rows171
    (xs := needed14_171) (by decide +kernel)

end SunCheck14
end

-- Raster14R172
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL172 : Grid := ⟨5, 757, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 503, 524, 559, 566, 575, 639, 647, 671, 674]), [(3, [0, 1, 2, 3, 4, 5, 6, 7, 11, 15, 20, 23, 24, 26, 27, 29, 34, 35, 44, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 83, 95, 104, 111, 134, 161, 223, 255, 314, 319, 447]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 53, 55, 59, 69, 71, 80, 83, 89, 111, 134, 143, 159, 161, 167, 188, 239, 242, 251, 269, 279, 287, 314, 335, 359, 404, 419, 431, 447, 479, 503, 511, 566]), (5, [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 17, 26, 27, 31, 34, 39, 41, 55, 59, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 127, 139, 143, 159, 161, 167, 179, 188, 191, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755])], 0x3e800000000000000007fffffffffffffffffffffffffffffffddffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc17ffffffffffffffff800000000000000000000000000000002200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL172 : gridL172.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH172 : Grid := ⟨11, 1230, (9, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 24, 26, 29, 31, 35, 39, 44, 47, 49, 53, 59, 71, 74, 79, 89, 95, 99, 107, 119, 134, 143, 149, 159, 179, 199, 215, 239, 269, 287, 359, 431, 479, 539, 863, 899]), [(1, [0, 99, 297, 396, 693, 891]), (10, [0, 99, 297, 396, 693, 891]), (2, [0, 25, 50, 75, 125, 175, 200, 275, 375, 425, 575, 650, 875]), (4, [0, 3, 9, 12, 21, 27, 45, 57, 72, 93, 117, 147, 189, 237]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 187, 209, 253, 264, 286, 319, 341, 385, 429, 484, 517, 539, 583, 649, 693, 781, 814, 869, 979, 1045, 1089]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 286, 319, 341, 385, 429, 484, 517, 539, 583, 649, 693, 781, 814, 869, 979, 1045])], subDigits 0x7fdff29f3fdb7bffdfe7fcffddf3df7b5bf967fff7f4d7bff5fe7ff77dfdffe7ffff9ff5fe7dcfffffffffdffdff77fdfffffdff5ffff5ffffffffffdffdff7ff7fcffdfe7ffffdffbfffffffffff7ffffffffffffffffffffffffffffdffffdffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7deffffffff8 10808 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000500000000200000202000000080000000080000400400001001000000020200080000240c080210080084020010205820c000a2c06202000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH172 : gridH172.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R172
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need172 : Fin 14 → ℕ := ![146432, 77, 891, 25, 1, 27, 1, 1, 4838400, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base172 : Fin 14 → ℕ := ![146432, 11088, 99792, 25200, 1, 3024, 1, 1, 4838400, 1, 1008, 99792, 11088, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels172 : Panels := ⟨1, 1008, 1242868, [], subDigits 0x4 13120 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc17ffffffffffffffff8000000000000000000000000000000022002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1233, 1234, 1235]), (0x3e800000000000000007fffffffffffffffffffffffffffffffddffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1234, 1235, 1236])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs172 :
    Inputs 5443200000 840 832 6480000 40295941 4 1 need172 base172 gridL172 gridH172 panels172 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows172 : panels172.ok gridL172.out gridH172.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected172 : Needed14_172 :=
  bands doneL172 doneH172 inputs172 rows172
    (xs := needed14_172) (by decide +kernel)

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
theorem item128_0 : Run 14 5443200000 (5443200000/4) 638703741 650691741 :=
  selected128 (needed14_128[0]) (List.getElem_mem _)
theorem item129_0 : Run 14 5443200000 (5443200000/4) 505376136 505834920 :=
  selected129 (needed14_129[0]) (List.getElem_mem _)
theorem item129_1 : Run 14 5443200000 (5443200000/4) 506616840 506885544 :=
  selected129 (needed14_129[1]) (List.getElem_mem _)
theorem item130_0 : Run 14 5443200000 (5443200000/4) 509697801 524216025 :=
  selected130 (needed14_130[0]) (List.getElem_mem _)
theorem item131_0 : Run 14 5443200000 (5443200000/4) 612832279 625729207 :=
  selected131 (needed14_131[0]) (List.getElem_mem _)
theorem item134_0 : Run 14 5443200000 (5443200000/4) 462208974 472424046 :=
  selected134 (needed14_134[0]) (List.getElem_mem _)
theorem item134_1 : Run 14 5443200000 (5443200000/4) 472429230 472569198 :=
  selected134 (needed14_134[1]) (List.getElem_mem _)
theorem item135_0 : Run 14 5443200000 (5443200000/4) 543104937 553766049 :=
  selected135 (needed14_135[0]) (List.getElem_mem _)
theorem item136_0 : Run 14 5443200000 (5443200000/4) 430038923 437944523 :=
  selected136 (needed14_136[0]) (List.getElem_mem _)
theorem item137_0 : Run 14 5443200000 (5443200000/4) 117693497 126951257 :=
  selected137 (needed14_137[0]) (List.getElem_mem _)
theorem item138_0 : Run 14 5443200000 (5443200000/4) 454506493 465235753 :=
  selected138 (needed14_138[0]) (List.getElem_mem _)
theorem item145_0 : Run 14 5443200000 (5443200000/4) 578057759 583011071 :=
  selected145 (needed14_145[0]) (List.getElem_mem _)
theorem item146_0 : Run 14 5443200000 (5443200000/4) 192935013 200632983 :=
  selected146 (needed14_146[0]) (List.getElem_mem _)
theorem item147_0 : Run 14 5443200000 (5443200000/4) 581982598 589447342 :=
  selected147 (needed14_147[0]) (List.getElem_mem _)
theorem item148_0 : Run 14 5443200000 (5443200000/4) 382839247 390296647 :=
  selected148 (needed14_148[0]) (List.getElem_mem _)
theorem item149_0 : Run 14 5443200000 (5443200000/4) 16564644 22073076 :=
  selected149 (needed14_149[0]) (List.getElem_mem _)
theorem item150_0 : Run 14 5443200000 (5443200000/4) 192284928 194430348 :=
  selected150 (needed14_150[0]) (List.getElem_mem _)
theorem item151_0 : Run 14 5443200000 (5443200000/5) 140338216 151954984 :=
  selected151 (needed14_151[0]) (List.getElem_mem _)
theorem item152_0 : Run 14 5443200000 (5443200000/5) 264221441 275930936 :=
  selected152 (needed14_152[0]) (List.getElem_mem _)
theorem item153_0 : Run 14 5443200000 (5443200000/5) 254967337 266522797 :=
  selected153 (needed14_153[0]) (List.getElem_mem _)
theorem item154_0 : Run 14 5443200000 (5443200000/5) 387963015 394898343 :=
  selected154 (needed14_154[0]) (List.getElem_mem _)
theorem item156_0 : Run 14 5443200000 (5443200000/5) 79358789 85668869 :=
  selected156 (needed14_156[0]) (List.getElem_mem _)
theorem item159_0 : Run 14 5443200000 (5443200000/5) 535218863 543764687 :=
  selected159 (needed14_159[0]) (List.getElem_mem _)
theorem item159_1 : Run 14 5443200000 (5443200000/5) 544414091 544476839 :=
  selected159 (needed14_159[1]) (List.getElem_mem _)
theorem item159_2 : Run 14 5443200000 (5443200000/5) 543765443 543785855 :=
  selected159 (needed14_159[2]) (List.getElem_mem _)
theorem item160_0 : Run 14 5443200000 (5443200000/5) 287735237 291531977 :=
  selected160 (needed14_160[0]) (List.getElem_mem _)
theorem item162_0 : Run 14 5443200000 (5443200000/5) 462948281 466663211 :=
  selected162 (needed14_162[0]) (List.getElem_mem _)
theorem item164_0 : Run 14 5443200000 (5443200000/3) 906665635 906796315 :=
  selected164 (needed14_164[0]) (List.getElem_mem _)
theorem item164_1 : Run 14 5443200000 (5443200000/3) 907257475 907293115 :=
  selected164 (needed14_164[1]) (List.getElem_mem _)
theorem item165_0 : Run 14 5443200000 (5443200000/3) 906765395 907078739 :=
  selected165 (needed14_165[0]) (List.getElem_mem _)
theorem item165_1 : Run 14 5443200000 (5443200000/3) 907083347 907123667 :=
  selected165 (needed14_165[1]) (List.getElem_mem _)
theorem item165_2 : Run 14 5443200000 (5443200000/3) 906620243 906652499 :=
  selected165 (needed14_165[2]) (List.getElem_mem _)
theorem item167_0 : Run 14 5443200000 (5443200000/3) 515496778 527619238 :=
  selected167 (needed14_167[0]) (List.getElem_mem _)
theorem item168_0 : Run 14 5443200000 (5443200000/3) 509075879 521008583 :=
  selected168 (needed14_168[0]) (List.getElem_mem _)
theorem item169_0 : Run 14 5443200000 (5443200000/8) 4527260 10209020 :=
  selected169 (needed14_169[0]) (List.getElem_mem _)
theorem item170_0 : Run 14 5443200000 (5443200000/8) 10168107 16368747 :=
  selected170 (needed14_170[0]) (List.getElem_mem _)
theorem item170_1 : Run 14 5443200000 (5443200000/8) 16369227 16537707 :=
  selected170 (needed14_170[1]) (List.getElem_mem _)
theorem item171_0 : Run 14 5443200000 (5443200000/1) 2721528787 2721632467 :=
  selected171 (needed14_171[0]) (List.getElem_mem _)
theorem item172_0 : Run 14 5443200000 (5443200000/1) 5434015669 5444882917 :=
  selected172 (needed14_172[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1.H4 := by
  exact ⟨⟨⟨⟨⟨orient (d := 4) item128_0 (by decide),orient (d := 4) item129_0 (by decide)⟩,⟨orient (d := 4) item129_1 (by decide),orient (d := 4) item130_0 (by decide)⟩⟩,⟨⟨orient (d := 4) item131_0 (by decide),orient (d := 4) item134_0 (by decide)⟩,⟨orient (d := 4) item134_1 (by decide),⟨orient (d := 4) item135_0 (by decide),orient (d := 4) item136_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 4) item137_0 (by decide),orient (d := 4) item138_0 (by decide)⟩,⟨orient (d := 4) item145_0 (by decide),⟨orient (d := 4) item146_0 (by decide),orient (d := 4) item147_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 4) item148_0 (by decide),orient (d := 4) item149_0 (by decide)⟩,⟨orient (d := 4) item150_0 (by decide),⟨orient (d := 5) item151_0 (by decide),orient (d := 5) item152_0 (by decide)⟩⟩⟩⟩⟩,⟨⟨⟨⟨orient (d := 5) item153_0 (by decide),orient (d := 5) item154_0 (by decide)⟩,⟨orient (d := 5) item156_0 (by decide),⟨orient (d := 5) item159_0 (by decide),orient (d := 5) item159_1 (by decide)⟩⟩⟩,⟨⟨orient (d := 5) item159_2 (by decide),orient (d := 5) item160_0 (by decide)⟩,⟨orient (d := 5) item162_0 (by decide),⟨orient (d := 3) item164_0 (by decide),orient (d := 3) item164_1 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 3) item165_0 (by decide),orient (d := 3) item165_1 (by decide)⟩,⟨orient (d := 3) item165_2 (by decide),⟨orient (d := 3) item167_0 (by decide),orient (d := 3) item168_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 8) item169_0 (by decide),orient (d := 8) item170_0 (by decide)⟩,⟨orient (d := 8) item170_1 (by decide),⟨orient (d := 1) item171_0 (by decide),orient (d := 1) item172_0 (by decide)⟩⟩⟩⟩⟩⟩
