import OMAReductions.R_oeis_a372030_R1_H1_R2_H2_R1_H2_R1

/-!
A certificate for the stronger assertion that every integer from 1 to 600
occurs in the first 745 terms of https://oeis.org/A372030.

Starting with 1, append the pair (m, m+t), with t the next entry read from
the prefix. Precisely the positions in the union of the used mask and its
right shift by t are forbidden. Checking an entire interval of lower bits
therefore certifies minimality without scanning the list for each candidate.

The use of bit masks for verifying a greedy sequence was inspired by
https://github.com/lefttosolve2/open-math-agents/blob/88d91767b0d2ee4d7b7f8855c5d4beb9c12a5364/proofs/oeis-a247225.R1.H2.R2.H2.R1.H1.lean.
This certificate uses the shift rule above in place of divisibility tests.
-/

namespace Coverage372030
open OMA.S_oeis_a372030

-- Proposed entries in order, with 11 bits per entry, least significant first.
private def data : ℕ := 0x3814a91712ab7c4a7035293774a12052737249b0052636f49711924b6748afe52336548916d21b61482fb12035b47b0b11e357474f811c3544731811bb4f46af55193494630511734445af311633e4510a113b3f454f011233a44cff51133243eed510b2b43d08d0db26434ea90cb2142cf8d0a31b424e6d08319422fe107b1541ce4d06310416f350530940ce1d02b06408fc500303404de8ffafb3f8eccfcaf93f6dd0fc2f43eef20faaef3ecdacf9ae93dee78f72e43dad70f5ae03d4ef0f3adc3d0d48f2ad73c8e20f12d33c2d14ee2d13c0e54ecacc3bccf0ec2c73b4dc0ebabc3a4cc4e8abb3a0e38e72b4398c8ce5ab0394d54e4aaa38cc60e2aa7388d88df2a1382c3cdfa9c37acf4dca95370c04dba9236cd4cd928a368bdcd8a8835ec94d728235abb8d5a81354ce0d4a7b34eb88d2a74344c38cfa6f33cb58cea6b336c9ccba65330b28cb266334bcccaa5a326b04c925831cbf4c6a4f314ad4c4a51310b6cc324730aa98c1a42302bc4bfa3f300a74bf23b2fab18bd2362f2a38baa302ecb34ba22b2e69f4b62252dcab4b5a202d49e8b421c2ceb14b32172ca9b4b1a132c4a58b0a0d2ba988ae2092b6a78ad2032ae958ab1fe2a89f0a91fa2a2928a79f429ca30a59f229a8f8a49ec29098ca39e32808d0a29df27e9909e1dd27c88c9d1d62769209c1d426e8749b1cd26695c989c8264854981c725c8bc959c225a81c949bb24e8cc929b52487f4911b3242860901ac23c7c08e9a82368a48d1a32307988b9a022c8048a99c22876c8999421a8208619121673c8498b2107a48398720a70c819822047c48097b1fe6e87f17c1fa74c7c9781f46c07b9711ec7547a16d1e6698791691e26f0771641da664751601d6700741581cc630721531c6690701501be6106e94a1b86846b1461b25dc6a9431ae63c6a13d1a45bc689391a0640669341985786392f1945c06292c192554611231825c85f91f17c5305e9191745645c11116e5085b11216a57c5910a1624d45810615c510561001544a8548fb14c504528f5148470518ef1404a04f8e91364404e8e71344984b0e51324104a8de128438488db1243e0470d311a43c458cf1143b0440c810e3f0430c6106388410c01003c03e0bc0fe3683f0b90f63843d0b40f03383b8af0ea360390a80e0310388a70dc32c368a20d82ec3589e0d230c340970ca2ac318930c42cc3088f0be2842d08c0ba2b42c8850b02602b0810aa2702887909e2242707309a2402606f0941f42486a08c210228640821d8218600801d01e85c07c19c1e0570741981c0530721781b05006a16c190480621481804705e1501684205812c1503b04c110128340480fc118330400dc0f02b03a0b80d0280360a40b82203009c0b02102a07c0801c0260640701401a0480501101803c0480b00e0200280600800c01001
private def entry (i : ℕ) : ℕ := (data >>> (11*i)) % 2048
private def covered (s m : ℕ) : Bool :=
  Nat.beq ((2^m-1) &&& (s ||| 1)) (2^m-1)

private lemma covered_at {s m i : ℕ} (h : covered s m = true)
    (hi : 0 < i) (him : i < m) : s.testBit i = true := by
  rw [covered, Nat.beq_eq] at h
  have e := congrArg (fun z : ℕ => z.testBit i) h
  simpa [Nat.testBit_two_pow_sub_one, him, Nat.testBit_one_eq_true_iff_self_eq_zero,
    hi.ne'] using e

private def valid (k s : ℕ) : Bool :=
  let t := entry k
  let m := entry (2*k+1)
  decide (0 < t ∧ 0 < m ∧ s.testBit m = false ∧ s.testBit (m+t) = false ∧
    entry (2*k+2) = m+t) && covered (s ||| (s >>> t)) m

private def check : ℕ → ℕ → ℕ → Bool
  | 0, _, s => covered s 601
  | n+1, k, s => valid k s &&
      check n (k+1) (s ||| (2^entry (2*k+1) ||| 2^entry (2*k+2)))

private def Aligned (k s : ℕ) : Prop :=
  (∀ i < 2*k+1, (terms k).getD i 0 = entry i) ∧
  (∀ v, s.testBit v = true ↔ v ∈ terms k)

private lemma initial : Aligned 0 2 := by
  constructor
  · intro i hi
    have : i = 0 := by omega
    subst i
    decide +kernel
  · intro v
    change ((2:ℕ)^1).testBit v = true ↔ v ∈ [1]
    rw [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton, eq_comm]

private lemma len (k : ℕ) : (terms k).length = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private lemma advance {k s : ℕ} (align : Aligned k s) (h : valid k s = true) :
    Aligned (k+1) (s ||| (2^entry (2*k+1) ||| 2^entry (2*k+2))) := by
  obtain ⟨read, used⟩ := align
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht,hm,free,free',pair⟩,lower⟩ := h
  let m := entry (2*k+1)
  let t := entry k
  have hd : (terms k).getD k 0 = t := read k (by omega)
  have hc : OMA.S_oeis_a372030.choose (terms k) (k+1) = m := by
    unfold OMA.S_oeis_a372030.choose
    rw [Nat.add_sub_cancel, hd]
    have ok : 0 < m ∧ m ∉ terms k ∧ 0 < op m t ∧ op m t ∉ terms k ∧ op m t ≠ m := by
      unfold op
      refine ⟨hm, ?_, Nat.add_pos_left hm _, ?_, Nat.ne_of_gt (Nat.lt_add_of_pos_right ht)⟩
      · intro hmem
        exact Bool.noConfusion (free.symm.trans ((used m).mpr hmem))
      · intro hmem
        exact Bool.noConfusion (free'.symm.trans ((used (m+t)).mpr hmem))
    refine le_antisymm (Nat.sInf_le ok) (le_csInf ⟨m, ok⟩ ?_)
    rintro i ⟨hi, hu, _, hu', _⟩
    by_contra! hlt
    have bad := covered_at lower hi hlt
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, Nat.add_comm (entry k)] at bad
    exact bad.elim (fun h => hu ((used i).mp h)) (fun h => hu' ((used (i+t)).mp h))
  have he : terms (k+1) = terms k ++ [entry (2*k+1), entry (2*k+2)] := by
    rw [terms, hc, hd, pair]
    rfl
  unfold Aligned
  rw [he]
  constructor
  · intro i hi
    by_cases h : i < 2*k+1
    · rw [List.getD_append _ _ _ _ (by rw [len]; exact h), read i h]
    · rw [List.getD_append_right _ _ _ _ (by rw [len]; omega), len]
      rcases (show i = 2*k+1 ∨ i = 2*k+2 by omega) with rfl | rfl
      · rw [Nat.sub_self]; rfl
      · rw [show 2*k+2-(2*k+1) = 1 by omega]; rfl
  · intro v
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      used, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, eq_comm (a := v)]

private lemma verified {n k s : ℕ} (h : check n k s = true) (ha : Aligned k s) :
    ∀ v : ℕ, 0 < v → v ≤ 600 → v ∈ terms (k+n) := by
  induction n generalizing k s with
  | zero =>
    intro v hv hv'
    exact (ha.2 v).mp (covered_at h hv (by omega))
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rw [show k + (n+1) = k+1+n by omega]
    exact ih h.2 (advance ha h.1)

set_option maxHeartbeats 2000000 in
private lemma transcript : check 372 0 2 = true := by decide +kernel

theorem prefix_coverage {v : ℕ} (hv : 0 < v) (hv' : v ≤ 600) : v ∈ terms 372 :=
  verified transcript initial v hv hv'

private lemma stable {j k i : ℕ} (hj : j ≤ k) (hi : i < 2*j+1) :
    (terms k).getD i 0 = (terms j).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, terms, List.getD_append _ _ _ _ (by rw [len]; omega), ih]

theorem occurs {v : ℕ} (hv : 0 < v) (hv' : v ≤ 600) :
    ∃ i, 0 < i ∧ i ≤ 745 ∧ a i = v := by
  obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp (prefix_coverage hv hv')
  have he : (terms 372).getD i 0 = v := by rw [List.getD_eq_getElem _ _ hi, hi']
  rw [len] at hi
  refine ⟨i+1, by omega, by omega, ?_⟩
  rw [a, Nat.add_sub_cancel]
  rcases le_total 372 (i+1) with h|h
  · rw [stable h hi, he]
  · rw [← stable (i := i) h (by omega), he]

end Coverage372030

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro v _ _ hv' hv _ absent
  obtain ⟨i, hi, _, hi'⟩ := Coverage372030.occurs hv hv'
  exact (absent i hi hi').elim
