module

public import MinimalPrimesBase10.Defs
import Mathlib

namespace MinimalPrime

section Helpers

/-! ### Part 1: Kernel-fast Pratt / Lucas primality certificates -/

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModAux_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModAux fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    split_ifs with h0 heven
    · subst h0
      simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      rw [ih (e / 2) hhalf]
      have hdecomp : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [hdecomp, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      rw [ih (e / 2) hhalf]
      have hdecomp : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [hdecomp, pow_succ, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]

private lemma mem_of_prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, (∀ r ∈ l, r.Prime) → q ∣ l.prod → q ∈ l
  | [], _, hdvd => by
    simp at hdvd
    exact absurd hdvd hq.ne_one
  | r :: rs, hprimes, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqr | hqrs
    · have hr : r.Prime := hprimes r List.mem_cons_self
      rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp hqr]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem r (mem_of_prime_dvd_list_prod hq
        (fun x hx => hprimes x (List.mem_cons_of_mem r hx)) hqrs)

private lemma prime_of_lucas (p a : ℕ) (factors : List ℕ)
    (hp1 : 1 < p)
    (hp_lt : p < 2 ^ 30)
    (hprod : factors.prod = p - 1)
    (hprimes : ∀ q ∈ factors, q.Prime)
    (hpow1 : powModAux 30 a (p - 1) p = 1)
    (hpowq : factors.all (fun q => powModAux 30 a ((p - 1) / q) p != 1) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have h1 : a ^ (p - 1) % p = 1 % p := by
      rw [← powModAux_eq 30 a (p - 1) p (by omega), hpow1, Nat.mod_eq_of_lt hp1]
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
    simpa using hcast
  · intro q hq hdvd
    have hq_mem : q ∈ factors := mem_of_prime_dvd_list_prod hq hprimes (hprod.symm ▸ hdvd)
    have hq_ne : powModAux 30 a ((p - 1) / q) p ≠ 1 := by
      have := List.all_eq_true.mp hpowq q hq_mem
      simpa using this
    intro heq
    have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa using heq
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    have hdiv_lt : (p - 1) / q < 2 ^ 30 := by
      have := Nat.div_le_self (p - 1) q
      omega
    rw [Nat.mod_eq_of_lt hp1, ← powModAux_eq 30 a ((p - 1) / q) p hdiv_lt] at hcast
    exact hq_ne hcast

private lemma prime_2 : Nat.Prime 2 := by norm_num
private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_11 : Nat.Prime 11 := by norm_num
private lemma prime_13 : Nat.Prime 13 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_23 : Nat.Prime 23 := by norm_num
private lemma prime_29 : Nat.Prime 29 := by norm_num
private lemma prime_37 : Nat.Prime 37 := by norm_num
private lemma prime_41 : Nat.Prime 41 := by norm_num
private lemma prime_47 : Nat.Prime 47 := by norm_num
private lemma prime_61 : Nat.Prime 61 := by norm_num
private lemma prime_67 : Nat.Prime 67 := by norm_num
private lemma prime_89 : Nat.Prime 89 := by norm_num
private lemma prime_173 : Nat.Prime 173 := by norm_num
private lemma prime_193 : Nat.Prime 193 := by norm_num
private lemma prime_197 : Nat.Prime 197 := by norm_num
private lemma prime_409 : Nat.Prime 409 := by norm_num
private lemma prime_449 : Nat.Prime 449 := by norm_num
private lemma prime_499 : Nat.Prime 499 := by norm_num
private lemma prime_643 : Nat.Prime 643 := by norm_num
private lemma prime_829 : Nat.Prime 829 := by norm_num
private lemma prime_881 : Nat.Prime 881 := by norm_num
private lemma prime_991 : Nat.Prime 991 := by norm_num

private lemma prime_6469 : Nat.Prime 6469 :=
  prime_of_lucas 6469 2 [2, 2, 3, 7, 7, 11] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_7
        · exact prime_7
        · exact prime_11)
    (by decide) (by decide)

private lemma prime_6949 : Nat.Prime 6949 :=
  prime_of_lucas 6949 2 [2, 2, 3, 3, 193] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_3
        · exact prime_193)
    (by decide) (by decide)

private lemma prime_9001 : Nat.Prime 9001 :=
  prime_of_lucas 9001 7 [2, 2, 2, 3, 3, 5, 5, 5] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_3
        · exact prime_5
        · exact prime_5
        · exact prime_5)
    (by decide) (by decide)

private lemma prime_9049 : Nat.Prime 9049 :=
  prime_of_lucas 9049 7 [2, 2, 2, 3, 13, 29] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_13
        · exact prime_29)
    (by decide) (by decide)

private lemma prime_9649 : Nat.Prime 9649 :=
  prime_of_lucas 9649 7 [2, 2, 2, 2, 3, 3, 67] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_3
        · exact prime_67)
    (by decide) (by decide)

private lemma prime_9949 : Nat.Prime 9949 :=
  prime_of_lucas 9949 2 [2, 2, 3, 829] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_829)
    (by decide) (by decide)

private lemma prime_60649 : Nat.Prime 60649 :=
  prime_of_lucas 60649 11 [2, 2, 2, 3, 7, 19, 19] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_7
        · exact prime_19
        · exact prime_19)
    (by decide) (by decide)

private lemma prime_666649 : Nat.Prime 666649 :=
  prime_of_lucas 666649 17 [2, 2, 2, 3, 3, 47, 197] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_3
        · exact prime_47
        · exact prime_197)
    (by decide) (by decide)

private lemma prime_78889 : Nat.Prime 78889 :=
  prime_of_lucas 78889 11 [2, 2, 2, 3, 19, 173] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_19
        · exact prime_173)
    (by decide) (by decide)

private lemma prime_946669 : Nat.Prime 946669 :=
  prime_of_lucas 946669 2 [2, 2, 3, 78889] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_78889)
    (by decide) (by decide)

private lemma prime_138889 : Nat.Prime 138889 :=
  prime_of_lucas 138889 38 [2, 2, 2, 3, 3, 3, 643] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_3
        · exact prime_3
        · exact prime_643)
    (by decide) (by decide)

private lemma prime_60000049 : Nat.Prime 60000049 :=
  prime_of_lucas 60000049 17 [2, 2, 2, 2, 3, 3, 3, 138889] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_3
        · exact prime_3
        · exact prime_138889)
    (by decide) (by decide)

private lemma prime_22541 : Nat.Prime 22541 :=
  prime_of_lucas 22541 3 [2, 2, 5, 7, 7, 23] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_5
        · exact prime_7
        · exact prime_7
        · exact prime_23)
    (by decide) (by decide)

private lemma prime_66000049 : Nat.Prime 66000049 :=
  prime_of_lucas 66000049 13 [2, 2, 2, 2, 3, 61, 22541] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_61
        · exact prime_22541)
    (by decide) (by decide)

private lemma prime_1387501 : Nat.Prime 1387501 :=
  prime_of_lucas 1387501 2 [2, 2, 3, 5, 5, 5, 5, 5, 37] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_5
        · exact prime_5
        · exact prime_5
        · exact prime_5
        · exact prime_5
        · exact prime_37)
    (by decide) (by decide)

private lemma prime_66600049 : Nat.Prime 66600049 :=
  prime_of_lucas 66600049 7 [2, 2, 2, 2, 3, 1387501] (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_2
        · exact prime_3
        · exact prime_1387501)
    (by decide) (by decide)

/-! ### Part 2: Kernel-fast minimality checker for the 26 base-10 minimal primes -/

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 41, 61, 79, 257]

private def isCompositeWitness (n : ℕ) : Bool :=
  Nat.blt n 2 || smallPrimes.any (fun d => Nat.blt d n && (n % d == 0))

private lemma smallPrimes_gt_one : ∀ d ∈ smallPrimes, 1 < d := by decide

private lemma not_prime_of_isCompositeWitness {n : ℕ} (h : isCompositeWitness n = true) :
    ¬ n.Prime := by
  intro hp
  unfold isCompositeWitness at h
  rw [Bool.or_eq_true] at h
  rcases h with hlt | hany
  · have : n < 2 := Nat.blt_eq.mp hlt
    have := hp.two_le
    omega
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨d, hd_mem, hd_chk⟩
    rw [Bool.and_eq_true] at hd_chk
    have hd_lt : d < n := Nat.blt_eq.mp hd_chk.1
    have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd_chk.2)
    have hd_gt : 1 < d := smallPrimes_gt_one d hd_mem
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega

private def checkProperSublists : List ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | [], dropped, acc, _, lastDigit =>
    !dropped || (lastDigit == 0) || isCompositeWitness acc
  | d :: rest, dropped, acc, place, lastDigit =>
    checkProperSublists rest true acc place lastDigit &&
    checkProperSublists rest dropped (acc + d * place) (place * 10) d

private lemma checkProperSublists_sound :
    ∀ {l s : List ℕ}, s.Sublist l →
      ∀ (dropped : Bool) (acc place lastDigit : ℕ),
        checkProperSublists l dropped acc place lastDigit = true →
        (dropped = true ∨ s ≠ l) →
        (s = [] → lastDigit ≠ 0) →
        (∀ h : s ≠ [], s.getLast h ≠ 0) →
        isCompositeWitness (acc + Nat.ofDigits 10 s * place) = true := by
  intro l s hsub
  induction hsub with
  | slnil =>
    intro dropped acc place lastDigit hchk hdrop hnil _
    have hd : dropped = true := by
      rcases hdrop with h | h
      · exact h
      · exact absurd rfl h
    have hl : lastDigit ≠ 0 := hnil rfl
    simp only [checkProperSublists, hd, Bool.not_true, Bool.false_or,
      beq_eq_false_iff_ne.mpr hl] at hchk
    simpa [Nat.ofDigits] using hchk
  | @cons l₁ l₂ a hsub ih =>
    intro dropped acc place lastDigit hchk _ hnil hne
    simp only [checkProperSublists, Bool.and_eq_true] at hchk
    exact ih true acc place lastDigit hchk.1 (Or.inl rfl) hnil hne
  | @cons_cons l₁ l₂ a hsub ih =>
    intro dropped acc place lastDigit hchk hdrop _ hne
    simp only [checkProperSublists, Bool.and_eq_true] at hchk
    have hdrop' : dropped = true ∨ l₁ ≠ l₂ := by
      rcases hdrop with h | h
      · exact Or.inl h
      · exact Or.inr (fun heq => h (congrArg (a :: ·) heq))
    have hnil' : l₁ = [] → a ≠ 0 := by
      intro h0
      subst h0
      exact hne (List.cons_ne_nil a [])
    have hne' : ∀ h : l₁ ≠ [], l₁.getLast h ≠ 0 := by
      intro h
      have := hne (List.cons_ne_nil a l₁)
      simpa [List.getLast_cons h] using this
    have hres := ih dropped (acc + a * place) (place * 10) a hchk.2 hdrop' hnil' hne'
    have heq : (acc + a * place) + Nat.ofDigits 10 l₁ * (place * 10) =
        acc + Nat.ofDigits 10 (a :: l₁) * place := by
      rw [Nat.ofDigits_cons]
      ring
    rwa [heq] at hres

private lemma digits_ten_eq (p : ℕ) (l : List ℕ)
    (hval : Nat.ofDigits 10 l = p)
    (hlt : l.all (fun d => Nat.blt d 10) = true)
    (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    Nat.digits 10 p = l := by
  rw [← hval]
  apply Nat.digits_ofDigits 10 (by omega) l
  · intro d hd
    exact Nat.blt_eq.mp (List.all_eq_true.mp hlt d hd)
  · exact hlast

private lemma isMinimalPrimeInBase_of_check (p : ℕ) (hp : p.Prime)
    (l : List ℕ) (hval : Nat.ofDigits 10 l = p)
    (hlt : l.all (fun d => Nat.blt d 10) = true)
    (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0)
    (hchk : checkProperSublists l false 0 1 0 = true) :
    IsMinimalPrimeInBase 10 p := by
  have hl : Nat.digits 10 p = l := digits_ten_eq p l hval hlt hlast
  refine ⟨by omega, hp, ?_⟩
  rintro ⟨q, hq, hne, hsub⟩
  rw [hl] at hsub
  have hne_list : Nat.digits 10 q ≠ l := by
    intro heq
    have := congrArg (Nat.ofDigits 10) (heq.trans hl.symm)
    rw [Nat.ofDigits_digits, Nat.ofDigits_digits] at this
    exact hne this
  have hne_nil : Nat.digits 10 q ≠ [] := by
    intro h0
    exact hq.ne_zero (Nat.digits_eq_nil_iff_eq_zero.mp h0)
  have hqlast : ∀ h : Nat.digits 10 q ≠ [], (Nat.digits 10 q).getLast h ≠ 0 := fun _ =>
    Nat.getLast_digit_ne_zero 10 hq.ne_zero
  have hcomp := checkProperSublists_sound hsub false 0 1 0 hchk (Or.inr hne_list)
    (fun h0 => absurd h0 hne_nil) hqlast
  rw [zero_add, mul_one, Nat.ofDigits_digits] at hcomp
  exact not_prime_of_isCompositeWitness hcomp hq

/-! ### Part 3: MSB-first digit arithmetic and decision tree for completeness -/

private def ofDigitsMSB (l : List ℕ) : ℕ :=
  l.foldl (fun acc d => 10 * acc + d) 0

private lemma ofDigitsMSB_append_singleton (l : List ℕ) (d : ℕ) :
    ofDigitsMSB (l ++ [d]) = 10 * ofDigitsMSB l + d := by
  simp [ofDigitsMSB]

private lemma ofDigitsMSB_reverse (l : List ℕ) :
    ofDigitsMSB l.reverse = Nat.ofDigits 10 l := by
  induction l with
  | nil => rfl
  | cons d t ih =>
    rw [List.reverse_cons, ofDigitsMSB_append_singleton, ih, Nat.ofDigits_cons]
    ring

private lemma ofDigitsMSB_digits_reverse (n : ℕ) :
    ofDigitsMSB (Nat.digits 10 n).reverse = n := by
  rw [ofDigitsMSB_reverse, Nat.ofDigits_digits]

private lemma ofDigitsMSB_mod_three (l : List ℕ) :
    ofDigitsMSB l % 3 = l.sum % 3 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l d ih =>
    rw [ofDigitsMSB_append_singleton, List.sum_append, List.sum_singleton]
    omega

private lemma ofDigitsMSB_four_six_ge (c : ℕ) :
    4 ≤ ofDigitsMSB (4 :: List.replicate c 6) := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [List.replicate_succ', ← List.cons_append, ofDigitsMSB_append_singleton]
    omega

private lemma ofDigitsMSB_four_six_mod_seven (c : ℕ) :
    ofDigitsMSB (4 :: List.replicate c 6) % 7 = 4 := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [List.replicate_succ', ← List.cons_append, ofDigitsMSB_append_singleton]
    omega

private lemma not_prime_ofDigitsMSB_four_six_nine (c : ℕ) :
    ¬ (ofDigitsMSB (4 :: List.replicate c 6 ++ [9])).Prime := by
  intro hp
  have hmod : ofDigitsMSB ((4 :: List.replicate c 6) ++ [9]) % 7 = 0 := by
    rw [ofDigitsMSB_append_singleton]
    have := ofDigitsMSB_four_six_mod_seven c
    omega
  have hdvd : 7 ∣ ofDigitsMSB (4 :: List.replicate c 6 ++ [9]) :=
    Nat.dvd_of_mod_eq_zero hmod
  have hge : 49 ≤ ofDigitsMSB (4 :: List.replicate c 6 ++ [9]) := by
    rw [ofDigitsMSB_append_singleton]
    have := ofDigitsMSB_four_six_ge c
    omega
  rcases hp.eq_one_or_self_of_dvd 7 hdvd with h1 | h7 <;> omega

private lemma exists_init_last {α : Type*} :
    ∀ {l : List α}, l ≠ [] → ∃ init last, l = init ++ [last]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: t, _ => by
    obtain ⟨init, last, h⟩ := exists_init_last (List.cons_ne_nil b t)
    exact ⟨a :: init, last, by rw [h]; rfl⟩

private lemma sublist_replicate_of_le {a : ℕ} :
    ∀ {k n : ℕ}, k ≤ n → (List.replicate k a).Sublist (List.replicate n a)
  | 0, _, _ => List.nil_sublist _
  | k + 1, 0, h => by omega
  | k + 1, n + 1, h =>
    List.Sublist.cons_cons a (sublist_replicate_of_le (by omega))

private lemma eq_replicate_append_replicate_of_no_06 {l : List ℕ}
    (hmem : ∀ x ∈ l, x = 0 ∨ x = 6) (hno06 : ¬ [0, 6].Sublist l) :
    ∃ a b : ℕ, l = List.replicate a 6 ++ List.replicate b 0 := by
  induction l with
  | nil => exact ⟨0, 0, rfl⟩
  | cons x t ih =>
    have ht_mem : ∀ y ∈ t, y = 0 ∨ y = 6 := fun y hy => hmem y (List.mem_cons_of_mem x hy)
    rcases hmem x List.mem_cons_self with rfl | rfl
    · have hno6 : 6 ∉ t := fun h6 =>
        hno06 (List.Sublist.cons_cons 0 (List.singleton_sublist.mpr h6))
      have ht_rep : t = List.replicate t.length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun y hy => (ht_mem y hy).resolve_right (fun h => hno6 (h ▸ hy))⟩
      exact ⟨0, t.length + 1, by rw [List.replicate_zero, List.nil_append, List.replicate_succ, ← ht_rep]⟩
    · have ht_no06 : ¬ [0, 6].Sublist t := fun h => hno06 (List.Sublist.cons 6 h)
      obtain ⟨a, b, ht_eq⟩ := ih ht_mem ht_no06
      exact ⟨a + 1, b, by rw [ht_eq, List.replicate_succ, List.cons_append]⟩

private lemma eq_replicate_append_replicate_of_no_606
    {l : List ℕ} (hmem : ∀ x ∈ l, x = 0 ∨ x = 6)
    (hne : l ≠ []) (hhead : l.head hne ≠ 0)
    (hno606 : ¬ [6, 0, 6].Sublist l) :
    ∃ a b : ℕ, 1 ≤ a ∧ l = List.replicate a 6 ++ List.replicate b 0 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons h t =>
    have hh : h = 6 := (hmem h List.mem_cons_self).resolve_left hhead
    subst hh
    have ht_mem : ∀ y ∈ t, y = 0 ∨ y = 6 := fun y hy => hmem y (List.mem_cons_of_mem 6 hy)
    have ht_no06 : ¬ [0, 6].Sublist t := fun hsub =>
      hno606 (List.Sublist.cons_cons 6 hsub)
    obtain ⟨a, b, ht_eq⟩ := eq_replicate_append_replicate_of_no_06 ht_mem ht_no06
    exact ⟨a + 1, b, by omega, by rw [ht_eq, List.replicate_succ, List.cons_append]⟩

private lemma not_sublist_rev_of_minimal {p q : ℕ} (hmin : IsMinimalPrimeInBase 10 p)
    (hq : q.Prime) (hne : q ≠ p) (pat : List ℕ)
    (hval : Nat.ofDigits 10 pat.reverse = q)
    (hlt : pat.reverse.all (fun d => Nat.blt d 10) = true)
    (hlast : ∀ h : pat.reverse ≠ [], pat.reverse.getLast h ≠ 0) :
    ¬ pat.Sublist (Nat.digits 10 p).reverse := by
  intro hsub
  apply hmin.2.2
  refine ⟨q, hq, hne, ?_⟩
  have hdig : Nat.digits 10 q = pat.reverse := digits_ten_eq q pat.reverse hval hlt hlast
  rw [hdig, ← List.reverse_sublist, List.reverse_reverse]
  exact hsub

private lemma not_prime_of_three_dvd_sum {p : ℕ} (hp : p.Prime) (hp_ne3 : p ≠ 3)
    (hsum : (Nat.digits 10 p).reverse.sum % 3 = 0) : False := by
  have hmod : p % 3 = 0 := by
    rw [← ofDigitsMSB_digits_reverse p, ofDigitsMSB_mod_three, hsum]
  have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega

private lemma not_prime_of_digits_eq {p : ℕ} (hp : p.Prime)
    {pat : List ℕ} (hd : (Nat.digits 10 p).reverse = pat)
    (hcomp : isCompositeWitness (ofDigitsMSB pat) = true) : False := by
  have hp_eq : p = ofDigitsMSB pat := by
    rw [← ofDigitsMSB_digits_reverse p, hd]
  rw [hp_eq] at hp
  exact not_prime_of_isCompositeWitness hcomp hp

end Helpers

/-- Explicit base-$10$ minimal prime set (Shallit 2000, `OEIS A071062`): the primes satisfying
`IsMinimalPrimeInBase 10 p` are precisely the $26$ integers listed below. -/
public theorem base_ten_minimal_primes_eq :
    {p : ℕ | IsMinimalPrimeInBase 10 p} =
      {2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
        9949, 60649, 666649, 946669, 60000049, 66000049, 66600049} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · -- Direction ⊆: every base-10 minimal prime is one of the 26 numbers
    intro hmin
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne2, hne3, hne5, hne7, hne11, hne19, hne41, hne61, hne89,
      hne409, hne449, hne499, hne881, hne991, hne6469, hne6949, hne9001, hne9049,
      hne9649, hne9949, hne60649, hne666649, hne946669, hne60000049, hne66000049, hne66600049⟩
    have hp : p.Prime := hmin.2.1
    set d := (Nat.digits 10 p).reverse with hd_def
    have hd_ne_nil : d ≠ [] := by
      simp [hd_def, Nat.digits_eq_nil_iff_eq_zero, hp.ne_zero]
    have hd_head_ne0 : d.head hd_ne_nil ≠ 0 := by
      have hne_dig : Nat.digits 10 p ≠ [] := by
        simpa [Nat.digits_eq_nil_iff_eq_zero] using hp.ne_zero
      have hlast : (Nat.digits 10 p).getLast hne_dig ≠ 0 :=
        Nat.getLast_digit_ne_zero 10 hp.ne_zero
      simpa [hd_def, List.head_reverse] using hlast
    have hd_lt10 : ∀ x ∈ d, x < 10 := by
      intro x hx
      exact Nat.digits_lt_base (by omega) (List.mem_reverse.mp hx)
    -- Forbidden patterns from the 26 primes
    have hno2 : ¬ [2].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_2 hne2.symm [2] (by decide) (by decide) (by decide)
    have hno3 : ¬ [3].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_3 hne3.symm [3] (by decide) (by decide) (by decide)
    have hno5 : ¬ [5].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_5 hne5.symm [5] (by decide) (by decide) (by decide)
    have hno7 : ¬ [7].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_7 hne7.symm [7] (by decide) (by decide) (by decide)
    have hno11 : ¬ [1, 1].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_11 hne11.symm [1, 1] (by decide) (by decide) (by decide)
    have hno19 : ¬ [1, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_19 hne19.symm [1, 9] (by decide) (by decide) (by decide)
    have hno41 : ¬ [4, 1].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_41 hne41.symm [4, 1] (by decide) (by decide) (by decide)
    have hno61 : ¬ [6, 1].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_61 hne61.symm [6, 1] (by decide) (by decide) (by decide)
    have hno89 : ¬ [8, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_89 hne89.symm [8, 9] (by decide) (by decide) (by decide)
    have hno409 : ¬ [4, 0, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_409 hne409.symm [4, 0, 9] (by decide) (by decide) (by decide)
    have hno449 : ¬ [4, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_449 hne449.symm [4, 4, 9] (by decide) (by decide) (by decide)
    have hno499 : ¬ [4, 9, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_499 hne499.symm [4, 9, 9] (by decide) (by decide) (by decide)
    have hno881 : ¬ [8, 8, 1].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_881 hne881.symm [8, 8, 1] (by decide) (by decide) (by decide)
    have hno991 : ¬ [9, 9, 1].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_991 hne991.symm [9, 9, 1] (by decide) (by decide) (by decide)
    have hno6469 : ¬ [6, 4, 6, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_6469 hne6469.symm [6, 4, 6, 9] (by decide) (by decide) (by decide)
    have hno6949 : ¬ [6, 9, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_6949 hne6949.symm [6, 9, 4, 9] (by decide) (by decide) (by decide)
    have hno9001 : ¬ [9, 0, 0, 1].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_9001 hne9001.symm [9, 0, 0, 1] (by decide) (by decide) (by decide)
    have hno9049 : ¬ [9, 0, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_9049 hne9049.symm [9, 0, 4, 9] (by decide) (by decide) (by decide)
    have hno9649 : ¬ [9, 6, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_9649 hne9649.symm [9, 6, 4, 9] (by decide) (by decide) (by decide)
    have hno9949 : ¬ [9, 9, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_9949 hne9949.symm [9, 9, 4, 9] (by decide) (by decide) (by decide)
    have hno60649 : ¬ [6, 0, 6, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_60649 hne60649.symm [6, 0, 6, 4, 9] (by decide) (by decide) (by decide)
    have hno666649 : ¬ [6, 6, 6, 6, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_666649 hne666649.symm [6, 6, 6, 6, 4, 9] (by decide) (by decide) (by decide)
    have hno946669 : ¬ [9, 4, 6, 6, 6, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_946669 hne946669.symm [9, 4, 6, 6, 6, 9] (by decide) (by decide) (by decide)
    have hno60000049 : ¬ [6, 0, 0, 0, 0, 0, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_60000049 hne60000049.symm [6, 0, 0, 0, 0, 0, 4, 9] (by decide) (by decide) (by decide)
    have hno66000049 : ¬ [6, 6, 0, 0, 0, 0, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_66000049 hne66000049.symm [6, 6, 0, 0, 0, 0, 4, 9] (by decide) (by decide) (by decide)
    have hno66600049 : ¬ [6, 6, 6, 0, 0, 0, 4, 9].Sublist d :=
      not_sublist_rev_of_minimal hmin prime_66600049 hne66600049.symm [6, 6, 6, 0, 0, 0, 4, 9] (by decide) (by decide) (by decide)
    -- Every digit of d lies in {0, 1, 4, 6, 8, 9}
    have hd_digits : ∀ x ∈ d, x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9 := by
      intro x hx
      have hlt := hd_lt10 x hx
      have h2 : x ≠ 2 := fun h => hno2 (List.singleton_sublist.mpr (h ▸ hx))
      have h3 : x ≠ 3 := fun h => hno3 (List.singleton_sublist.mpr (h ▸ hx))
      have h5 : x ≠ 5 := fun h => hno5 (List.singleton_sublist.mpr (h ▸ hx))
      have h7 : x ≠ 7 := fun h => hno7 (List.singleton_sublist.mpr (h ▸ hx))
      omega
    -- Split d = init ++ [last]
    obtain ⟨init, last, hd_eq⟩ := exists_init_last hd_ne_nil
    -- last = p % 10, so last is odd and not 5, hence last ∈ {1, 9}
    have hlast_mod : last = p % 10 := by
      have hp_eq : p = 10 * ofDigitsMSB init + last := by
        rw [← ofDigitsMSB_digits_reverse p, ← hd_def, hd_eq, ofDigitsMSB_append_singleton]
      have hlast_lt : last < 10 := hd_lt10 last (by rw [hd_eq]; simp)
      omega
    have hnot_even : p % 2 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    have hnot_five : p % 5 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5 <;> omega
    have hlast_19 : last = 1 ∨ last = 9 := by
      have hmem := hd_digits last (by rw [hd_eq]; simp)
      omega
    rcases hlast_19 with rfl | rfl
    · -- CASE 1: d = init ++ [1]
      have hinit_ne_nil : init ≠ [] := by
        rintro rfl
        exact not_prime_of_digits_eq hp hd_eq (by decide)
      have hinit_head_ne0 : init.head hinit_ne_nil ≠ 0 := by
        simpa [hd_eq, List.head_append_of_ne_nil hinit_ne_nil] using hd_head_ne0
      have hinit_digits : ∀ x ∈ init, x = 0 ∨ x = 8 ∨ x = 9 := by
        intro x hx
        have hmem := hd_digits x (by rw [hd_eq]; exact List.mem_append_left [1] hx)
        have hne1 : x ≠ 1 := fun h => hno11 (by
          rw [hd_eq]; exact (List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _))
        have hne4 : x ≠ 4 := fun h => hno41 (by
          rw [hd_eq]; exact (List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _))
        have hne6 : x ≠ 6 := fun h => hno61 (by
          rw [hd_eq]; exact (List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _))
        omega
      cases hinit_cases : init with
      | nil => exact absurd hinit_cases hinit_ne_nil
      | cons h t =>
        have hh_89 : h = 8 ∨ h = 9 := by
          have hmem := hinit_digits h (by rw [hinit_cases]; exact List.mem_cons_self)
          have hne0 : h ≠ 0 := by simpa [hinit_cases] using hinit_head_ne0
          omega
        rw [hinit_cases] at hd_eq hinit_digits
        rcases hh_89 with rfl | rfl
        · -- Subcase 1a: init = 8 :: t
          have ht_zero : ∀ x ∈ t, x = 0 := by
            intro x hx
            have hmem := hinit_digits x (List.mem_cons_of_mem 8 hx)
            have hne8 : x ≠ 8 := fun h => hno881 (by
              rw [hd_eq, List.cons_append]
              exact List.Sublist.cons_cons 8
                ((List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _)))
            have hne9 : x ≠ 9 := fun h => hno89 (by
              rw [hd_eq, List.cons_append]
              exact List.Sublist.cons_cons 8
                ((List.singleton_sublist.mpr (h ▸ hx)).trans (List.sublist_append_left t [1])))
            omega
          have ht_rep : t = List.replicate t.length 0 := List.eq_replicate_iff.mpr ⟨rfl, ht_zero⟩
          apply not_prime_of_three_dvd_sum hp hne3
          rw [← hd_def, hd_eq, ht_rep]
          simp
        · -- Subcase 1b: init = 9 :: t
          have ht_08 : ∀ x ∈ t, x = 0 ∨ x = 8 := by
            intro x hx
            have hmem := hinit_digits x (List.mem_cons_of_mem 9 hx)
            have hne9 : x ≠ 9 := fun h => hno991 (by
              rw [hd_eq, List.cons_append]
              exact List.Sublist.cons_cons 9
                ((List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _)))
            omega
          by_cases h8 : 8 ∈ t
          · obtain ⟨t₁, t₂, ht_eq⟩ := List.append_of_mem h8
            have ht₁_zero : ∀ x ∈ t₁, x = 0 := by
              intro x hx
              have hmem := ht_08 x (by rw [ht_eq]; simp [hx])
              have hne8 : x ≠ 8 := fun h => hno881 (by
                rw [hd_eq, ht_eq, List.cons_append]
                apply List.Sublist.cons 9
                have h1 : [8].Sublist t₁ := List.singleton_sublist.mpr (h ▸ hx)
                have h2 : [8, 1].Sublist (8 :: t₂ ++ [1]) := by
                  rw [List.cons_append]
                  exact List.Sublist.cons_cons 8 (List.sublist_append_right t₂ [1])
                rw [List.append_assoc]
                exact h1.append h2)
              omega
            have ht₂_zero : ∀ x ∈ t₂, x = 0 := by
              intro x hx
              have hmem := ht_08 x (by rw [ht_eq]; simp [hx])
              have hne8 : x ≠ 8 := fun h => hno881 (by
                rw [hd_eq, ht_eq, List.cons_append]
                apply List.Sublist.cons 9
                rw [List.append_assoc]
                have h2 : [8, 8, 1].Sublist (8 :: t₂ ++ [1]) := by
                  rw [List.cons_append]
                  exact List.Sublist.cons_cons 8
                    ((List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl [1]))
                exact h2.trans (List.sublist_append_right t₁ _))
              omega
            have ht₁_rep : t₁ = List.replicate t₁.length 0 := List.eq_replicate_iff.mpr ⟨rfl, ht₁_zero⟩
            have ht₂_rep : t₂ = List.replicate t₂.length 0 := List.eq_replicate_iff.mpr ⟨rfl, ht₂_zero⟩
            apply not_prime_of_three_dvd_sum hp hne3
            rw [← hd_def, hd_eq, ht_eq, ht₁_rep, ht₂_rep]
            simp
          · have ht_zero : ∀ x ∈ t, x = 0 := fun x hx =>
              (ht_08 x hx).resolve_right (fun h => h8 (h ▸ hx))
            have ht_rep : t = List.replicate t.length 0 := List.eq_replicate_iff.mpr ⟨rfl, ht_zero⟩
            rw [ht_rep] at hd_eq
            match ha : t.length with
            | 0 =>
              rw [ha] at hd_eq
              exact not_prime_of_digits_eq hp hd_eq (by decide)
            | 1 =>
              rw [ha] at hd_eq
              exact not_prime_of_digits_eq hp hd_eq (by decide)
            | a + 2 =>
              rw [ha] at hd_eq
              apply hno9001
              rw [hd_eq, List.cons_append]
              exact List.Sublist.cons_cons 9
                ((sublist_replicate_of_le (a := 0) (k := 2) (n := a + 2) (by omega)).append
                  (List.Sublist.refl _))
    · -- CASE 2: d = init ++ [9]
      have hinit_ne_nil : init ≠ [] := by
        rintro rfl
        exact not_prime_of_digits_eq hp hd_eq (by decide)
      have hinit_head_ne0 : init.head hinit_ne_nil ≠ 0 := by
        simpa [hd_eq, List.head_append_of_ne_nil hinit_ne_nil] using hd_head_ne0
      have hinit_digits : ∀ x ∈ init, x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 9 := by
        intro x hx
        have hmem := hd_digits x (by rw [hd_eq]; exact List.mem_append_left [9] hx)
        have hne1 : x ≠ 1 := fun h => hno19 (by
          rw [hd_eq]; exact (List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _))
        have hne8 : x ≠ 8 := fun h => hno89 (by
          rw [hd_eq]; exact (List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _))
        omega
      by_cases h4 : 4 ∈ init
      · -- Subcase 2b: 4 ∈ init, split init = pref ++ 4 :: suff
        obtain ⟨pref, suff, hinit_eq⟩ := List.append_of_mem h4
        rw [hinit_eq] at hd_eq
        have hsuff_6 : ∀ x ∈ suff, x = 6 := by
          intro x hx
          have hmem := hinit_digits x (by rw [hinit_eq]; simp [hx])
          have hne0 : x ≠ 0 := fun h => hno409 (by
            rw [hd_eq, List.append_assoc, List.cons_append]
            exact (List.Sublist.cons_cons 4
              ((List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _))).trans
              (List.sublist_append_right pref _))
          have hne4 : x ≠ 4 := fun h => hno449 (by
            rw [hd_eq, List.append_assoc, List.cons_append]
            exact (List.Sublist.cons_cons 4
              ((List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _))).trans
              (List.sublist_append_right pref _))
          have hne9 : x ≠ 9 := fun h => hno499 (by
            rw [hd_eq, List.append_assoc, List.cons_append]
            exact (List.Sublist.cons_cons 4
              ((List.singleton_sublist.mpr (h ▸ hx)).append (List.Sublist.refl _))).trans
              (List.sublist_append_right pref _))
          omega
        have hpref_069 : ∀ x ∈ pref, x = 0 ∨ x = 6 ∨ x = 9 := by
          intro x hx
          have hmem := hinit_digits x (by rw [hinit_eq]; simp [hx])
          have hne4 : x ≠ 4 := fun h => hno449 (by
            rw [hd_eq, List.append_assoc, List.cons_append]
            have h1 : [4].Sublist pref := List.singleton_sublist.mpr (h ▸ hx)
            have h2 : [4, 9].Sublist (4 :: (suff ++ [9])) :=
              List.Sublist.cons_cons 4 (List.sublist_append_right suff [9])
            exact h1.append h2)
          omega
        have hsuff_rep : suff = List.replicate suff.length 6 :=
          List.eq_replicate_iff.mpr ⟨rfl, hsuff_6⟩
        rw [hsuff_rep] at hd_eq
        match hc : suff.length with
        | c + 1 =>
          -- Subcase 2b-i: c ≥ 1 (at least one 6 after 4)
          rw [hc] at hd_eq
          have hpref_09 : ∀ x ∈ pref, x = 0 ∨ x = 9 := by
            intro x hx
            have hmem := hpref_069 x hx
            have hne6 : x ≠ 6 := fun h => hno6469 (by
              rw [hd_eq, List.append_assoc, List.cons_append]
              have h1 : [6].Sublist pref := List.singleton_sublist.mpr (h ▸ hx)
              have h2 : [4, 6, 9].Sublist (4 :: (List.replicate (c + 1) 6 ++ [9])) :=
                List.Sublist.cons_cons 4
                  ((sublist_replicate_of_le (a := 6) (k := 1) (n := c + 1) (by omega)).append
                    (List.Sublist.refl _))
              exact h1.append h2)
            omega
          cases hpref_cases : pref with
          | nil =>
            rw [hpref_cases, List.nil_append] at hd_eq
            have hp_eq : p = ofDigitsMSB (4 :: List.replicate (c + 1) 6 ++ [9]) := by
              rw [← ofDigitsMSB_digits_reverse p, ← hd_def, hd_eq]
            rw [hp_eq] at hp
            exact not_prime_ofDigitsMSB_four_six_nine (c + 1) hp
          | cons ph pt =>
            have hph_9 : ph = 9 := by
              have hmem := hpref_09 ph (by rw [hpref_cases]; exact List.mem_cons_self)
              have hne0 : ph ≠ 0 := by
                have h1 : (pref ++ 4 :: suff).head (hinit_eq ▸ hinit_ne_nil) ≠ 0 := by
                  simpa [← hinit_eq] using hinit_head_ne0
                simpa [hpref_cases] using h1
              omega
            subst hph_9
            rw [hpref_cases] at hd_eq hpref_09
            have hpt_nil : pt = [] := by
              cases hpt_cases : pt with
              | nil => rfl
              | cons x xs =>
                have hx_mem : x ∈ 9 :: pt := List.mem_cons_of_mem 9 (by rw [hpt_cases]; exact List.mem_cons_self)
                rcases hpref_09 x hx_mem with rfl | rfl
                · exfalso
                  apply hno9049
                  rw [hd_eq, hpt_cases, List.append_assoc, List.cons_append, List.cons_append]
                  exact List.Sublist.cons_cons 9 (List.Sublist.cons_cons 0
                    ((List.Sublist.cons_cons 4 (List.sublist_append_right _ [9])).trans
                      (List.sublist_append_right xs _)))
                · exfalso
                  apply hno9949
                  rw [hd_eq, hpt_cases, List.append_assoc, List.cons_append, List.cons_append]
                  exact List.Sublist.cons_cons 9 (List.Sublist.cons_cons 9
                    ((List.Sublist.cons_cons 4 (List.sublist_append_right _ [9])).trans
                      (List.sublist_append_right xs _)))
            rw [hpt_nil] at hd_eq
            match c with
            | 0 =>
              exact not_prime_of_digits_eq hp hd_eq (by decide)
            | 1 =>
              exact not_prime_of_digits_eq hp hd_eq (by decide)
            | c' + 2 =>
              apply hno946669
              rw [hd_eq]
              simp only [List.cons_append]
              exact List.Sublist.cons_cons 9 (List.Sublist.cons_cons 4
                ((sublist_replicate_of_le (a := 6) (k := 3) (n := c' + 3) (by omega)).append
                  (List.Sublist.refl [9])))
        | 0 =>
          -- Subcase 2b-ii: c = 0, so d = pref ++ [4, 9]
          rw [hc] at hd_eq
          simp only [List.replicate_zero, List.append_assoc, List.cons_append, List.nil_append] at hd_eq
          cases hpref_cases : pref with
          | nil =>
            rw [hpref_cases, List.nil_append] at hd_eq
            exact not_prime_of_digits_eq hp hd_eq (by decide)
          | cons ph pt =>
            have hph_ne0 : ph ≠ 0 := by
              have h1 : (pref ++ 4 :: suff).head (hinit_eq ▸ hinit_ne_nil) ≠ 0 := by
                simpa [← hinit_eq] using hinit_head_ne0
              simpa [hpref_cases] using h1
            have hph_69 : ph = 6 ∨ ph = 9 := by
              have hmem := hpref_069 ph (by rw [hpref_cases]; exact List.mem_cons_self)
              omega
            rcases hph_69 with rfl | rfl
            · -- pref starts with 6
              have hpref_06 : ∀ x ∈ pref, x = 0 ∨ x = 6 := by
                intro x hx
                have hmem := hpref_069 x hx
                have hne9 : x ≠ 9 := by
                  intro h9
                  subst h9
                  rw [hpref_cases] at hx hd_eq
                  rcases List.mem_cons.mp hx with h69 | hx_pt
                  · omega
                  · apply hno6949
                    rw [hd_eq, List.cons_append]
                    exact List.Sublist.cons_cons 6
                      ((List.singleton_sublist.mpr hx_pt).append (List.Sublist.refl _))
                omega
              have hno606 : ¬ [6, 0, 6].Sublist pref := fun hsub =>
                hno60649 (by rw [hd_eq]; exact hsub.append (List.Sublist.refl _))
              have hpref_ne : pref ≠ [] := by rw [hpref_cases]; exact List.cons_ne_nil _ _
              have hpref_head : pref.head hpref_ne ≠ 0 := by simp [hpref_cases, hph_ne0]
              obtain ⟨a, b, ha_pos, hpref_rep⟩ :=
                eq_replicate_append_replicate_of_no_606 hpref_06 hpref_ne hpref_head hno606
              rw [hpref_rep] at hd_eq
              match a with
              | 0 => omega
              | 1 =>
                match b with
                | 0 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 1 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 2 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 3 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 4 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | b' + 5 =>
                  apply hno60000049
                  rw [hd_eq]
                  have hsub1 : (List.replicate 1 6 ++ List.replicate 5 0).Sublist
                      (List.replicate 1 6 ++ List.replicate (b' + 5) 0) :=
                    (List.Sublist.refl _).append (sublist_replicate_of_le (by omega))
                  exact hsub1.append (List.Sublist.refl _)
              | 2 =>
                match b with
                | 0 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 1 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 2 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 3 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | b' + 4 =>
                  apply hno66000049
                  rw [hd_eq]
                  have hsub1 : (List.replicate 2 6 ++ List.replicate 4 0).Sublist
                      (List.replicate 2 6 ++ List.replicate (b' + 4) 0) :=
                    (List.Sublist.refl _).append (sublist_replicate_of_le (by omega))
                  exact hsub1.append (List.Sublist.refl _)
              | 3 =>
                match b with
                | 0 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 1 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | 2 => exact not_prime_of_digits_eq hp hd_eq (by decide)
                | b' + 3 =>
                  apply hno66600049
                  rw [hd_eq]
                  have hsub1 : (List.replicate 3 6 ++ List.replicate 3 0).Sublist
                      (List.replicate 3 6 ++ List.replicate (b' + 3) 0) :=
                    (List.Sublist.refl _).append (sublist_replicate_of_le (by omega))
                  exact hsub1.append (List.Sublist.refl _)
              | a' + 4 =>
                apply hno666649
                rw [hd_eq]
                have hsub1 : (List.replicate 4 6).Sublist
                    (List.replicate (a' + 4) 6 ++ List.replicate b 0) :=
                  (sublist_replicate_of_le (by omega)).trans (List.sublist_append_left _ _)
                exact hsub1.append (List.Sublist.refl _)
            · -- pref starts with 9
              rw [hpref_cases] at hd_eq hpref_069
              cases hpt_cases : pt with
              | nil =>
                rw [hpt_cases] at hd_eq
                exact not_prime_of_digits_eq hp hd_eq (by decide)
              | cons x xs =>
                have hx_mem : x ∈ 9 :: pt :=
                  List.mem_cons_of_mem 9 (by rw [hpt_cases]; exact List.mem_cons_self)
                rcases hpref_069 x hx_mem with rfl | rfl | rfl
                · apply hno9049
                  rw [hd_eq, hpt_cases, List.cons_append, List.cons_append]
                  exact List.Sublist.cons_cons 9 (List.Sublist.cons_cons 0 (List.sublist_append_right xs [4, 9]))
                · apply hno9649
                  rw [hd_eq, hpt_cases, List.cons_append, List.cons_append]
                  exact List.Sublist.cons_cons 9 (List.Sublist.cons_cons 6 (List.sublist_append_right xs [4, 9]))
                · apply hno9949
                  rw [hd_eq, hpt_cases, List.cons_append, List.cons_append]
                  exact List.Sublist.cons_cons 9 (List.Sublist.cons_cons 9 (List.sublist_append_right xs [4, 9]))
      · -- Subcase 2a: 4 ∉ init, every digit of d is in {0, 6, 9}, so 3 ∣ sum(d)
        have hall_div3 : ∀ x ∈ d, 3 ∣ x := by
          intro x hx
          rw [hd_eq, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx_init | rfl
          · have hmem := hinit_digits x hx_init
            have hne4 : x ≠ 4 := fun h => h4 (h ▸ hx_init)
            rcases hmem with rfl | rfl | rfl | rfl <;> omega
          · omega
        have hsum_dvd : 3 ∣ d.sum := List.dvd_sum hall_div3
        exact not_prime_of_three_dvd_sum hp hne3 (Nat.mod_eq_zero_of_dvd hsum_dvd)
  · -- Direction ⊇: each of the 26 numbers is minimal prime in base 10
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isMinimalPrimeInBase_of_check 2 prime_2 [2] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 3 prime_3 [3] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 5 prime_5 [5] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 7 prime_7 [7] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 11 prime_11 [1, 1] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 19 prime_19 [9, 1] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 41 prime_41 [1, 4] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 61 prime_61 [1, 6] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 89 prime_89 [9, 8] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 409 prime_409 [9, 0, 4] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 449 prime_449 [9, 4, 4] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 499 prime_499 [9, 9, 4] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 881 prime_881 [1, 8, 8] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 991 prime_991 [1, 9, 9] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 6469 prime_6469 [9, 6, 4, 6] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 6949 prime_6949 [9, 4, 9, 6] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 9001 prime_9001 [1, 0, 0, 9] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 9049 prime_9049 [9, 4, 0, 9] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 9649 prime_9649 [9, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 9949 prime_9949 [9, 4, 9, 9] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 60649 prime_60649 [9, 4, 6, 0, 6] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 666649 prime_666649 [9, 4, 6, 6, 6, 6] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 946669 prime_946669 [9, 6, 6, 6, 4, 9] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 60000049 prime_60000049 [9, 4, 0, 0, 0, 0, 0, 6] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 66000049 prime_66000049 [9, 4, 0, 0, 0, 0, 6, 6] (by decide) (by decide) (by decide) (by decide)
    · exact isMinimalPrimeInBase_of_check 66600049 prime_66600049 [9, 4, 0, 0, 0, 6, 6, 6] (by decide) (by decide) (by decide) (by decide)

/-- Base-$10$ classification (Shallit 2000): exactly $26$ primes satisfy
`IsMinimalPrimeInBase 10 p`. -/
public theorem base_ten_minimal_primes_card :
    {p : ℕ | IsMinimalPrimeInBase 10 p}.ncard = 26 := by
  rw [base_ten_minimal_primes_eq]
  have h : ({2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
      9949, 60649, 666649, 946669, 60000049, 66000049, 66600049} : Set ℕ) =
    ↑({2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
      9949, 60649, 666649, 946669, 60000049, 66000049, 66600049} : Finset ℕ) := by
    simp
  rw [h, Set.ncard_coe_finset]
  decide

end MinimalPrime
