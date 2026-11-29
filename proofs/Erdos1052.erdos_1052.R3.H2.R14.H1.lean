import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14

/-!
# Proof of `Erdos1052.erdos_1052.R3.H2.R14.H1`

Graham's lemma on the largest prime factor of a unitary perfect number:
if `n` is unitary perfect and `P` is the largest prime factor of `n`, then either
`P ∣ 2 ^ padicValNat 2 n + 1`, or there exists an odd prime `r ∈ n.primeFactors`
with `2 ≤ n.factorization r` and `P ∣ 1 + r ^ n.factorization r`.
-/

namespace OMA.Erdos1052R14H1

open Finset
open scoped BigOperators

private def udiv (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d.Coprime (n / d))

private lemma udiv_eq_insert {n : ℕ} (hn : 0 < n) :
    udiv n = insert n (Erdos1052.properUnitaryDivisors n) := by
  ext d
  simp only [udiv, Erdos1052.properUnitaryDivisors, mem_insert, mem_filter,
    Nat.mem_divisors, mem_Ico]
  constructor
  · rintro ⟨⟨hdn, hn0⟩, hcop⟩
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn
    have hdle : d ≤ n := Nat.le_of_dvd hn hdn
    by_cases hdn_eq : d = n
    · exact Or.inl hdn_eq
    · exact Or.inr ⟨⟨hdpos, lt_of_le_of_ne hdle hdn_eq⟩, hdn, hcop⟩
  · rintro (rfl | ⟨⟨_, _⟩, hdn, hcop⟩)
    · refine ⟨⟨dvd_refl _, hn.ne'⟩, ?_⟩
      rw [Nat.div_self hn]
      exact Nat.coprime_one_right _
    · exact ⟨⟨hdn, hn.ne'⟩, hcop⟩

private lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ udiv n, d = 2 * n := by
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [udiv_eq_insert h.2, sum_insert hnotmem, h.1, two_mul]

private lemma prod_one_add_eq_sum_udiv {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = ∑ d ∈ udiv n, d := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    have hmul : (∏ p ∈ T, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) = n := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hTsub]
      exact Nat.prod_factorization_pow_eq_self hn
    have hpos : 0 < ∏ p ∈ T, p ^ n.factorization p := by
      refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := ⟨_, hmul.symm⟩
    have hdiv : n / (∏ p ∈ T, p ^ n.factorization p) = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_right hpos hmul.symm
    simp only [udiv, mem_filter, Nat.mem_divisors]
    refine ⟨⟨hdvd, hn⟩, ?_⟩
    rw [hdiv]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors (hTsub hp)
    have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₁
    have h2 : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₂
    ext p
    constructor
    · intro hp
      have hp_prime := Nat.prime_of_mem_primeFactors (h1 hp)
      have hfac_pos : 0 < n.factorization p :=
        hp_prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (h1 hp))
      have hpdvd : p ∣ ∏ q ∈ T₂, q ^ n.factorization q := by
        rw [← heq]
        exact (dvd_pow_self p hfac_pos.ne').trans (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hpdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (h2 hq)
      have hpq_eq : p = q :=
        (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hpq_eq ▸ hq
    · intro hp
      have hp_prime := Nat.prime_of_mem_primeFactors (h2 hp)
      have hfac_pos : 0 < n.factorization p :=
        hp_prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (h2 hp))
      have hpdvd : p ∣ ∏ q ∈ T₁, q ^ n.factorization q := by
        rw [heq]
        exact (dvd_pow_self p hfac_pos.ne').trans (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hpdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (h1 hq)
      have hpq_eq : p = q :=
        (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hpq_eq ▸ hq
  · intro d hd
    simp only [udiv, mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdn, _⟩, hcop⟩
    have hd0 : d ≠ 0 := fun h0 => hn (by rw [h0, zero_dvd_iff] at hdn; exact hdn)
    have hq0 : n / d ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hdn
      rw [h0, mul_zero] at this
      exact hn this.symm
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn), ?_⟩
    have hcongr : ∏ p ∈ d.primeFactors, p ^ n.factorization p =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => by
        have h1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd h
        rw [hcop.gcd_eq_one] at h1
        exact hp_prime.not_dvd_one h1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hfac : n.factorization p = d.factorization p := by
        rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
      rw [hfac]
    rw [hcongr]
    exact Nat.prod_factorization_pow_eq_self hd0

private lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [prod_one_add_eq_sum_udiv h.2.ne', sum_udiv_of_isUnitaryPerfect h]

end OMA.Erdos1052R14H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14.H1 := by
  intro n P h hP hmax
  have hn0 : n ≠ 0 := h.2.ne'
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    OMA.Erdos1052R14H1.prod_eq_two_mul h
  have hP_ne_two : P ≠ 2 := by
    intro hP2
    subst hP2
    have hpf_eq : n.primeFactors = {2} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
        have hqle := hmax q hq
        omega
      · rintro rfl
        exact hP
    have hn_eq : 2 ^ n.factorization 2 = n := by
      have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := Nat.prod_factorization_pow_eq_self hn0
      rw [hpf_eq, Finset.prod_singleton] at hself
      exact hself
    rw [hpf_eq, Finset.prod_singleton, hn_eq] at hprod
    have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors hP
    have h2le : 2 ≤ n := Nat.le_of_dvd h.2 h2dvd
    omega
  have hPdvd_prod : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [hprod]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  obtain ⟨r, hr, hPr⟩ := (Prime.dvd_finsetProd_iff hP_prime.prime _).mp hPdvd_prod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hPr
    exact hPr
  · by_cases hre : 2 ≤ n.factorization r
    · exact Or.inr ⟨r, hr, hr2, hre, hPr⟩
    · exfalso
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_pos : 0 < n.factorization r :=
        hr_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
      have hr_one : n.factorization r = 1 := by omega
      rw [hr_one, pow_one] at hPr
      have h2r : 2 ∣ 1 + r := by
        have hrodd : Odd r := hr_prime.odd_of_ne_two hr2
        rw [add_comm, ← even_iff_two_dvd]
        exact hrodd.add_one
      have hcop : Nat.Coprime 2 P := (Nat.coprime_primes Nat.prime_two hP_prime).mpr (Ne.symm hP_ne_two)
      have h2P_dvd : 2 * P ∣ 1 + r := hcop.mul_dvd_of_dvd_of_dvd h2r hPr
      have h2P_le : 2 * P ≤ 1 + r := Nat.le_of_dvd (by omega) h2P_dvd
      have hr_le_P : r ≤ P := hmax r hr
      have hP_two : 2 ≤ P := hP_prime.two_le
      omega
