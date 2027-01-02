(*  Title:      Rational_Hilbert_Symbol.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD
*)

section \<open>The Hilbert symbol over the rationals\<close>

theory Rational_Hilbert_Symbol
  imports
    "HOL-Number_Theory.Number_Theory"
    "Probabilistic_Prime_Tests.Legendre_Symbol"
begin

text \<open>
  This theory defines an executable evaluator of the Hilbert symbol $(a,b)_v$ over the rationals, total on rational
  inputs, and proves its basic properties directly on the executable definition (no theory of $\mathbb{Q}_p$ is
  used). The standard reference is Serre, \emph{A Course in Arithmetic}, Chapter III \<^cite>\<open>"Serre1973"\<close>.

  For nonzero rationals $a, b$ and a prime $p$ write $a = p^\alpha u$, $b = p^\beta v$ with $u, v$ $p$-adic units;
  the exponents and units are computed on the integer $\mathrm{sqclass}(a) = \mathit{numerator}(a) \cdot
  \mathit{denominator}(a)$, which equals $a$ up to a rational square. Then
  \begin{itemize}
  \item for $p$ odd, $(a,b)_p = (-1)^{\alpha\beta(p-1)/2} (u/p)^\beta (v/p)^\alpha$ (Legendre symbol);
  \item for $p = 2$, $(a,b)_2 = (-1)^{\varepsilon(u)\varepsilon(v) + \alpha\omega(v) + \beta\omega(u)}$ with
    $\varepsilon(z) = (z-1)/2 \bmod 2$ and $\omega(z) = (z^2-1)/8 \bmod 2$;
  \item for $p = \infty$, $(a,b)_\infty = -1$ iff $a < 0$ and $b < 0$.
  \end{itemize}
  The Legendre symbol is evaluated by Euler's criterion on residues (executable) and proved equal to the Legendre
  symbol of HOL-Number\_Theory.

  Proved here: values in $\{1,-1\}$, symmetry, invariance under squares, multiplicativity in the first argument at
  every prime including $2$, $(a,-a)_p = 1$, the Steinberg relation $(a,1-a)_p = 1$; Hilbert's reciprocity law is
  proved in the theory @{text Hilbert_Reciprocity}. Hasse invariants of diagonal forms are defined at the end,
  with checks by evaluation.

  \emph{Naming scheme.} Auxiliary definitions carry the prefix \texttt{hs\_} (Hilbert symbol) so that they do not
  clash with generic names used elsewhere in the AFP: \texttt{hs\_sign} (the sign $(-1)^k$), \texttt{hs\_val} and
  \texttt{hs\_unit} (valuation and unit part at a prime of an integer), \texttt{hs\_valunit} (the pair of both),
  \texttt{hs\_legendre} (executable Legendre symbol), \texttt{hs\_eps2} and \texttt{hs\_omega2} (the functions
  $\varepsilon$ and $\omega$ above), \texttt{hs\_eps8} and \texttt{hs\_omega8} (their tables modulo $8$),
  \texttt{hs\_sqclass} (the integer representing a rational modulo squares), and \texttt{hs\_generator}, \texttt{hs\_avoids\_prime},
  \texttt{hs\_recip\_ok} (used in the reciprocity proof). The symbol itself is \texttt{hilbert\_int} on nonzero
  integers, \texttt{hilbert} at a prime and \texttt{hilbert\_inf} at the real place, both on rationals.
  The valuation \texttt{hs\_val} is computed by repeated division and returns a pair together with the unit part;
  it is kept (instead of the non-executable \texttt{multiplicity} of HOL) so that all values can be checked by
  evaluation.
\<close>


section \<open>Signs\<close>

text \<open>
  The sign $(-1)^k$ of an integer is encoded as a function of the parity of $k$; all exponents of $-1$ in the
  formulas for the symbol are handled through it.
\<close>

definition hs_sign :: "int \<Rightarrow> int" where
  "hs_sign k = (if even k then 1 else -1)"

lemma hs_sign_even: "even k \<Longrightarrow> hs_sign k = 1"
  by (simp add: hs_sign_def)

lemma hs_sign_odd: "odd k \<Longrightarrow> hs_sign k = -1"
  by (simp add: hs_sign_def)

lemma hs_sign_add: "hs_sign (a + b) = hs_sign a * hs_sign b"
  unfolding hs_sign_def by (cases "even a"; cases "even b"; simp)

lemma hs_sign_zero [simp]: "hs_sign 0 = 1"
  by (simp add: hs_sign_def)

lemma hs_sign_sq: "hs_sign k * hs_sign k = 1"
  unfolding hs_sign_def by simp

lemma hs_sign_pm: "hs_sign k = 1 \<or> hs_sign k = -1"
  unfolding hs_sign_def by simp

lemma hs_sign_cong:
  assumes "even (k - l)"
  shows "hs_sign k = hs_sign l"
proof -
  have "k = l + (k - l)" by simp
  then have "hs_sign k = hs_sign l * hs_sign (k - l)" using hs_sign_add by metis
  then show ?thesis using hs_sign_even[OF assms] by simp
qed

lemma hs_sign_pow: "hs_sign k ^ n = hs_sign (k * int n)"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have "k * int (Suc n) = k * int n + k" by (simp add: algebra_simps)
  then show ?case using Suc by (simp add: hs_sign_add)
qed

lemma hs_sign_neg_one_pow: "(-1 :: int) ^ n = hs_sign (int n)"
  by (simp add: hs_sign_def minus_one_power_iff)

section \<open>Valuation and unit part at a prime\<close>

text \<open>
  For a nonzero integer $n$ and a number $p > 1$, @{term "hs_valunit p n"} is the pair consisting of the valuation of
  $n$ at $p$ and the unit part $n / p^{\mathrm{valuation}}$. For a prime $p$ the decomposition is unique, the
  valuation is additive and the unit part is multiplicative.\<close>

function hs_valunit :: "nat \<Rightarrow> int \<Rightarrow> nat \<times> int" where
  "hs_valunit p n = (if p \<le> 1 \<or> n = 0 \<or> \<not> int p dvd n then (0, n)
             else (case hs_valunit p (n div int p) of (k, u) \<Rightarrow> (Suc k, u)))"
  by pat_completeness auto

termination
proof (relation "measure (\<lambda>(p, n). nat \<bar>n\<bar>)")
  show "wf (measure (\<lambda>(p, n). nat \<bar>n\<bar>))" by simp
next
  fix p n
  assume h: "\<not> (p \<le> 1 \<or> n = 0 \<or> \<not> int p dvd n)"
  then obtain m where m: "n = int p * m" by blast
  have p2: "int p \<ge> 2" using h by simp
  have m0: "m \<noteq> 0" using h m by auto
  have lt: "\<bar>m\<bar> < \<bar>int p * m\<bar>"
  proof -
    have "\<bar>m\<bar> \<ge> 1" using m0 by simp
    then have "int p * \<bar>m\<bar> > 1 * \<bar>m\<bar>" using p2 by (intro mult_strict_right_mono) simp_all
    then show ?thesis by (simp add: abs_mult)
  qed
  have dm: "n div int p = m" using m p2 by simp
  have "nat \<bar>m\<bar> < nat \<bar>n\<bar>" using lt m by arith
  then show "((p, n div int p), (p, n)) \<in> measure (\<lambda>(p, n). nat \<bar>n\<bar>)" using dm by simp
qed

definition hs_val :: "nat \<Rightarrow> int \<Rightarrow> nat" where "hs_val p n = fst (hs_valunit p n)"
definition hs_unit :: "nat \<Rightarrow> int \<Rightarrow> int" where "hs_unit p n = snd (hs_valunit p n)"

lemma hs_valunit_base:
  assumes "p \<le> 1 \<or> n = 0 \<or> \<not> int p dvd n"
  shows "hs_valunit p n = (0, n)"
  using assms by (subst hs_valunit.simps) simp

lemma hs_valunit_step:
  assumes "\<not> (p \<le> 1 \<or> n = 0 \<or> \<not> int p dvd n)"
  shows "hs_valunit p n = (Suc (hs_val p (n div int p)), hs_unit p (n div int p))"
  using assms by (subst hs_valunit.simps) (simp add: hs_val_def hs_unit_def case_prod_unfold)

lemma hs_val_base: "\<lbrakk>p \<le> 1 \<or> n = 0 \<or> \<not> int p dvd n\<rbrakk> \<Longrightarrow> hs_val p n = 0"
  by (simp add: hs_val_def hs_valunit_base)

lemma hs_unit_base: "\<lbrakk>p \<le> 1 \<or> n = 0 \<or> \<not> int p dvd n\<rbrakk> \<Longrightarrow> hs_unit p n = n"
  by (simp add: hs_unit_def hs_valunit_base)

lemma hs_valunit_decomp:
  assumes "1 < p" "n \<noteq> 0"
  shows "n = int p ^ hs_val p n * hs_unit p n \<and> \<not> int p dvd hs_unit p n"
  using assms
proof (induction p n rule: hs_valunit.induct)
  case (1 p n)
  show ?case
  proof (cases "p \<le> 1 \<or> n = 0 \<or> \<not> int p dvd n")
    case True
    then show ?thesis using 1 by (simp add: hs_val_base hs_unit_base)
  next
    case False
    then obtain m where m: "n = int p * m" by blast
    have m0: "m \<noteq> 0" using False m by auto
    have dm: "n div int p = m" using m 1 by simp
    have IH: "m = int p ^ hs_val p m * hs_unit p m \<and> \<not> int p dvd hs_unit p m"
      using 1(1)[OF False] 1(2) m0 dm by simp
    have "hs_val p n = Suc (hs_val p m)" "hs_unit p n = hs_unit p m"
      using hs_valunit_step[OF False] dm by (simp_all add: hs_val_def hs_unit_def)
    then show ?thesis using IH m by simp
  qed
qed

lemma hs_unit_ne0:
  assumes "1 < p" "n \<noteq> 0"
  shows "hs_unit p n \<noteq> 0"
  using hs_valunit_decomp[OF assms] by auto

lemma pow_unit_unique:
  fixes q :: int
  assumes "prime q" "\<not> q dvd u" "\<not> q dvd u'" "q ^ k * u = q ^ j * u'"
  shows "k = j \<and> u = u'"
  using assms
proof (induction k arbitrary: j)
  case 0
  show ?case
  proof (cases "j = 0")
    case True then show ?thesis using "0.prems"(4) by simp
  next
    case False
    then obtain j' where j: "j = Suc j'" using not0_implies_Suc by blast
    have "u = q * (q ^ j' * u')" using "0.prems"(4) j by (simp add: algebra_simps)
    then have "q dvd u" by simp
    then show ?thesis using "0.prems"(2) by contradiction
  qed
next
  case (Suc k)
  show ?case
  proof (cases "j = 0")
    case True
    then have "u' = q * (q ^ k * u)" using Suc.prems(4) by (simp add: algebra_simps)
    then have "q dvd u'" by simp
    then show ?thesis using Suc.prems(3) by contradiction
  next
    case False
    then obtain j' where j: "j = Suc j'" using not0_implies_Suc by blast
    have q0: "q \<noteq> 0" using Suc.prems(1) by auto
    have "q * (q ^ k * u) = q * (q ^ j' * u')"
      using Suc.prems(4) j by (simp add: algebra_simps)
    then have "q ^ k * u = q ^ j' * u'" using q0 by simp
    then have "k = j' \<and> u = u'" using Suc.IH[where j = j'] Suc.prems(1-3) by simp
    then show ?thesis using j by simp
  qed
qed

lemma hs_valunit_unique:
  assumes "prime p" "n = int p ^ k * u" "\<not> int p dvd u"
  shows "hs_valunit p n = (k, u)"
proof -
  have p1: "1 < p" by (rule prime_gt_1_nat[OF assms(1)])
  have qp: "prime (int p)" using assms(1) by simp
  have u0: "u \<noteq> 0" using assms(3) by auto
  have n0: "n \<noteq> 0" using assms(2) u0 qp by auto
  have d: "n = int p ^ hs_val p n * hs_unit p n \<and> \<not> int p dvd hs_unit p n"
    using hs_valunit_decomp[OF p1 n0] .
  have "hs_val p n = k \<and> hs_unit p n = u"
    using pow_unit_unique[OF qp _ assms(3), of "hs_unit p n" "hs_val p n" k] d assms(2) by metis
  then show ?thesis by (simp add: hs_val_def hs_unit_def prod_eq_iff)
qed

lemma hs_valunit_mult:
  assumes "prime p" "a \<noteq> 0" "b \<noteq> 0"
  shows "hs_val p (a * b) = hs_val p a + hs_val p b" "hs_unit p (a * b) = hs_unit p a * hs_unit p b"
proof -
  have p1: "1 < p" by (rule prime_gt_1_nat[OF assms(1)])
  have qp: "prime (int p)" using assms(1) by simp
  have da: "a = int p ^ hs_val p a * hs_unit p a \<and> \<not> int p dvd hs_unit p a"
    using hs_valunit_decomp[OF p1 assms(2)] .
  have db: "b = int p ^ hs_val p b * hs_unit p b \<and> \<not> int p dvd hs_unit p b"
    using hs_valunit_decomp[OF p1 assms(3)] .
  have e: "a * b = int p ^ (hs_val p a + hs_val p b) * (hs_unit p a * hs_unit p b)"
  proof -
    have "a * b = (int p ^ hs_val p a * hs_unit p a) * (int p ^ hs_val p b * hs_unit p b)"
      using da db by metis
    also have "\<dots> = int p ^ (hs_val p a + hs_val p b) * (hs_unit p a * hs_unit p b)"
      by (simp add: power_add algebra_simps)
    finally show ?thesis .
  qed
  have nd: "\<not> int p dvd hs_unit p a * hs_unit p b"
    using da db qp by (simp add: prime_dvd_mult_iff)
  have "hs_valunit p (a * b) = (hs_val p a + hs_val p b, hs_unit p a * hs_unit p b)"
    using hs_valunit_unique[OF assms(1) e nd] .
  then show "hs_val p (a * b) = hs_val p a + hs_val p b" "hs_unit p (a * b) = hs_unit p a * hs_unit p b"
    by (simp_all add: hs_val_def hs_unit_def)
qed

lemma hs_valunit_neg_one:
  assumes "1 < p"
  shows "hs_val p (-1) = 0" "hs_unit p (-1) = -1"
  using assms by (simp_all add: hs_val_base hs_unit_base)

section \<open>The Legendre symbol, executable\<close>

text \<open>Multiplicativity and the two supplementary laws of the Legendre symbol come from the theory
  @{text Legendre_Symbol} of the entry Probabilistic\_Prime\_Tests. Here Euler's criterion is turned into a
  computable evaluator, which is proved equal to the Legendre symbol of HOL-Number\_Theory.\<close>

definition hs_legendre :: "nat \<Rightarrow> int \<Rightarrow> int" where
  "hs_legendre p z = (let r = (z mod int p) ^ ((p - 1) div 2) mod int p in
              if r = 0 then 0 else if r = 1 then 1 else -1)"

context
  fixes p :: nat
  assumes pp: "prime p" and p2: "p \<noteq> 2"
begin

lemma p_gt2: "2 < p"
  using prime_gt_1_nat[OF pp] p2 by arith

lemma prime_int_p: "prime (int p)"
  using pp by simp

lemma leg_euler: "[Legendre a (int p) = a ^ ((p - 1) div 2)] (mod int p)"
  using euler_criterion[OF pp p_gt2, of a] .

lemma hs_legendre_eq: "hs_legendre p z = Legendre z (int p)"
proof -
  have c: "[Legendre z (int p) = z ^ ((p - 1) div 2)] (mod int p)" by (rule leg_euler)
  have r: "(z mod int p) ^ ((p - 1) div 2) mod int p = z ^ ((p - 1) div 2) mod int p"
    by (simp add: power_mod)
  have m: "Legendre z (int p) mod int p = (z mod int p) ^ ((p - 1) div 2) mod int p"
    using c r by (simp add: cong_def)
  have p3: "(3 :: int) \<le> int p" using p_gt2 by simp
  consider "Legendre z (int p) = 0" | "Legendre z (int p) = 1" | "Legendre z (int p) = -1"
    using Legendre_values[where p = z and q = "int p"] by auto
  then show ?thesis
  proof cases
    case 1 then show ?thesis using m unfolding hs_legendre_def by (simp add: Let_def)
  next
    case 2 then show ?thesis using m p3 unfolding hs_legendre_def by (simp add: Let_def)
  next
    case 3
    then have "(z mod int p) ^ ((p - 1) div 2) mod int p = int p - 1"
      using m p3 by (simp add: zmod_minus1)
    then show ?thesis using 3 p3 unfolding hs_legendre_def by (simp add: Let_def)
  qed
qed

lemma hs_legendre_mult: "hs_legendre p (a * b) = hs_legendre p a * hs_legendre p b"
  by (simp add: hs_legendre_eq Legendre_mult[OF prime_int_p])

lemma hs_legendre_pm:
  assumes "\<not> int p dvd z"
  shows "hs_legendre p z = 1 \<or> hs_legendre p z = -1"
proof -
  have "coprime z (int p)"
    using prime_imp_coprime[OF prime_int_p assms] by (simp add: coprime_commute)
  then have "Legendre z (int p) \<noteq> 0" using Legendre_eq_0_iff[OF prime_int_p] by simp
  then show ?thesis using Legendre_values[where p = z and q = "int p"] by (auto simp: hs_legendre_eq)
qed

lemma hs_legendre_sq:
  assumes "\<not> int p dvd z"
  shows "hs_legendre p z * hs_legendre p z = 1"
  using hs_legendre_pm[OF assms] by auto

lemma hs_legendre_cong:
  assumes "int p dvd a - b"
  shows "hs_legendre p a = hs_legendre p b"
proof -
  have "[a = b] (mod int p)" using assms by (simp add: cong_iff_dvd_diff)
  then have "a mod int p = b mod int p" by (simp add: cong_def)
  then have "Legendre (a mod int p) (int p) = Legendre (b mod int p) (int p)" by simp
  then show ?thesis by (simp add: hs_legendre_eq Legendre_mod)
qed

lemma hs_legendre_m1: "hs_legendre p (-1) = hs_sign (int ((p - 1) div 2))"
  by (simp add: hs_legendre_eq supplement1_Legendre[OF pp p_gt2] hs_sign_neg_one_pow)

lemma hs_legendre_neg: "hs_legendre p (-z) = hs_sign (int ((p - 1) div 2)) * hs_legendre p z"
proof -
  have "hs_legendre p (-z) = hs_legendre p ((-1) * z)" by simp
  also have "\<dots> = hs_legendre p (-1) * hs_legendre p z" by (rule hs_legendre_mult)
  also have "hs_legendre p (-1) = hs_sign (int ((p - 1) div 2))" by (rule hs_legendre_m1)
  finally show ?thesis .
qed

end

section \<open>The tables for p = 2\<close>

text \<open>
  For $p = 2$ the symbol is expressed through $\varepsilon(z) = (z-1)/2 \bmod 2$ and $\omega(z) = (z^2-1)/8 \bmod 2$
  on odd integers. These depend only on $z$ modulo $8$; the finite facts on residues $1,3,5,7$ are proved by
  evaluation.
\<close>

definition hs_eps2 :: "int \<Rightarrow> int" where "hs_eps2 z = ((z - 1) div 2) mod 2"
definition hs_omega2 :: "int \<Rightarrow> int" where "hs_omega2 z = ((z * z - 1) div 8) mod 2"

definition hs_eps8 :: "int \<Rightarrow> int" where "hs_eps8 r = (if r = 3 \<or> r = 7 then 1 else 0)"
definition hs_omega8 :: "int \<Rightarrow> int" where "hs_omega8 r = (if r = 3 \<or> r = 5 then 1 else 0)"

text \<open>All finite checks on odd residues modulo 8 are done by evaluation on the list of residues.\<close>

lemma res_set: "r \<in> {1, 3, 5, 7 :: int} \<Longrightarrow> r \<in> set [1, 3, 5, 7 :: int]"
  by simp

lemma tab_div8: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. 8 dvd (r * r - 1) \<and> ((r * r - 1) div 8) mod 2 = hs_omega8 r"
  by eval

lemma tab_sq8: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. (r * r) mod 8 = 1"
  by eval

lemma tab_neg8: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. hs_eps8 r * hs_eps8 (8 - r) = 0"
  by eval

lemma tab_mult8:
  "\<forall>r \<in> set [1, 3, 5, 7 :: int]. \<forall>s \<in> set [1, 3, 5, 7].
     even (hs_eps8 ((r * s) mod 8) - hs_eps8 r - hs_eps8 s) \<and> even (hs_omega8 ((r * s) mod 8) - hs_omega8 r - hs_omega8 s)"
  by eval

lemma odd_mod8:
  fixes z :: int
  assumes "odd z"
  shows "z mod 8 \<in> {1, 3, 5, 7}"
proof -
  from assms have "odd z" by simp
  then have "z mod 2 = 1" by (simp add: odd_iff_mod_2_eq_one)
  then show ?thesis by (simp add: insert_iff) presburger
qed

lemma hs_eps2_mod8:
  assumes "odd z"
  shows "hs_eps2 z = hs_eps8 (z mod 8)"
proof -
  have "z mod 2 = 1" using assms by (simp add: odd_iff_mod_2_eq_one)
  then have "(z mod 8 = 1 \<and> hs_eps2 z = 0) \<or> (z mod 8 = 3 \<and> hs_eps2 z = 1) \<or> (z mod 8 = 5 \<and> hs_eps2 z = 0)
             \<or> (z mod 8 = 7 \<and> hs_eps2 z = 1)"
    unfolding hs_eps2_def by presburger
  then show ?thesis unfolding hs_eps8_def by auto
qed

lemma hs_omega2_mod8:
  assumes "odd z"
  shows "hs_omega2 z = hs_omega8 (z mod 8)"
proof -
  define q where "q = z div 8"
  define r where "r = z mod 8"
  have z: "z = 8 * q + r" by (simp add: q_def r_def)
  have r4: "r \<in> {1, 3, 5, 7}" using odd_mod8[OF assms] by (simp add: r_def)
  have sq: "z * z - 1 = 8 * (8 * q * q + 2 * q * r) + (r * r - 1)"
    by (simp add: z algebra_simps)
  define K where "K = 8 * q * q + 2 * q * r"
  have Keven: "even K" by (simp add: K_def)
  have "(z * z - 1) div 8 = K + (r * r - 1) div 8"
  proof -
    have "8 dvd (r * r - 1)" using bspec[OF tab_div8 res_set[OF r4]] by simp
    then show ?thesis using sq by (simp add: K_def)
  qed
  then have "hs_omega2 z = (K + (r * r - 1) div 8) mod 2" by (simp add: hs_omega2_def)
  also have "\<dots> = ((r * r - 1) div 8) mod 2"
    using Keven by (simp add: mod2_eq_if)
  also have "\<dots> = hs_omega8 r" using bspec[OF tab_div8 res_set[OF r4]] by simp
  finally show ?thesis by (simp add: r_def)
qed

lemma res_mult_E8:
  assumes "r \<in> {1, 3, 5, 7}" "s \<in> {1, 3, 5, 7}"
  shows "even (hs_eps8 ((r * s) mod 8) - hs_eps8 r - hs_eps8 s)"
  using bspec[OF bspec[OF tab_mult8 res_set[OF assms(1)]] res_set[OF assms(2)]] by simp

lemma res_mult_W8:
  assumes "r \<in> {1, 3, 5, 7}" "s \<in> {1, 3, 5, 7}"
  shows "even (hs_omega8 ((r * s) mod 8) - hs_omega8 r - hs_omega8 s)"
  using bspec[OF bspec[OF tab_mult8 res_set[OF assms(1)]] res_set[OF assms(2)]] by simp

lemma hs_eps2_mult:
  assumes "odd u" "odd u'"
  shows "even (hs_eps2 (u * u') - hs_eps2 u - hs_eps2 u')"
proof -
  have o: "odd (u * u')" using assms by simp
  have "(u * u') mod 8 = ((u mod 8) * (u' mod 8)) mod 8" by (simp add: mod_simps)
  then show ?thesis
    using res_mult_E8[OF odd_mod8[OF assms(1)] odd_mod8[OF assms(2)]]
    by (simp add: hs_eps2_mod8[OF o] hs_eps2_mod8[OF assms(1)] hs_eps2_mod8[OF assms(2)])
qed

lemma hs_omega2_mult:
  assumes "odd u" "odd u'"
  shows "even (hs_omega2 (u * u') - hs_omega2 u - hs_omega2 u')"
proof -
  have o: "odd (u * u')" using assms by simp
  have "(u * u') mod 8 = ((u mod 8) * (u' mod 8)) mod 8" by (simp add: mod_simps)
  then show ?thesis
    using res_mult_W8[OF odd_mod8[OF assms(1)] odd_mod8[OF assms(2)]]
    by (simp add: hs_omega2_mod8[OF o] hs_omega2_mod8[OF assms(1)] hs_omega2_mod8[OF assms(2)])
qed

lemma hs_eps2_w2_sq:
  assumes "odd u"
  shows "hs_eps2 (u * u) = 0" "hs_omega2 (u * u) = 0"
proof -
  have o: "odd (u * u)" using assms by simp
  have "(u * u) mod 8 = ((u mod 8) * (u mod 8)) mod 8" by (simp add: mod_simps)
  moreover have "((u mod 8) * (u mod 8)) mod 8 = 1"
    using bspec[OF tab_sq8 res_set[OF odd_mod8[OF assms]]] by simp
  ultimately have "(u * u) mod 8 = 1" by simp
  then show "hs_eps2 (u * u) = 0" "hs_omega2 (u * u) = 0"
    by (simp_all add: hs_eps2_mod8[OF o] hs_omega2_mod8[OF o] hs_eps8_def hs_omega8_def)
qed

lemma hs_eps2_neg:
  assumes "odd u"
  shows "hs_eps2 u * hs_eps2 (-u) = 0"
proof -
  have o: "odd (-u)" using assms by simp
  have "(-u) mod 8 = 8 - u mod 8" using odd_mod8[OF assms] by (simp add: insert_iff) presburger
  then show ?thesis
    using bspec[OF tab_neg8 res_set[OF odd_mod8[OF assms]]]
    by (simp add: hs_eps2_mod8[OF assms] hs_eps2_mod8[OF o])
qed

lemma hs_omega2_neg: "hs_omega2 (-u) = hs_omega2 u"
  by (simp add: hs_omega2_def)

lemma hs_eps2_prod:
  assumes "odd a" "odd b"
  shows "hs_eps2 (a * b) = hs_eps8 (((a mod 8) * (b mod 8)) mod 8)"
proof -
  have "(a * b) mod 8 = ((a mod 8) * (b mod 8)) mod 8" by (simp add: mod_simps)
  then show ?thesis using hs_eps2_mod8[where z = "a * b"] assms by simp
qed

lemma hs_omega2_prod:
  assumes "odd a" "odd b"
  shows "hs_omega2 (a * b) = hs_omega8 (((a mod 8) * (b mod 8)) mod 8)"
proof -
  have "(a * b) mod 8 = ((a mod 8) * (b mod 8)) mod 8" by (simp add: mod_simps)
  then show ?thesis using hs_omega2_mod8[where z = "a * b"] assms by simp
qed

section \<open>The local symbol on nonzero integers\<close>

text \<open>
  The local symbol $(a,b)_p$ is defined on nonzero integers by the formulas of Serre
  \<^cite>\<open>"Serre1973"\<close> (Chapter III, Theorem 1), separately for $p = 2$ and for odd $p$. Symmetry and multiplicativity
  in the first argument are proved here.
\<close>

definition hilbert_int :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "hilbert_int p a b =
    (if p = 2
     then hs_sign (hs_eps2 (hs_unit p a) * hs_eps2 (hs_unit p b) + int (hs_val p a) * hs_omega2 (hs_unit p b) + int (hs_val p b) * hs_omega2 (hs_unit p a))
     else hs_sign (int (hs_val p a * hs_val p b) * int ((p - 1) div 2)) * hs_legendre p (hs_unit p a) ^ hs_val p b * hs_legendre p (hs_unit p b) ^ hs_val p a)"

lemma hilbert_int_two:
  assumes "p = 2"
  shows "hilbert_int p a b = hs_sign (hs_eps2 (hs_unit p a) * hs_eps2 (hs_unit p b) + int (hs_val p a) * hs_omega2 (hs_unit p b) + int (hs_val p b) * hs_omega2 (hs_unit p a))"
  using assms unfolding hilbert_int_def by simp

lemma hilbert_int_odd:
  assumes "p \<noteq> 2"
  shows "hilbert_int p a b = hs_sign (int (hs_val p a * hs_val p b) * int ((p - 1) div 2)) * hs_legendre p (hs_unit p a) ^ hs_val p b * hs_legendre p (hs_unit p b) ^ hs_val p a"
  using assms unfolding hilbert_int_def by simp

lemma hilbert_int_sym: "hilbert_int p a b = hilbert_int p b a"
proof (cases "p = 2")
  case True
  have e: "hs_eps2 (hs_unit p a) * hs_eps2 (hs_unit p b) + int (hs_val p a) * hs_omega2 (hs_unit p b) + int (hs_val p b) * hs_omega2 (hs_unit p a)
      = hs_eps2 (hs_unit p b) * hs_eps2 (hs_unit p a) + int (hs_val p b) * hs_omega2 (hs_unit p a) + int (hs_val p a) * hs_omega2 (hs_unit p b)"
    by (simp add: algebra_simps)
  have "hilbert_int p a b = hs_sign (hs_eps2 (hs_unit p a) * hs_eps2 (hs_unit p b) + int (hs_val p a) * hs_omega2 (hs_unit p b) + int (hs_val p b) * hs_omega2 (hs_unit p a))"
    by (rule hilbert_int_two[OF True])
  also have "\<dots> = hs_sign (hs_eps2 (hs_unit p b) * hs_eps2 (hs_unit p a) + int (hs_val p b) * hs_omega2 (hs_unit p a) + int (hs_val p a) * hs_omega2 (hs_unit p b))"
    by (simp only: e)
  also have "\<dots> = hilbert_int p b a" by (rule hilbert_int_two[OF True, symmetric])
  finally show ?thesis .
next
  case False
  show ?thesis by (simp add: hilbert_int_odd[OF False] mult.commute)
qed

lemma hs_unit_odd2:
  assumes "prime p" "p = 2" "n \<noteq> 0"
  shows "odd (hs_unit p n)"
proof -
  have p1: "1 < p" by (rule prime_gt_1_nat[OF assms(1)])
  have "\<not> int p dvd hs_unit p n" using hs_valunit_decomp[OF p1 assms(3)] by simp
  then show ?thesis using assms(2) by simp
qed

lemma hilbert_int_mult:
  assumes "prime p" "a \<noteq> 0" "a' \<noteq> 0"
  shows "hilbert_int p (a * a') b = hilbert_int p a b * hilbert_int p a' b"
proof (cases "p = 2")
  case True
  have ou: "odd (hs_unit p a)" "odd (hs_unit p a')" using hs_unit_odd2[OF assms(1) True] assms(2,3) by auto
  have d1: "even (hs_eps2 (hs_unit p a * hs_unit p a') - hs_eps2 (hs_unit p a) - hs_eps2 (hs_unit p a'))"
    using hs_eps2_mult[OF ou] .
  have d2: "even (hs_omega2 (hs_unit p a * hs_unit p a') - hs_omega2 (hs_unit p a) - hs_omega2 (hs_unit p a'))" using hs_omega2_mult[OF ou] .
  have vm: "hs_val p (a * a') = hs_val p a + hs_val p a'" "hs_unit p (a * a') = hs_unit p a * hs_unit p a'"
    using hs_valunit_mult[OF assms] by simp_all
  let ?v = "hs_unit p b"
  let ?E = "hs_eps2 (hs_unit p a * hs_unit p a') * hs_eps2 ?v + int (hs_val p a + hs_val p a') * hs_omega2 ?v + int (hs_val p b) * hs_omega2 (hs_unit p a * hs_unit p a')"
  let ?E1 = "hs_eps2 (hs_unit p a) * hs_eps2 ?v + int (hs_val p a) * hs_omega2 ?v + int (hs_val p b) * hs_omega2 (hs_unit p a)"
  let ?E2 = "hs_eps2 (hs_unit p a') * hs_eps2 ?v + int (hs_val p a') * hs_omega2 ?v + int (hs_val p b) * hs_omega2 (hs_unit p a')"
  have "?E - (?E1 + ?E2) =
        (hs_eps2 (hs_unit p a * hs_unit p a') - hs_eps2 (hs_unit p a) - hs_eps2 (hs_unit p a')) * hs_eps2 ?v
        + int (hs_val p b) * (hs_omega2 (hs_unit p a * hs_unit p a') - hs_omega2 (hs_unit p a) - hs_omega2 (hs_unit p a'))"
    by (simp add: algebra_simps)
  then have "even (?E - (?E1 + ?E2))" using d1 d2 by simp
  then have key: "hs_sign ?E = hs_sign (?E1 + ?E2)" by (rule hs_sign_cong)
  have "hilbert_int p (a * a') b = hs_sign (hs_eps2 (hs_unit p (a * a')) * hs_eps2 ?v + int (hs_val p (a * a')) * hs_omega2 ?v
                              + int (hs_val p b) * hs_omega2 (hs_unit p (a * a')))"
    by (rule hilbert_int_two[OF True])
  also have "\<dots> = hs_sign ?E" by (simp only: vm)
  also have "\<dots> = hs_sign (?E1 + ?E2)" by (rule key)
  also have "\<dots> = hs_sign ?E1 * hs_sign ?E2" by (rule hs_sign_add)
  also have "\<dots> = hilbert_int p a b * hilbert_int p a' b" by (simp only: hilbert_int_two[OF True])
  finally show ?thesis .
next
  case False
  have vm: "hs_val p (a * a') = hs_val p a + hs_val p a'" "hs_unit p (a * a') = hs_unit p a * hs_unit p a'"
    using hs_valunit_mult[OF assms] by simp_all
  have s: "int ((hs_val p a + hs_val p a') * hs_val p b) * int ((p - 1) div 2)
        = int (hs_val p a * hs_val p b) * int ((p - 1) div 2) + int (hs_val p a' * hs_val p b) * int ((p - 1) div 2)"
    by (simp add: algebra_simps)
  have "hilbert_int p (a * a') b = hs_sign (int ((hs_val p a + hs_val p a') * hs_val p b) * int ((p - 1) div 2))
          * hs_legendre p (hs_unit p a * hs_unit p a') ^ hs_val p b * hs_legendre p (hs_unit p b) ^ (hs_val p a + hs_val p a')"
    using hilbert_int_odd[OF False, of "a * a'" b] vm by simp
  also have "\<dots> = hs_sign (int (hs_val p a * hs_val p b) * int ((p - 1) div 2)) * hs_legendre p (hs_unit p a) ^ hs_val p b * hs_legendre p (hs_unit p b) ^ hs_val p a
        * (hs_sign (int (hs_val p a' * hs_val p b) * int ((p - 1) div 2)) * hs_legendre p (hs_unit p a') ^ hs_val p b * hs_legendre p (hs_unit p b) ^ hs_val p a')"
    by (simp only: s hs_sign_add hs_legendre_mult[OF assms(1) False] power_mult_distrib power_add; simp add: algebra_simps)
  also have "\<dots> = hilbert_int p a b * hilbert_int p a' b" by (simp add: hilbert_int_odd[OF False])
  finally show ?thesis .
qed

section \<open>Basic properties of the local symbol on integers\<close>

text \<open>
  The symbol takes the values $\pm 1$, is invariant under multiplication of an argument by a square, and satisfies
  $(a,-a)_p = 1$ on nonzero integers.
\<close>

lemma hs_unit_unit:
  assumes "prime p" "n \<noteq> 0"
  shows "\<not> int p dvd hs_unit p n"
  using hs_valunit_decomp[where p = p and n = n] assms prime_gt_1_nat by blast

lemma hs_val_unit:
  assumes "\<not> int p dvd n"
  shows "hs_val p n = 0" "hs_unit p n = n"
proof -
  have "p \<le> 1 \<or> n = 0 \<or> \<not> int p dvd n" using assms by simp
  then show "hs_val p n = 0" "hs_unit p n = n" by (simp_all add: hs_val_base hs_unit_base)
qed

lemma abs_sg: "\<bar>hs_sign k\<bar> = 1"
  using hs_sign_pm[where k = k] by auto

lemma pow_aux:
  fixes L c :: int and g :: nat
  assumes "L * L = 1" "even (int (g * g) * c + c * int g)"
  shows "hs_sign (int (g * g) * c) * L ^ g * (hs_sign c * L) ^ g = 1"
proof -
  have "hs_sign c ^ g = hs_sign (c * int g)" by (rule hs_sign_pow)
  moreover have "L ^ g * L ^ g = 1"
    using assms(1) by (metis power_mult_distrib power_one)
  moreover have "hs_sign (int (g * g) * c) * hs_sign (c * int g) = 1"
    using hs_sign_add[where a = "int (g * g) * c" and b = "c * int g"] hs_sign_even[OF assms(2)] by simp
  ultimately show ?thesis by (simp add: power_mult_distrib algebra_simps)
qed

lemma even_aux: "even (int (g * g) * c + c * int g)"
proof -
  have "int (g * g) * c + c * int g = c * (int g * (int g + 1))" by (simp add: algebra_simps)
  moreover have "even (int g * (int g + 1))" by (cases "even (int g)") simp_all
  ultimately show ?thesis by simp
qed

lemma hilbert_int_abs:
  assumes "prime p" "a \<noteq> 0" "b \<noteq> 0"
  shows "\<bar>hilbert_int p a b\<bar> = 1"
proof (cases "p = 2")
  case True
  then show ?thesis by (simp add: hilbert_int_two abs_sg)
next
  case False
  have 1: "\<bar>hs_legendre p (hs_unit p a)\<bar> = 1"
    using hs_legendre_pm[OF assms(1) False hs_unit_unit[OF assms(1) assms(2)]] by auto
  have 2: "\<bar>hs_legendre p (hs_unit p b)\<bar> = 1"
    using hs_legendre_pm[OF assms(1) False hs_unit_unit[OF assms(1) assms(3)]] by auto
  show ?thesis by (simp add: hilbert_int_odd[OF False] abs_mult power_abs abs_sg 1 2)
qed

lemma hilbert_int_pm:
  assumes "prime p" "a \<noteq> 0" "b \<noteq> 0"
  shows "hilbert_int p a b = 1 \<or> hilbert_int p a b = -1"
  using hilbert_int_abs[OF assms] by (cases "0 \<le> hilbert_int p a b") auto

lemma hilbert_int_unit_sq:
  assumes "prime p" "t \<noteq> 0" "b \<noteq> 0"
  shows "hilbert_int p (t * t) b = 1"
proof (cases "p = 2")
  case True
  have ou: "odd (hs_unit p t)" using hs_unit_odd2[OF assms(1) True assms(2)] .
  have vm: "hs_val p (t * t) = hs_val p t + hs_val p t" "hs_unit p (t * t) = hs_unit p t * hs_unit p t"
    using hs_valunit_mult[OF assms(1) assms(2) assms(2)] by simp_all
  have z: "hs_eps2 (hs_unit p t * hs_unit p t) = 0" "hs_omega2 (hs_unit p t * hs_unit p t) = 0"
    using hs_eps2_w2_sq[OF ou] by simp_all
  have ev: "even (hs_eps2 (hs_unit p t * hs_unit p t) * hs_eps2 (hs_unit p b) + int (hs_val p t + hs_val p t) * hs_omega2 (hs_unit p b)
              + int (hs_val p b) * hs_omega2 (hs_unit p t * hs_unit p t))"
  proof -
    have "int (hs_val p t + hs_val p t) = 2 * int (hs_val p t)" by simp
    then show ?thesis by (simp add: z)
  qed
  have "hilbert_int p (t * t) b = hs_sign (hs_eps2 (hs_unit p (t * t)) * hs_eps2 (hs_unit p b) + int (hs_val p (t * t)) * hs_omega2 (hs_unit p b)
                            + int (hs_val p b) * hs_omega2 (hs_unit p (t * t)))"
    by (rule hilbert_int_two[OF True])
  also have "\<dots> = hs_sign (hs_eps2 (hs_unit p t * hs_unit p t) * hs_eps2 (hs_unit p b) + int (hs_val p t + hs_val p t) * hs_omega2 (hs_unit p b)
                      + int (hs_val p b) * hs_omega2 (hs_unit p t * hs_unit p t))"
    by (simp only: vm)
  also have "\<dots> = 1" by (rule hs_sign_even[OF ev])
  finally show ?thesis .
next
  case False
  have vm: "hs_val p (t * t) = hs_val p t + hs_val p t" "hs_unit p (t * t) = hs_unit p t * hs_unit p t"
    using hs_valunit_mult[OF assms(1) assms(2) assms(2)] by simp_all
  have ut: "hs_legendre p (hs_unit p t) * hs_legendre p (hs_unit p t) = 1"
    using hs_legendre_sq[OF assms(1) False hs_unit_unit[OF assms(1) assms(2)]] .
  have ub: "hs_legendre p (hs_unit p b) * hs_legendre p (hs_unit p b) = 1"
    using hs_legendre_sq[OF assms(1) False hs_unit_unit[OF assms(1) assms(3)]] .
  have ev0: "even (hs_val p (t * t))" using vm by simp
  have ev: "even (int (hs_val p (t * t) * hs_val p b) * int ((p - 1) div 2))" using ev0 by simp
  have "hilbert_int p (t * t) b = hs_sign (int (hs_val p (t * t) * hs_val p b) * int ((p - 1) div 2))
          * hs_legendre p (hs_unit p (t * t)) ^ hs_val p b * hs_legendre p (hs_unit p b) ^ hs_val p (t * t)"
    by (rule hilbert_int_odd[OF False])
  also have "\<dots> = 1 * hs_legendre p (hs_unit p (t * t)) ^ hs_val p b * hs_legendre p (hs_unit p b) ^ hs_val p (t * t)"
    by (simp only: hs_sign_even[OF ev])
  also have "\<dots> = 1 * hs_legendre p (hs_unit p t * hs_unit p t) ^ hs_val p b * hs_legendre p (hs_unit p b) ^ (hs_val p t + hs_val p t)"
    by (simp only: vm)
  also have "\<dots> = 1"
  proof -
    have "hs_legendre p (hs_unit p t * hs_unit p t) = 1" using ut hs_legendre_mult[OF assms(1) False] by metis
    moreover have "hs_legendre p (hs_unit p b) ^ (hs_val p t + hs_val p t) = 1"
      using ub by (simp add: power_add power_mult_distrib[symmetric])
    ultimately show ?thesis by simp
  qed
  finally show ?thesis .
qed

lemma hilbert_int_sq:
  assumes "prime p" "a \<noteq> 0" "t \<noteq> 0" "b \<noteq> 0"
  shows "hilbert_int p (a * (t * t)) b = hilbert_int p a b"
  using hilbert_int_mult[OF assms(1) assms(2), of "t * t" b] hilbert_int_unit_sq[OF assms(1) assms(3) assms(4)] assms(3)
  by simp

lemma hilbert_int_neg:
  assumes "prime p" "a \<noteq> 0"
  shows "hilbert_int p a (-a) = 1"
proof -
  have p1: "1 < p" by (rule prime_gt_1_nat[OF assms(1)])
  have h: "hs_val p (a * (-1)) = hs_val p a + hs_val p (-1)" "hs_unit p (a * (-1)) = hs_unit p a * hs_unit p (-1)"
    using hs_valunit_mult[OF assms(1) assms(2), of "-1"] by simp_all
  have vm: "hs_val p (-a) = hs_val p a" "hs_unit p (-a) = - hs_unit p a"
    using h hs_valunit_neg_one[OF p1] by simp_all
  show ?thesis
  proof (cases "p = 2")
    case True
    have ou: "odd (hs_unit p a)" using hs_unit_odd2[OF assms(1) True assms(2)] .
    have ev: "even (hs_eps2 (hs_unit p a) * hs_eps2 (- hs_unit p a) + int (hs_val p a) * hs_omega2 (- hs_unit p a) + int (hs_val p a) * hs_omega2 (hs_unit p a))"
      by (simp add: hs_eps2_neg[OF ou] hs_omega2_neg)
    have "hilbert_int p a (-a) = hs_sign (hs_eps2 (hs_unit p a) * hs_eps2 (hs_unit p (-a)) + int (hs_val p a) * hs_omega2 (hs_unit p (-a)) + int (hs_val p (-a)) * hs_omega2 (hs_unit p a))"
      by (rule hilbert_int_two[OF True])
    also have "\<dots> = hs_sign (hs_eps2 (hs_unit p a) * hs_eps2 (- hs_unit p a) + int (hs_val p a) * hs_omega2 (- hs_unit p a) + int (hs_val p a) * hs_omega2 (hs_unit p a))"
      by (simp only: vm)
    also have "\<dots> = 1" by (rule hs_sign_even[OF ev])
    finally show ?thesis .
  next
    case False
    have ua: "hs_legendre p (hs_unit p a) * hs_legendre p (hs_unit p a) = 1"
      using hs_legendre_sq[OF assms(1) False hs_unit_unit[OF assms(1) assms(2)]] .
    have "hilbert_int p a (-a) = hs_sign (int (hs_val p a * hs_val p (-a)) * int ((p - 1) div 2))
            * hs_legendre p (hs_unit p a) ^ hs_val p (-a) * hs_legendre p (hs_unit p (-a)) ^ hs_val p a"
      by (rule hilbert_int_odd[OF False])
    also have "\<dots> = hs_sign (int (hs_val p a * hs_val p a) * int ((p - 1) div 2)) * hs_legendre p (hs_unit p a) ^ hs_val p a
            * (hs_sign (int ((p - 1) div 2)) * hs_legendre p (hs_unit p a)) ^ hs_val p a"
      by (simp only: vm hs_legendre_neg[OF assms(1) False])
    also have "\<dots> = 1" by (rule pow_aux[OF ua even_aux])
    finally show ?thesis .
  qed
qed

section \<open>Steinberg relation on integers\<close>

text \<open>
  The Steinberg relation $(x, 1-x)_p = 1$ is proved in the form $(xz, yz)_p = 1$ whenever $x + y = z$ with $x, y, z$
  nonzero integers, by a case distinction on which of $x, y, z$ is divisible by $p$; for $p = 2$ the cases reduce to
  finite checks on residues modulo $8$.
\<close>

lemma tab_B1: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. \<forall>s \<in> set [1, 3, 5, 7]. \<forall>t \<in> set [1, 3, 5, 7].
    t = (s + 2 * r) mod 8 \<longrightarrow> even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8) + 1 * hs_omega8 ((s * t) mod 8))"
  by eval

lemma tab_B2: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. \<forall>s \<in> set [1, 3, 5, 7]. \<forall>t \<in> set [1, 3, 5, 7].
    t = (s + 4 * r) mod 8 \<longrightarrow> even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8) + 2 * hs_omega8 ((s * t) mod 8))"
  by eval

lemma tab_B3: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. \<forall>s \<in> set [1, 3, 5, 7]. \<forall>t \<in> set [1, 3, 5, 7].
    t = s \<longrightarrow> even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8)) \<and> even (hs_omega8 ((s * t) mod 8))"
  by eval

lemma tab_A1: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. \<forall>s \<in> set [1, 3, 5, 7]. \<forall>t \<in> set [1, 3, 5, 7].
    (r + s) mod 8 = (2 * t) mod 8 \<longrightarrow>
    even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8) + 1 * (hs_omega8 ((s * t) mod 8) + hs_omega8 ((r * t) mod 8)))"
  by eval

lemma tab_A2: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. \<forall>s \<in> set [1, 3, 5, 7]. \<forall>t \<in> set [1, 3, 5, 7].
    (r + s) mod 8 = 4 \<longrightarrow>
    even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8) + 2 * (hs_omega8 ((s * t) mod 8) + hs_omega8 ((r * t) mod 8)))"
  by eval

lemma tab_A3: "\<forall>r \<in> set [1, 3, 5, 7 :: int]. \<forall>s \<in> set [1, 3, 5, 7]. \<forall>t \<in> set [1, 3, 5, 7].
    (r + s) mod 8 = 0 \<longrightarrow>
    even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8)) \<and> even (hs_omega8 ((s * t) mod 8) + hs_omega8 ((r * t) mod 8))"
  by eval

lemma tbB1:
  assumes "r \<in> {1, 3, 5, 7}" "s \<in> {1, 3, 5, 7}" "t \<in> {1, 3, 5, 7}" "t = (s + 2 * r) mod 8"
  shows "even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8) + 1 * hs_omega8 ((s * t) mod 8))"
  using bspec[OF bspec[OF bspec[OF tab_B1 res_set[OF assms(1)]] res_set[OF assms(2)]] res_set[OF assms(3)]] assms(4)
  by simp

lemma tbB2:
  assumes "r \<in> {1, 3, 5, 7}" "s \<in> {1, 3, 5, 7}" "t \<in> {1, 3, 5, 7}" "t = (s + 4 * r) mod 8"
  shows "even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8) + 2 * hs_omega8 ((s * t) mod 8))"
  using bspec[OF bspec[OF bspec[OF tab_B2 res_set[OF assms(1)]] res_set[OF assms(2)]] res_set[OF assms(3)]] assms(4)
  by simp

lemma tbB3:
  assumes "r \<in> {1, 3, 5, 7}" "s \<in> {1, 3, 5, 7}" "t \<in> {1, 3, 5, 7}" "t = s"
  shows "even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8))" "even (hs_omega8 ((s * t) mod 8))"
  using bspec[OF bspec[OF bspec[OF tab_B3 res_set[OF assms(1)]] res_set[OF assms(2)]] res_set[OF assms(3)]] assms(4)
  by simp_all

lemma tbA1:
  assumes "r \<in> {1, 3, 5, 7}" "s \<in> {1, 3, 5, 7}" "t \<in> {1, 3, 5, 7}" "(r + s) mod 8 = (2 * t) mod 8"
  shows "even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8) + 1 * (hs_omega8 ((s * t) mod 8) + hs_omega8 ((r * t) mod 8)))"
  using bspec[OF bspec[OF bspec[OF tab_A1 res_set[OF assms(1)]] res_set[OF assms(2)]] res_set[OF assms(3)]] assms(4)
  by simp

lemma tbA2:
  assumes "r \<in> {1, 3, 5, 7}" "s \<in> {1, 3, 5, 7}" "t \<in> {1, 3, 5, 7}" "(r + s) mod 8 = 4"
  shows "even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8) + 2 * (hs_omega8 ((s * t) mod 8) + hs_omega8 ((r * t) mod 8)))"
  using bspec[OF bspec[OF bspec[OF tab_A2 res_set[OF assms(1)]] res_set[OF assms(2)]] res_set[OF assms(3)]] assms(4)
  by simp

lemma tbA3:
  assumes "r \<in> {1, 3, 5, 7}" "s \<in> {1, 3, 5, 7}" "t \<in> {1, 3, 5, 7}" "(r + s) mod 8 = 0"
  shows "even (hs_eps8 ((r * t) mod 8) * hs_eps8 ((s * t) mod 8))" "even (hs_omega8 ((s * t) mod 8) + hs_omega8 ((r * t) mod 8))"
  using bspec[OF bspec[OF bspec[OF tab_A3 res_set[OF assms(1)]] res_set[OF assms(2)]] res_set[OF assms(3)]] assms(4)
  by simp_all

lemma m8_B1: fixes x y z u :: int assumes "x = 2 * u" "x + y = z" shows "z mod 8 = (y mod 8 + 2 * (u mod 8)) mod 8"
proof -
  have z: "z = y + 2 * u" using assms by simp
  have "z mod 8 = (y + 2 * u) mod 8" by (simp add: z)
  also have "\<dots> = (y mod 8 + (2 * u) mod 8) mod 8" by (rule mod_add_eq[symmetric])
  also have "(2 * u) mod 8 = (2 * (u mod 8)) mod 8" by (simp add: mod_simps)
  also have "(y mod 8 + (2 * (u mod 8)) mod 8) mod 8 = (y mod 8 + 2 * (u mod 8)) mod 8"
    by (rule mod_add_right_eq)
  finally show ?thesis .
qed

lemma m8_B2: fixes x y z u :: int assumes "x = 4 * u" "x + y = z" shows "z mod 8 = (y mod 8 + 4 * (u mod 8)) mod 8"
proof -
  have z: "z = y + 4 * u" using assms by simp
  have "z mod 8 = (y + 4 * u) mod 8" by (simp add: z)
  also have "\<dots> = (y mod 8 + (4 * u) mod 8) mod 8" by (rule mod_add_eq[symmetric])
  also have "(4 * u) mod 8 = (4 * (u mod 8)) mod 8" by (simp add: mod_simps)
  also have "(y mod 8 + (4 * (u mod 8)) mod 8) mod 8 = (y mod 8 + 4 * (u mod 8)) mod 8"
    by (rule mod_add_right_eq)
  finally show ?thesis .
qed

lemma m8_B3: fixes x y z u :: int assumes "x = 8 * u" "x + y = z" shows "z mod 8 = y mod 8"
proof -
  have z: "z = y + 8 * u" using assms by simp
  show ?thesis by (simp add: z)
qed

lemma m8_A1: fixes x y z w :: int assumes "z = 2 * w" "x + y = z" shows "(x mod 8 + y mod 8) mod 8 = (2 * (w mod 8)) mod 8"
proof -
  have "(x mod 8 + y mod 8) mod 8 = (x + y) mod 8" by (simp add: mod_simps)
  also have "\<dots> = (2 * w) mod 8" using assms by simp
  also have "\<dots> = (2 * (w mod 8)) mod 8" by (simp add: mod_simps)
  finally show ?thesis .
qed

lemma m8_A2: fixes x y z w :: int assumes "z = 4 * w" "odd w" "x + y = z" shows "(x mod 8 + y mod 8) mod 8 = 4"
proof -
  obtain k where k: "w = 2 * k + 1" using assms(2) by (auto elim: oddE)
  have "(x mod 8 + y mod 8) mod 8 = (x + y) mod 8" by (simp add: mod_simps)
  also have "\<dots> = (4 + 8 * k) mod 8" using assms k by (simp add: algebra_simps)
  also have "\<dots> = 4" by simp
  finally show ?thesis .
qed

lemma m8_A3: fixes x y z w :: int assumes "z = 8 * w" "x + y = z" shows "(x mod 8 + y mod 8) mod 8 = 0"
proof -
  have "(x mod 8 + y mod 8) mod 8 = (x + y) mod 8" by (simp add: mod_simps)
  also have "\<dots> = (8 * w) mod 8" using assms by simp
  also have "\<dots> = 0" by simp
  finally show ?thesis .
qed

text \<open>Case B: p divides x but not y (so not z = x + y).\<close>

lemma stein_B:
  assumes pp: "prime p" and nz: "x \<noteq> 0" "y \<noteq> 0" "z \<noteq> 0" and s: "x + y = z"
    and dx: "int p dvd x" and ny: "\<not> int p dvd y"
  shows "hilbert_int p (x * z) (y * z) = 1"
proof -
  have p1: "1 < p" by (rule prime_gt_1_nat[OF pp])
  have nz': "\<not> int p dvd z"
  proof
    assume dzz: "int p dvd z"
    have "z - x = y" using s by linarith
    moreover have "int p dvd z - x" using dzz dx by (rule dvd_diff)
    ultimately show False using ny by simp
  qed
  have vz: "hs_val p z = 0" "hs_unit p z = z" using hs_val_unit[OF nz'] by simp_all
  have vy: "hs_val p y = 0" "hs_unit p y = y" using hs_val_unit[OF ny] by simp_all
  have vxz: "hs_val p (x * z) = hs_val p x" "hs_unit p (x * z) = hs_unit p x * z"
    using hs_valunit_mult[OF pp nz(1) nz(3)] vz by simp_all
  have vyz: "hs_val p (y * z) = 0" "hs_unit p (y * z) = y * z"
    using hs_valunit_mult[OF pp nz(2) nz(3)] vz vy by simp_all
  show ?thesis
  proof (cases "p = 2")
    case False
    have zy: "z - y = x" using s by linarith
    have c1: "hs_legendre p z = hs_legendre p y"
    proof (rule hs_legendre_cong[OF pp False])
      show "int p dvd z - y" using dx zy by simp
    qed
    have yy: "hs_legendre p y * hs_legendre p y = 1" using hs_legendre_sq[OF pp False ny] .
    have "hilbert_int p (x * z) (y * z) = hs_sign (int (hs_val p (x * z) * hs_val p (y * z)) * int ((p - 1) div 2))
          * hs_legendre p (hs_unit p (x * z)) ^ hs_val p (y * z) * hs_legendre p (hs_unit p (y * z)) ^ hs_val p (x * z)"
      by (rule hilbert_int_odd[OF False])
    also have "\<dots> = hs_legendre p (y * z) ^ hs_val p x"
      by (simp only: vxz vyz) (simp add: hs_sign_zero)
    also have "\<dots> = 1" by (simp add: hs_legendre_mult[OF pp False] c1 yy)
    finally show ?thesis .
  next
    case True
    have ox: "odd (hs_unit p x)" using hs_unit_odd2[OF pp True nz(1)] .
    have ip: "int p = 2" using True by simp
    have oy: "odd y" "odd z" using ny nz' ip by simp_all
    have dec: "x = int p ^ hs_val p x * hs_unit p x" using hs_valunit_decomp[OF p1 nz(1)] by simp
    have a0: "hs_val p x \<noteq> 0"
    proof
      assume "hs_val p x = 0"
      then have "x = hs_unit p x" using dec by simp
      then show False using dx ox ip by simp
    qed
    have xe: "x = 2 ^ hs_val p x * hs_unit p x" using dec ip by simp
    have rr: "hs_unit p x mod 8 \<in> {1, 3, 5, 7}" "y mod 8 \<in> {1, 3, 5, 7}" "z mod 8 \<in> {1, 3, 5, 7}"
      using odd_mod8 ox oy by simp_all
    have ex: "hs_eps2 (hs_unit p x * z) = hs_eps8 (((hs_unit p x mod 8) * (z mod 8)) mod 8)"
      using hs_eps2_prod[OF ox oy(2)] .
    have ey: "hs_eps2 (y * z) = hs_eps8 (((y mod 8) * (z mod 8)) mod 8)" using hs_eps2_prod[OF oy(1) oy(2)] .
    have wy: "hs_omega2 (y * z) = hs_omega8 (((y mod 8) * (z mod 8)) mod 8)"
      using hs_omega2_prod[OF oy(1) oy(2)] .
    have ev: "even (hs_eps2 (hs_unit p x * z) * hs_eps2 (y * z) + int (hs_val p x) * hs_omega2 (y * z))"
    proof -
      consider (one) "hs_val p x = 1" | (two) "hs_val p x = 2" | (big) "hs_val p x \<ge> 3" using a0 by linarith
      then show ?thesis
      proof cases
        case one
        then have "x = 2 * hs_unit p x" using xe by simp
        then have h: "z mod 8 = (y mod 8 + 2 * (hs_unit p x mod 8)) mod 8" using m8_B1 s by blast
        show ?thesis unfolding ex ey wy one of_nat_1 by (rule tbB1[OF rr h])
      next
        case two
        then have "x = 4 * hs_unit p x" using xe by simp
        then have h: "z mod 8 = (y mod 8 + 4 * (hs_unit p x mod 8)) mod 8" using m8_B2 s by blast
        show ?thesis unfolding ex ey wy two of_nat_numeral by (rule tbB2[OF rr h])
      next
        case big
        then obtain m where "hs_val p x = m + 3" using le_Suc_ex by (metis add.commute)
        then have "x = 8 * (2 ^ m * hs_unit p x)" using xe by (simp add: algebra_simps power_add)
        then obtain n where "x = 8 * n" by blast
        then have h: "z mod 8 = y mod 8" using m8_B3 s by blast
        have e1: "even (hs_eps2 (hs_unit p x * z) * hs_eps2 (y * z))" unfolding ex ey
          by (rule tbB3(1)[OF rr h])
        have e2': "even (hs_omega2 (y * z))" unfolding wy by (rule tbB3(2)[OF rr h])
        have "even (int (hs_val p x) * hs_omega2 (y * z))" using e2' by simp
        then show ?thesis using e1 by (metis even_add)
      qed
    qed
    have "hilbert_int p (x * z) (y * z) = hs_sign (hs_eps2 (hs_unit p (x * z)) * hs_eps2 (hs_unit p (y * z)) + int (hs_val p (x * z)) * hs_omega2 (hs_unit p (y * z))
                                   + int (hs_val p (y * z)) * hs_omega2 (hs_unit p (x * z)))"
      by (rule hilbert_int_two[OF True])
    also have "\<dots> = hs_sign (hs_eps2 (hs_unit p x * z) * hs_eps2 (y * z) + int (hs_val p x) * hs_omega2 (y * z) + int 0 * hs_omega2 (hs_unit p x * z))"
      by (simp only: vxz vyz)
    also have "\<dots> = 1"
    proof (rule hs_sign_even)
      show "even (hs_eps2 (hs_unit p x * z) * hs_eps2 (y * z) + int (hs_val p x) * hs_omega2 (y * z) + int 0 * hs_omega2 (hs_unit p x * z))"
        using ev by simp
    qed
    finally show ?thesis .
  qed
qed

text \<open>Case A: p divides neither x nor y, but divides z = x + y.\<close>

lemma stein_A:
  assumes pp: "prime p" and nz: "x \<noteq> 0" "y \<noteq> 0" "z \<noteq> 0" and s: "x + y = z"
    and nx: "\<not> int p dvd x" and ny: "\<not> int p dvd y" and dz: "int p dvd z"
  shows "hilbert_int p (x * z) (y * z) = 1"
proof -
  have p1: "1 < p" by (rule prime_gt_1_nat[OF pp])
  have vx: "hs_val p x = 0" "hs_unit p x = x" using hs_val_unit[OF nx] by simp_all
  have vy: "hs_val p y = 0" "hs_unit p y = y" using hs_val_unit[OF ny] by simp_all
  have vxz: "hs_val p (x * z) = hs_val p z" "hs_unit p (x * z) = x * hs_unit p z"
    using hs_valunit_mult[OF pp nz(1) nz(3)] vx by simp_all
  have vyz: "hs_val p (y * z) = hs_val p z" "hs_unit p (y * z) = y * hs_unit p z"
    using hs_valunit_mult[OF pp nz(2) nz(3)] vy by simp_all
  have uz: "\<not> int p dvd hs_unit p z" using hs_unit_unit[OF pp nz(3)] .
  have dec: "z = int p ^ hs_val p z * hs_unit p z" using hs_valunit_decomp[OF p1 nz(3)] by simp
  have g0: "hs_val p z \<noteq> 0"
  proof
    assume "hs_val p z = 0"
    then have "z = hs_unit p z" using dec by simp
    then show False using dz uz by simp
  qed
  show ?thesis
  proof (cases "p = 2")
    case False
    define c where "c = int ((p - 1) div 2)"
    define g where "g = hs_val p z"
    have qp: "prime (int p)" using pp by (simp add: prime_nat_int_transfer)
    have yx: "hs_legendre p y = hs_sign c * hs_legendre p x"
    proof -
      have e: "y - (-x) = z" using s by linarith
      have "int p dvd y - (-x)" using e dz by metis
      then have "hs_legendre p y = hs_legendre p (-x)" by (rule hs_legendre_cong[OF pp False])
      then show ?thesis using hs_legendre_neg[OF pp False] c_def by simp
    qed
    have Ay: "hs_legendre p (y * hs_unit p z) = hs_sign c * hs_legendre p (x * hs_unit p z)"
      by (simp add: hs_legendre_mult[OF pp False] yx mult.assoc)
    have nxu: "\<not> int p dvd x * hs_unit p z" using qp nx uz by (simp add: prime_dvd_mult_iff)
    have LL: "hs_legendre p (x * hs_unit p z) * hs_legendre p (x * hs_unit p z) = 1"
      by (rule hs_legendre_sq[OF pp False nxu])
    have "hilbert_int p (x * z) (y * z) = hs_sign (int (hs_val p (x * z) * hs_val p (y * z)) * int ((p - 1) div 2))
          * hs_legendre p (hs_unit p (x * z)) ^ hs_val p (y * z) * hs_legendre p (hs_unit p (y * z)) ^ hs_val p (x * z)"
      by (rule hilbert_int_odd[OF False])
    also have "\<dots> = hs_sign (int (g * g) * c) * hs_legendre p (x * hs_unit p z) ^ g * (hs_sign c * hs_legendre p (x * hs_unit p z)) ^ g"
      by (simp only: vxz vyz g_def[symmetric] c_def[symmetric] Ay)
    also have "\<dots> = 1" by (rule pow_aux[OF LL even_aux])
    finally show ?thesis .
  next
    case True
    have ow: "odd (hs_unit p z)" using hs_unit_odd2[OF pp True nz(3)] .
    have ip: "int p = 2" using True by simp
    have ox: "odd x" "odd y" using nx ny ip by simp_all
    have ez: "z = 2 ^ hs_val p z * hs_unit p z" using dec ip by simp
    have rr: "x mod 8 \<in> {1, 3, 5, 7}" "y mod 8 \<in> {1, 3, 5, 7}" "hs_unit p z mod 8 \<in> {1, 3, 5, 7}"
      using odd_mod8 ox ow by simp_all
    have ex: "hs_eps2 (x * hs_unit p z) = hs_eps8 (((x mod 8) * (hs_unit p z mod 8)) mod 8)"
      using hs_eps2_prod[OF ox(1) ow] .
    have ey: "hs_eps2 (y * hs_unit p z) = hs_eps8 (((y mod 8) * (hs_unit p z mod 8)) mod 8)"
      using hs_eps2_prod[OF ox(2) ow] .
    have wx: "hs_omega2 (x * hs_unit p z) = hs_omega8 (((x mod 8) * (hs_unit p z mod 8)) mod 8)"
      using hs_omega2_prod[OF ox(1) ow] .
    have wy: "hs_omega2 (y * hs_unit p z) = hs_omega8 (((y mod 8) * (hs_unit p z mod 8)) mod 8)"
      using hs_omega2_prod[OF ox(2) ow] .
    have ev: "even (hs_eps2 (x * hs_unit p z) * hs_eps2 (y * hs_unit p z) + int (hs_val p z) * (hs_omega2 (y * hs_unit p z) + hs_omega2 (x * hs_unit p z)))"
    proof -
      consider (one) "hs_val p z = 1" | (two) "hs_val p z = 2" | (big) "hs_val p z \<ge> 3" using g0 by linarith
      then show ?thesis
      proof cases
        case one
        then have "z = 2 * hs_unit p z" using ez by simp
        then have h: "(x mod 8 + y mod 8) mod 8 = (2 * (hs_unit p z mod 8)) mod 8" using m8_A1 s by blast
        show ?thesis unfolding ex ey wx wy one of_nat_1 by (rule tbA1[OF rr h])
      next
        case two
        then have "z = 4 * hs_unit p z" using ez by simp
        then have h: "(x mod 8 + y mod 8) mod 8 = 4" using m8_A2 s ow by blast
        show ?thesis unfolding ex ey wx wy two of_nat_numeral by (rule tbA2[OF rr h])
      next
        case big
        then obtain m where "hs_val p z = m + 3" using le_Suc_ex by (metis add.commute)
        then have "z = 8 * (2 ^ m * hs_unit p z)" using ez by (simp add: algebra_simps power_add)
        then obtain n where "z = 8 * n" by blast
        then have h: "(x mod 8 + y mod 8) mod 8 = 0" using m8_A3 s by blast
        have e1: "even (hs_eps2 (x * hs_unit p z) * hs_eps2 (y * hs_unit p z))" unfolding ex ey
          by (rule tbA3(1)[OF rr h])
        have e2': "even (hs_omega2 (y * hs_unit p z) + hs_omega2 (x * hs_unit p z))" unfolding wx wy
          by (rule tbA3(2)[OF rr h])
        have "even (int (hs_val p z) * (hs_omega2 (y * hs_unit p z) + hs_omega2 (x * hs_unit p z)))"
          using e2' by simp
        then show ?thesis using e1 by (metis even_add)
      qed
    qed
    have "hilbert_int p (x * z) (y * z) = hs_sign (hs_eps2 (hs_unit p (x * z)) * hs_eps2 (hs_unit p (y * z)) + int (hs_val p (x * z)) * hs_omega2 (hs_unit p (y * z))
                                   + int (hs_val p (y * z)) * hs_omega2 (hs_unit p (x * z)))"
      by (rule hilbert_int_two[OF True])
    also have "\<dots> = hs_sign (hs_eps2 (x * hs_unit p z) * hs_eps2 (y * hs_unit p z) + int (hs_val p z) * hs_omega2 (y * hs_unit p z)
                       + int (hs_val p z) * hs_omega2 (x * hs_unit p z))"
      by (simp only: vxz vyz)
    also have "\<dots> = 1"
    proof (rule hs_sign_even)
      show "even (hs_eps2 (x * hs_unit p z) * hs_eps2 (y * hs_unit p z) + int (hs_val p z) * hs_omega2 (y * hs_unit p z)
                  + int (hs_val p z) * hs_omega2 (x * hs_unit p z))"
        using ev by (simp add: algebra_simps)
    qed
    finally show ?thesis .
  qed
qed

lemma stein_C:
  assumes pp: "prime p" and nz: "x \<noteq> 0" "y \<noteq> 0" "z \<noteq> 0" and s: "x + y = z"
    and nx: "\<not> int p dvd x" and ny: "\<not> int p dvd y" and nzz: "\<not> int p dvd z"
  shows "hilbert_int p (x * z) (y * z) = 1"
proof (cases "p = 2")
  case True
  have ip: "int p = 2" using True by simp
  have "\<not> (2 :: int) dvd x" "\<not> (2 :: int) dvd y" "\<not> (2 :: int) dvd z" using nx ny nzz ip
    by simp_all
  then have False using s by presburger
  then show ?thesis by simp
next
  case False
  have "hs_val p (x * z) = 0" "hs_val p (y * z) = 0"
    using hs_valunit_mult[OF pp nz(1) nz(3)] hs_valunit_mult[OF pp nz(2) nz(3)] hs_val_unit[OF nx] hs_val_unit[OF ny] hs_val_unit[OF nzz]
    by simp_all
  then show ?thesis by (simp add: hilbert_int_odd[OF False] hs_sign_zero)
qed

theorem hilbert_int_steinberg_int:
  assumes pp: "prime p" and nz: "x \<noteq> 0" "y \<noteq> 0" "z \<noteq> 0" and s: "x + y = z"
  shows "hilbert_int p (x * z) (y * z) = 1"
proof -
  have p1: "1 < p" by (rule prime_gt_1_nat[OF pp])
  have main: "\<And>n. \<forall>x y z. nat \<bar>z\<bar> = n \<longrightarrow> x \<noteq> 0 \<longrightarrow> y \<noteq> 0 \<longrightarrow> z \<noteq> 0 \<longrightarrow> x + y = z
                  \<longrightarrow> hilbert_int p (x * z) (y * z) = 1"
  proof -
    fix n
    show "\<forall>x y z. nat \<bar>z\<bar> = n \<longrightarrow> x \<noteq> 0 \<longrightarrow> y \<noteq> 0 \<longrightarrow> z \<noteq> 0 \<longrightarrow> x + y = z
                  \<longrightarrow> hilbert_int p (x * z) (y * z) = 1"
    proof (induction n rule: less_induct)
      case (less n)
      show ?case
      proof (intro allI impI)
        fix x y z
        assume hn: "nat \<bar>z\<bar> = n" and nzx: "x \<noteq> 0" and nzy: "y \<noteq> 0" and nzz: "z \<noteq> 0" and s: "x + y = z"
        have nzs: "x \<noteq> 0" "y \<noteq> 0" "z \<noteq> 0" using nzx nzy nzz by simp_all
        show "hilbert_int p (x * z) (y * z) = 1"
        proof (cases "int p dvd x \<and> int p dvd y")
          case True
          then obtain x' y' where x: "x = int p * x'" and y: "y = int p * y'" by blast
          define z' where "z' = x' + y'"
          have z: "z = int p * z'" using s x y z'_def by (simp add: algebra_simps)
          have nz': "x' \<noteq> 0" "y' \<noteq> 0" "z' \<noteq> 0" using nzs x y z by auto
          have lt: "nat \<bar>z'\<bar> < n"
          proof -
            have "\<bar>z'\<bar> \<ge> 1" using nz'(3) by simp
            then have "int p * \<bar>z'\<bar> > 1 * \<bar>z'\<bar>" using p1
              by (intro mult_strict_right_mono) simp_all
            then have "\<bar>z'\<bar> < \<bar>z\<bar>" using z by (simp add: abs_mult)
            then show ?thesis using hn by arith
          qed
          have IH: "hilbert_int p (x' * z') (y' * z') = 1"
            using less.IH[OF lt] nz' z'_def by blast
          have pne: "int p \<noteq> 0" using p1 by simp
          have ex: "x * z = (x' * z') * (int p * int p)" using x z by (simp add: algebra_simps)
          have ey: "y * z = (y' * z') * (int p * int p)" using y z by (simp add: algebra_simps)
          have n1: "x' * z' \<noteq> 0" "y' * z' \<noteq> 0" using nz' by simp_all
          have yz0: "y * z \<noteq> 0" using nzy nzz by simp
          have "hilbert_int p (x * z) (y * z) = hilbert_int p ((x' * z') * (int p * int p)) (y * z)"
            using ex by simp
          also have "\<dots> = hilbert_int p (x' * z') (y * z)" by (rule hilbert_int_sq[OF pp n1(1) pne yz0])
          also have "\<dots> = hilbert_int p (y * z) (x' * z')" by (rule hilbert_int_sym)
          also have "\<dots> = hilbert_int p ((y' * z') * (int p * int p)) (x' * z')" using ey by simp
          also have "\<dots> = hilbert_int p (y' * z') (x' * z')"
            by (rule hilbert_int_sq[OF pp n1(2) pne n1(1)])
          also have "\<dots> = hilbert_int p (x' * z') (y' * z')" by (rule hilbert_int_sym)
          finally show ?thesis using IH by simp
        next
          case False
          show ?thesis
          proof (cases "int p dvd x")
            case True
            then have "\<not> int p dvd y" using False by simp
            then show ?thesis using stein_B[OF pp nzs s True] by simp
          next
            case nx: False
            show ?thesis
            proof (cases "int p dvd y")
              case True
              have s': "y + x = z" using s by simp
              have "hilbert_int p (y * z) (x * z) = 1" using stein_B[OF pp nzy nzx nzz s' True nx] .
              then show ?thesis using hilbert_int_sym by metis
            next
              case ny: False
              show ?thesis
              proof (cases "int p dvd z")
                case True then show ?thesis using stein_A[OF pp nzs s nx ny] by simp
              next
                case False then show ?thesis using stein_C[OF pp nzs s nx ny] by simp
              qed
            qed
          qed
        qed
      qed
    qed
  qed
  show ?thesis using main[where n = "nat \<bar>z\<bar>"] nz s by blast
qed

section \<open>The symbol on rationals\<close>

text \<open>
  The symbol on nonzero rationals is obtained by applying the integer symbol to the representatives
  $\mathrm{sqclass}(a) = \mathit{numerator}\cdot\mathit{denominator}$, which agree with $a$ up to a square. The
  properties proved for integers are transferred: values in $\{1,-1\}$, symmetry, multiplicativity, invariance under
  squares, $(a,-a)_p = 1$ and the Steinberg relation $(a,1-a)_p = 1$.
\<close>

definition hs_sqclass :: "rat \<Rightarrow> int" where
  "hs_sqclass a = fst (quotient_of a) * snd (quotient_of a)"

definition hilbert :: "nat \<Rightarrow> rat \<Rightarrow> rat \<Rightarrow> int" where
  "hilbert p a b = hilbert_int p (hs_sqclass a) (hs_sqclass b)"

definition hilbert_inf :: "rat \<Rightarrow> rat \<Rightarrow> int" where
  "hilbert_inf a b = (if a < 0 \<and> b < 0 then -1 else 1)"

lemma qparts:
  assumes "a \<noteq> 0"
  obtains n d where "a = of_int n / of_int d" "n \<noteq> 0" "d \<noteq> 0" "hs_sqclass a = n * d"
proof -
  obtain n d where q: "quotient_of a = (n, d)" by (cases "quotient_of a") blast
  have d: "d > 0" using quotient_of_denom_pos[OF q] .
  have a: "a = of_int n / of_int d" using quotient_of_div[OF q] .
  have n: "n \<noteq> 0" using a assms by auto
  show thesis
    using that[where n = n and d = d] a n d q by (simp add: hs_sqclass_def)
qed

lemma hs_sqclass_ne0:
  assumes "a \<noteq> 0"
  shows "hs_sqclass a \<noteq> 0"
proof -
  obtain n d where nd: "a = of_int n / of_int d" "n \<noteq> 0" "d \<noteq> 0" "hs_sqclass a = n * d"
    using qparts[OF assms] .
  then show ?thesis by simp
qed

lemma hs_sqclass_rep:
  assumes "a = of_int x / of_int z" "z \<noteq> 0" "a \<noteq> 0"
  obtains d where "d \<noteq> 0" "hs_sqclass a * (z * z) = (x * z) * (d * d)"
proof -
  obtain n d where nd: "a = of_int n / of_int d" "n \<noteq> 0" "d \<noteq> 0" "hs_sqclass a = n * d"
    using qparts[OF assms(3)] .
  have "(of_int n :: rat) * of_int z = of_int x * of_int d"
    using assms(1) nd(1) assms(2) nd(3) by (simp add: field_simps)
  then have "n * z = x * d" by (metis of_int_eq_iff of_int_mult)
  then have "hs_sqclass a * (z * z) = (x * z) * (d * d)" using nd(4) by (simp add: algebra_simps)
  then show thesis using that nd(3) by blast
qed

lemma hilbert_int_sqclass_rep:
  assumes "prime p" "a = of_int x / of_int z" "x \<noteq> 0" "z \<noteq> 0" "b \<noteq> 0"
  shows "hilbert_int p (hs_sqclass a) b = hilbert_int p (x * z) b"
proof -
  have a0: "a \<noteq> 0" using assms(2,3,4) by simp
  have xz0: "x * z \<noteq> 0" using assms(3,4) by simp
  obtain d where d: "d \<noteq> 0" "hs_sqclass a * (z * z) = (x * z) * (d * d)"
    using hs_sqclass_rep[OF assms(2) assms(4) a0] .
  have "hilbert_int p (hs_sqclass a) b = hilbert_int p (hs_sqclass a * (z * z)) b"
    by (rule hilbert_int_sq[OF assms(1) hs_sqclass_ne0[OF a0] assms(4) assms(5), symmetric])
  also have "\<dots> = hilbert_int p ((x * z) * (d * d)) b" by (simp only: d(2))
  also have "\<dots> = hilbert_int p (x * z) b" by (rule hilbert_int_sq[OF assms(1) xz0 d(1) assms(5)])
  finally show ?thesis .
qed

lemma hilbert_sym: "hilbert p a b = hilbert p b a"
  by (simp add: hilbert_def hilbert_int_sym)

lemma hilbert_pm:
  assumes "prime p" "a \<noteq> 0" "b \<noteq> 0"
  shows "hilbert p a b = 1 \<or> hilbert p a b = -1"
  using hilbert_int_pm[OF assms(1) hs_sqclass_ne0[OF assms(2)] hs_sqclass_ne0[OF assms(3)]]
    by (simp add: hilbert_def)

lemma hilbert_mult:
  assumes "prime p" "a \<noteq> 0" "a' \<noteq> 0" "b \<noteq> 0"
  shows "hilbert p (a * a') b = hilbert p a b * hilbert p a' b"
proof -
  obtain n d where nd: "a = of_int n / of_int d" "n \<noteq> 0" "d \<noteq> 0" "hs_sqclass a = n * d"
    using qparts[OF assms(2)] .
  obtain n' d' where nd': "a' = of_int n' / of_int d'" "n' \<noteq> 0" "d' \<noteq> 0" "hs_sqclass a' = n' * d'"
    using qparts[OF assms(3)] .
  have e: "a * a' = of_int (n * n') / of_int (d * d')" using nd(1) nd'(1) by simp
  have "hilbert_int p (hs_sqclass (a * a')) (hs_sqclass b) = hilbert_int p ((n * n') * (d * d')) (hs_sqclass b)"
    using hilbert_int_sqclass_rep[OF assms(1) e _ _ hs_sqclass_ne0[OF assms(4)]] nd(2,3) nd'(2,3) by simp
  also have "(n * n') * (d * d') = hs_sqclass a * hs_sqclass a'" using nd(4) nd'(4)
    by (simp add: algebra_simps)
  also have "hilbert_int p (hs_sqclass a * hs_sqclass a') (hs_sqclass b) = hilbert_int p (hs_sqclass a) (hs_sqclass b) * hilbert_int p (hs_sqclass a') (hs_sqclass b)"
    using hilbert_int_mult[OF assms(1) hs_sqclass_ne0[OF assms(2)] hs_sqclass_ne0[OF assms(3)]] .
  finally show ?thesis by (simp add: hilbert_def)
qed

lemma hilbert_mult_right:
  assumes "prime p" "a \<noteq> 0" "b \<noteq> 0" "b' \<noteq> 0"
  shows "hilbert p a (b * b') = hilbert p a b * hilbert p a b'"
  using hilbert_mult[OF assms(1) assms(3) assms(4) assms(2)] by (simp add: hilbert_sym)

lemma hilbert_square_one:
  assumes "prime p" "c \<noteq> 0" "b \<noteq> 0"
  shows "hilbert p (c * c) b = 1"
proof -
  obtain n d where nd: "c = of_int n / of_int d" "n \<noteq> 0" "d \<noteq> 0" "hs_sqclass c = n * d"
    using qparts[OF assms(2)] .
  have e: "c * c = of_int (n * n) / of_int (d * d)" using nd(1) by simp
  have "hilbert_int p (hs_sqclass (c * c)) (hs_sqclass b) = hilbert_int p ((n * n) * (d * d)) (hs_sqclass b)"
    using hilbert_int_sqclass_rep[OF assms(1) e _ _ hs_sqclass_ne0[OF assms(3)]] nd(2,3) by simp
  also have "(n * n) * (d * d) = (n * d) * (n * d)" by (simp add: algebra_simps)
  also have "hilbert_int p ((n * d) * (n * d)) (hs_sqclass b) = 1"
    using hilbert_int_unit_sq[OF assms(1) _ hs_sqclass_ne0[OF assms(3)], of "n * d"] nd(2,3) by simp
  finally show ?thesis by (simp add: hilbert_def)
qed

theorem hilbert_square_invariant:
  assumes "prime p" "a \<noteq> 0" "c \<noteq> 0" "b \<noteq> 0"
  shows "hilbert p (a * c\<^sup>2) b = hilbert p a b"
proof -
  have "c * c \<noteq> 0" using assms(3) by simp
  then show ?thesis
    using hilbert_mult[OF assms(1) assms(2) _ assms(4), of "c * c"] hilbert_square_one[OF assms(1) assms(3) assms(4)]
    by (simp add: power2_eq_square)
qed

theorem hilbert_neg:
  assumes "prime p" "a \<noteq> 0"
  shows "hilbert p a (-a) = 1"
proof -
  obtain n d where nd: "a = of_int n / of_int d" "n \<noteq> 0" "d \<noteq> 0" "hs_sqclass a = n * d"
    using qparts[OF assms(2)] .
  have e: "-a = of_int (-n) / of_int d" using nd(1) by simp
  have "hilbert p a (-a) = hilbert p (-a) a" by (rule hilbert_sym)
  also have "\<dots> = hilbert_int p (hs_sqclass (-a)) (hs_sqclass a)" by (simp add: hilbert_def)
  also have "\<dots> = hilbert_int p ((-n) * d) (hs_sqclass a)"
    using hilbert_int_sqclass_rep[OF assms(1) e _ _ hs_sqclass_ne0[OF assms(2)]] nd(2,3) by simp
  also have "(-n) * d = - (hs_sqclass a)" using nd(4) by simp
  also have "hilbert_int p (- (hs_sqclass a)) (hs_sqclass a) = hilbert_int p (hs_sqclass a) (- (hs_sqclass a))" by (rule hilbert_int_sym)
  also have "\<dots> = 1" using hilbert_int_neg[OF assms(1) hs_sqclass_ne0[OF assms(2)]] .
  finally show ?thesis .
qed

theorem hilbert_steinberg:
  assumes "prime p" "a \<noteq> 0" "a \<noteq> 1"
  shows "hilbert p a (1 - a) = 1"
proof -
  obtain n d where nd: "a = of_int n / of_int d" "n \<noteq> 0" "d \<noteq> 0" "hs_sqclass a = n * d"
    using qparts[OF assms(2)] .
  have one: "1 - a \<noteq> 0" using assms(3) by simp
  have nd1: "n \<noteq> d" using nd(1,3) assms(3) by auto
  have e: "1 - a = of_int (d - n) / of_int d" using nd(1) nd(3) by (simp add: field_simps)
  have "hilbert p a (1 - a) = hilbert_int p (hs_sqclass a) (hs_sqclass (1 - a))" by (simp add: hilbert_def)
  also have "\<dots> = hilbert_int p (n * d) (hs_sqclass (1 - a))"
    using hilbert_int_sqclass_rep[OF assms(1) nd(1) nd(2) nd(3) hs_sqclass_ne0[OF one]] .
  also have "\<dots> = hilbert_int p (hs_sqclass (1 - a)) (n * d)" by (rule hilbert_int_sym)
  also have "\<dots> = hilbert_int p ((d - n) * d) (n * d)"
    using hilbert_int_sqclass_rep[OF assms(1) e _ nd(3), of "n * d"] nd1 nd(2,3) by simp
  also have "\<dots> = hilbert_int p (n * d) ((d - n) * d)" by (rule hilbert_int_sym)
  also have "\<dots> = 1"
    using hilbert_int_steinberg_int[OF assms(1), of n "d - n" d] nd(2,3) nd1 by simp
  finally show ?thesis .
qed

section \<open>The real place\<close>

text \<open>
  At the real place $(a,b)_\infty = -1$ if and only if $a < 0$ and $b < 0$; the same properties are proved.
\<close>

lemma hilbert_inf_pm: "hilbert_inf a b = 1 \<or> hilbert_inf a b = -1"
  by (simp add: hilbert_inf_def)

lemma hilbert_inf_sym: "hilbert_inf a b = hilbert_inf b a"
  by (auto simp: hilbert_inf_def)

lemma hilbert_inf_mult:
  assumes "a \<noteq> 0" "a' \<noteq> 0" "b \<noteq> 0"
  shows "hilbert_inf (a * a') b = hilbert_inf a b * hilbert_inf a' b"
  using assms
  by (auto simp: hilbert_inf_def mult_less_0_iff not_less order_le_less)

lemma hilbert_inf_square:
  assumes "c \<noteq> 0"
  shows "hilbert_inf (a * c\<^sup>2) b = hilbert_inf a b"
proof -
  have "c\<^sup>2 > 0" using assms by simp
  then show ?thesis by (auto simp: hilbert_inf_def mult_less_0_iff not_less order_le_less)
qed

lemma hilbert_inf_neg: "hilbert_inf a (-a) = 1"
  by (auto simp: hilbert_inf_def)

lemma hilbert_inf_steinberg: "hilbert_inf a (1 - a) = 1"
  by (auto simp: hilbert_inf_def)

section \<open>Checks by evaluation\<close>

text \<open>
  Values of the symbol at small arguments, checked by evaluation of the executable definitions.
\<close>

lemma hilbert_value_m1_m1_2: "hilbert 2 (-1) (-1) = -1" by eval
lemma hilbert_value_m1_m1_3: "hilbert 3 (-1) (-1) = 1" by eval
lemma hilbert_value_2_3_3: "hilbert 3 2 3 = -1" by eval
lemma hilbert_value_3_3_2: "hilbert 2 3 3 = -1" by eval
lemma hilbert_value_5_7_inf: "hilbert_inf 5 7 = 1" by eval
lemma hilbert_value_m5_m7_inf: "hilbert_inf (-5) (-7) = -1" by eval
lemma hilbert_value_7_m1_2: "hilbert 2 7 (-1) = -1" by eval

text \<open>A pair with denominators.\<close>

lemma hilbert_value_rational:
  "hilbert 2 (-6/35) (10/3) = -1" "hilbert 3 (-6/35) (10/3) = 1"
  "hilbert 5 (-6/35) (10/3) = -1" "hilbert 7 (-6/35) (10/3) = 1"
  by eval+


section \<open>Hasse invariants of diagonal forms\<close>

text \<open>
  Hasse invariants of diagonal quadratic forms over $\mathbb{Q}$ at a prime and at the real place, defined from the
  symbol, with checks by evaluation.
\<close>

fun hasse_with :: "(rat \<Rightarrow> rat \<Rightarrow> int) \<Rightarrow> rat list \<Rightarrow> int" where
  "hasse_with h [] = 1"
| "hasse_with h (a # as) = prod_list (map (h a) as) * hasse_with h as"

definition hasse :: "nat \<Rightarrow> rat list \<Rightarrow> int" where "hasse p = hasse_with (hilbert p)"
definition hasse_inf :: "rat list \<Rightarrow> int" where "hasse_inf = hasse_with hilbert_inf"

text \<open>
  The Hasse invariant $c_p$ of the diagonal form $\langle a_1,\dots,a_n\rangle$ is the product of $(a_i,a_j)_p$ over
  $i < j$.\<close>

lemma hasse_swap:
  assumes "\<And>x y. h x y = h y x"
  shows "hasse_with h (a # b # cs) = hasse_with h (b # a # cs)"
  using assms by (simp add: algebra_simps)

lemma prod_list_pm:
  fixes f :: "'a \<Rightarrow> int"
  assumes "\<And>y. y \<in> set bs \<Longrightarrow> f y = 1 \<or> f y = -1"
  shows "prod_list (map f bs) = 1 \<or> prod_list (map f bs) = -1"
  using assms
proof (induction bs)
  case Nil then show ?case by simp
next
  case (Cons b bs)
  have "f b = 1 \<or> f b = -1" using Cons.prems by simp
  moreover have "prod_list (map f bs) = 1 \<or> prod_list (map f bs) = -1"
    by (rule Cons.IH) (use Cons.prems in fastforce)
  ultimately show ?case by auto
qed

lemma hasse_pm:
  assumes "\<And>x y. x \<in> set as \<Longrightarrow> y \<in> set as \<Longrightarrow> h x y = 1 \<or> h x y = -1"
  shows "hasse_with h as = 1 \<or> hasse_with h as = -1"
  using assms
proof (induction as)
  case Nil then show ?case by simp
next
  case (Cons a as)
  have "prod_list (map (h a) as) = 1 \<or> prod_list (map (h a) as) = -1"
    by (rule prod_list_pm) (use Cons.prems in fastforce)
  moreover have "hasse_with h as = 1 \<or> hasse_with h as = -1"
    by (rule Cons.IH) (use Cons.prems in fastforce)
  ultimately show ?case by auto
qed

lemma hasse_pm_nonzero:
  assumes "prime p" "\<forall>a \<in> set as. a \<noteq> 0"
  shows "hasse p as = 1 \<or> hasse p as = -1"
  unfolding hasse_def
proof (rule hasse_pm)
  fix x y assume "x \<in> set as" "y \<in> set as"
  then show "hilbert p x y = 1 \<or> hilbert p x y = -1" using assms hilbert_pm by blast
qed

lemma hasse_values_1111:
  "hasse 2 [1, 1, 1, 1] = 1" "hasse 3 [1, 1, 1, 1] = 1" "hasse 5 [1, 1, 1, 1] = 1" "hasse 7 [1, 1, 1, 1] = 1"
  "hasse_inf [1, 1, 1, 1] = 1"
  by (simp_all add: hasse_def hasse_inf_def) eval+

lemma hasse_values_1117:
  "hasse 2 [1, 1, 1, 7] = 1" "hasse 3 [1, 1, 1, 7] = 1" "hasse 5 [1, 1, 1, 7] = 1"
  "hasse 7 [1, 1, 1, 7] = 1" "hasse 11 [1, 1, 1, 7] = 1" "hasse_inf [1, 1, 1, 7] = 1"
  by (simp_all add: hasse_def hasse_inf_def) eval+

text \<open>Nontrivial invariants: $\langle 3,3,3\rangle$ has $c_2 = c_3 = -1$; $\langle 3,5,15\rangle$ has $c_2 = c_5 = -1$;
  $\langle -1,-1,-1\rangle$ has $c_2 = -1$; $\langle 1/2,3/5\rangle$ has $c_3 = c_5 = -1$.\<close>

lemma hasse_values_nontrivial:
  "hasse 2 [3, 3, 3] = -1" "hasse 3 [3, 3, 3] = -1" "hasse 5 [3, 3, 3] = 1" "hasse 7 [3, 3, 3] = 1"
  "hasse 2 [3, 5, 15] = -1" "hasse 3 [3, 5, 15] = 1" "hasse 5 [3, 5, 15] = -1" "hasse 7 [3, 5, 15] = 1"
  "hasse 2 [-1, -1, -1] = -1" "hasse 3 [-1, -1, -1] = 1" "hasse_inf [-1, -1, -1] = -1"
  "hasse 2 [1/2, 3/5] = 1" "hasse 3 [1/2, 3/5] = -1" "hasse 5 [1/2, 3/5] = -1" "hasse 7 [1/2, 3/5] = 1"
  by (simp_all add: hasse_def hasse_inf_def) eval+

end
