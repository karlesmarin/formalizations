(*  Title:      Hilbert_Reciprocity.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD
*)

section \<open>Hilbert reciprocity over the rationals\<close>

theory Hilbert_Reciprocity
  imports Rational_Hilbert_Symbol
begin

text \<open>
  For nonzero rational numbers $a$ and $b$ the Hilbert symbol $(a,b)_p$ is $1$ at every prime $p$ that divides
  neither $2$ nor the numerators and denominators of $a$ and $b$, and Hilbert's reciprocity law states that
  $(a,b)_\infty \prod_p (a,b)_p = 1$. The proof is the one of Serre \<^cite>\<open>"Serre1973"\<close> (Chapter III, Theorem 3): by
  multiplicativity in each argument it is enough to treat $a, b \in \{-1, 2\} \cup \{\text{odd primes}\}$, and these
  cases follow from quadratic reciprocity and its two supplementary laws.
\<close>

subsection \<open>The symbol on integers and the product over finitely many places\<close>

lemma hs_sqclass_of_int [simp]: "hs_sqclass (of_int a) = a"
  by (simp add: hs_sqclass_def quotient_of_int)

lemma hilbert_of_int: "hilbert p (of_int a) (of_int b) = hilbert_int p a b"
  by (simp add: hilbert_def)

text \<open>The product of the symbols at the real place and at the primes of a set $S$.\<close>

definition hilbert_prod_int :: "nat set \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "hilbert_prod_int S a b = hilbert_inf (of_int a) (of_int b) * (\<Prod>p\<in>S. hilbert_int p a b)"

lemma hilbert_prod_int_sym: "hilbert_prod_int S a b = hilbert_prod_int S b a"
proof -
  have "(\<Prod>p\<in>S. hilbert_int p a b) = (\<Prod>p\<in>S. hilbert_int p b a)"
    by (rule prod.cong[OF refl]) (rule hilbert_int_sym)
  then show ?thesis unfolding hilbert_prod_int_def
    by (simp only: hilbert_inf_sym[where a = "of_int a" and b = "of_int b"])
qed

lemma hilbert_prod_int_mult_left:
  assumes "\<forall>p\<in>S. prime p" "a \<noteq> 0" "a' \<noteq> 0" "b \<noteq> 0"
  shows "hilbert_prod_int S (a * a') b = hilbert_prod_int S a b * hilbert_prod_int S a' b"
proof -
  have "(\<Prod>p\<in>S. hilbert_int p (a * a') b) = (\<Prod>p\<in>S. hilbert_int p a b * hilbert_int p a' b)"
  proof (rule prod.cong[OF refl])
    fix p assume "p \<in> S"
    then show "hilbert_int p (a * a') b = hilbert_int p a b * hilbert_int p a' b"
      using hilbert_int_mult[OF _ assms(2) assms(3)] assms(1) by blast
  qed
  then have prods: "(\<Prod>p\<in>S. hilbert_int p (a * a') b) = (\<Prod>p\<in>S. hilbert_int p a b) * (\<Prod>p\<in>S. hilbert_int p a' b)"
    by (simp add: prod.distrib)
  have inf: "hilbert_inf (of_int (a * a')) (of_int b)
      = hilbert_inf (of_int a) (of_int b) * hilbert_inf (of_int a') (of_int b)"
    using hilbert_inf_mult[where a = "of_int a" and a' = "of_int a'" and b = "of_int b"] assms by simp
  show ?thesis unfolding hilbert_prod_int_def by (simp only: prods inf) (simp add: algebra_simps)
qed

lemma hilbert_prod_int_mult_right:
  assumes "\<forall>p\<in>S. prime p" "a \<noteq> 0" "b \<noteq> 0" "b' \<noteq> 0"
  shows "hilbert_prod_int S a (b * b') = hilbert_prod_int S a b * hilbert_prod_int S a b'"
proof -
  have "hilbert_prod_int S a (b * b') = hilbert_prod_int S (b * b') a" by (rule hilbert_prod_int_sym)
  also have "\<dots> = hilbert_prod_int S b a * hilbert_prod_int S b' a"
    by (rule hilbert_prod_int_mult_left[OF assms(1) assms(3) assms(4) assms(2)])
  also have "\<dots> = hilbert_prod_int S a b * hilbert_prod_int S a b'"
    by (simp only: hilbert_prod_int_sym[where S = S and a = b and b = a] hilbert_prod_int_sym[where S = S and a = b' and b = a])
  finally show ?thesis .
qed

lemma hilbert_prod_int_support:
  assumes "finite S" "T \<subseteq> S" "\<And>p. p \<in> S \<Longrightarrow> p \<notin> T \<Longrightarrow> hilbert_int p a b = 1"
  shows "hilbert_prod_int S a b = hilbert_inf (of_int a) (of_int b) * (\<Prod>p\<in>T. hilbert_int p a b)"
proof -
  have "(\<Prod>p\<in>S. hilbert_int p a b) = (\<Prod>p\<in>S - T. hilbert_int p a b) * (\<Prod>p\<in>T. hilbert_int p a b)"
    by (rule prod.subset_diff[OF assms(2) assms(1)])
  moreover have "(\<Prod>p\<in>S - T. hilbert_int p a b) = 1" by (rule prod.neutral) (use assms(3) in auto)
  ultimately show ?thesis by (simp add: hilbert_prod_int_def)
qed

text \<open>The statement of reciprocity for a pair of integers, for all finite sets $S$ of primes containing the
  primes that divide $2ab$.\<close>

definition hs_recip_ok :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "hs_recip_ok a b \<longleftrightarrow>
    (\<forall>S. finite S \<longrightarrow> (\<forall>p\<in>S. prime p) \<longrightarrow> (\<forall>p. prime p \<longrightarrow> int p dvd 2 * a * b \<longrightarrow> p \<in> S)
         \<longrightarrow> hilbert_prod_int S a b = 1)"

lemma recip_okI:
  assumes "\<And>S. finite S \<Longrightarrow> \<forall>p\<in>S. prime p \<Longrightarrow> (\<And>p. prime p \<Longrightarrow> int p dvd 2 * a * b \<Longrightarrow> p \<in> S)
             \<Longrightarrow> hilbert_prod_int S a b = 1"
  shows "hs_recip_ok a b"
  unfolding hs_recip_ok_def using assms by blast

lemma hs_recip_ok_sym: "hs_recip_ok a b \<Longrightarrow> hs_recip_ok b a"
proof (rule recip_okI)
  fix S :: "nat set"
  assume ok: "hs_recip_ok a b" and fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * b * a \<Longrightarrow> p \<in> S"
  have "\<And>p. prime p \<Longrightarrow> int p dvd 2 * a * b \<Longrightarrow> p \<in> S"
  proof -
    fix p assume "prime p" "int p dvd 2 * a * b"
    then show "p \<in> S" using cov[where p = p] by (simp add: ac_simps)
  qed
  then have "hilbert_prod_int S a b = 1" using ok fin pr unfolding hs_recip_ok_def by blast
  then show "hilbert_prod_int S b a = 1" by (simp add: hilbert_prod_int_sym)
qed

lemma hs_recip_ok_mult_right:
  assumes "hs_recip_ok a b" "hs_recip_ok a b'" "a \<noteq> 0" "b \<noteq> 0" "b' \<noteq> 0"
  shows "hs_recip_ok a (b * b')"
proof (rule recip_okI)
  fix S :: "nat set"
  assume fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * a * (b * b') \<Longrightarrow> p \<in> S"
  have c1: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * a * b \<Longrightarrow> p \<in> S"
  proof -
    fix p assume "prime p" and d: "int p dvd 2 * a * b"
    have e1: "2 * a * (b * b') = 2 * a * b * b'" by (rule mult.assoc[symmetric])
    then have "int p dvd 2 * a * (b * b')" by (subst e1) (rule dvd_mult2[OF d])
    then show "p \<in> S" using cov[OF \<open>prime p\<close>] by blast
  qed
  have c2: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * a * b' \<Longrightarrow> p \<in> S"
  proof -
    fix p assume "prime p" and d: "int p dvd 2 * a * b'"
    have hs_eps2: "2 * a * (b * b') = 2 * a * b' * b" by (simp add: algebra_simps)
    then have "int p dvd 2 * a * (b * b')" by (subst hs_eps2) (rule dvd_mult2[OF d])
    then show "p \<in> S" using cov[OF \<open>prime p\<close>] by blast
  qed
  have h1: "hilbert_prod_int S a b = 1" using assms(1) fin pr c1 unfolding hs_recip_ok_def by blast
  have h2: "hilbert_prod_int S a b' = 1" using assms(2) fin pr c2 unfolding hs_recip_ok_def by blast
  show "hilbert_prod_int S a (b * b') = 1" using hilbert_prod_int_mult_right[OF pr assms(3,4,5)] h1 h2 by simp
qed

subsection \<open>Local values at the generators\<close>

lemma prime_two_nat: "prime (2 :: nat)"
  by simp

definition hs_avoids_prime :: "nat \<Rightarrow> int \<Rightarrow> bool" where
  "hs_avoids_prime p a \<longleftrightarrow> a = -1 \<or> (\<exists>q. prime q \<and> a = int q \<and> q \<noteq> p)"

lemma not_dvd_one: assumes "prime p" shows "\<not> int p dvd 1"
proof
  assume "int p dvd 1"
  then have "\<bar>int p\<bar> = 1" by (simp only: zdvd1_eq)
  then have "p = 1" by simp
  then show False using prime_gt_1_nat[OF assms] by simp
qed

lemma hs_avoids_prime_m1: "hs_avoids_prime p (-1)"
  unfolding hs_avoids_prime_def by simp

lemma hs_avoids_prime_int: "prime q \<Longrightarrow> p \<noteq> q \<Longrightarrow> hs_avoids_prime p (int q)"
  unfolding hs_avoids_prime_def by auto

lemma hs_avoids_prime_not_dvd:
  assumes "prime p" "hs_avoids_prime p a"
  shows "\<not> int p dvd a"
proof -
  from assms(2) consider "a = -1" | q where "prime q" "a = int q" "q \<noteq> p"
    unfolding hs_avoids_prime_def by blast
  then show ?thesis
  proof cases
    case 1 then show ?thesis using not_dvd_one[OF assms(1)] by simp
  next
    case 2
    have "\<not> p dvd q"
    proof
      assume "p dvd q"
      then have "p = q" using primes_dvd_imp_eq[OF assms(1) \<open>prime q\<close>] by simp
      then show False using \<open>q \<noteq> p\<close> by simp
    qed
    then show ?thesis using 2 by simp
  qed
qed

lemma hilbert_int_units:
  assumes "prime p" "p \<noteq> 2" "\<not> int p dvd a" "\<not> int p dvd b"
  shows "hilbert_int p a b = 1"
proof -
  have a: "hs_val p a = 0" "hs_unit p a = a" using hs_val_unit[OF assms(3)] by simp_all
  have b: "hs_val p b = 0" "hs_unit p b = b" using hs_val_unit[OF assms(4)] by simp_all
  show ?thesis by (simp add: hilbert_int_odd[OF assms(2)] a b)
qed

lemma hilbert_int_away:
  assumes "prime p" "p \<noteq> 2" "hs_avoids_prime p a" "hs_avoids_prime p b"
  shows "hilbert_int p a b = 1"
  by (rule hilbert_int_units[OF assms(1) assms(2) hs_avoids_prime_not_dvd[OF assms(1) assms(3)] hs_avoids_prime_not_dvd[OF assms(1) assms(4)]])

lemma hs_valunit_m1:
  assumes "prime p"
  shows "hs_val p (-1) = 0" "hs_unit p (-1) = -1"
  using hs_valunit_neg_one[OF prime_gt_1_nat[OF assms]] by simp_all

lemma hs_valunit_self:
  assumes "prime p"
  shows "hs_val p (int p) = 1" "hs_unit p (int p) = 1"
proof -
  have "hs_valunit p (int p) = (1, 1)"
    by (rule hs_valunit_unique[OF assms]) (simp, rule not_dvd_one[OF assms])
  then show "hs_val p (int p) = 1" "hs_unit p (int p) = 1" by (simp_all add: hs_val_def hs_unit_def)
qed

lemma hs_valunit_other:
  assumes "prime p" "prime q" "p \<noteq> q"
  shows "hs_val p (int q) = 0" "hs_unit p (int q) = int q"
  using hs_val_unit[OF hs_avoids_prime_not_dvd[OF assms(1) hs_avoids_prime_int[OF assms(2) assms(3)]]]
    by simp_all

lemma hs_eps2_one [simp]: "hs_eps2 1 = 0" and hs_eps2_m1 [simp]: "hs_eps2 (-1) = 1"
  and hs_omega2_one [simp]: "hs_omega2 1 = 0" and hs_omega2_m1 [simp]: "hs_omega2 (-1) = 0"
  by (simp_all add: hs_eps2_def hs_omega2_def)

lemma hs_legendre_one:
  assumes "prime p" "p \<noteq> 2"
  shows "hs_legendre p 1 = 1"
proof -
  have "prime (int p)" using assms(1) by simp
  then show ?thesis by (simp add: hs_legendre_eq[OF assms] Legendre_1_left)
qed

subsection \<open>Parity lemmas on the signs\<close>

lemma ev_mod2: "even (x mod 2) \<longleftrightarrow> even (x :: int)"
  by presburger

lemma hs_sign_mod2: "hs_sign (k mod 2) = hs_sign k"
  unfolding hs_sign_def by (simp only: ev_mod2)

lemma hs_sign_mod2_mult: "hs_sign ((x mod 2) * (y mod 2)) = hs_sign (x * y)"
  unfolding hs_sign_def by (simp add: even_mult_iff ev_mod2)

lemma hs_sign_self: "hs_sign (x * x) = hs_sign x"
  unfolding hs_sign_def by (simp add: even_mult_iff)

lemma hs_eps2_int:
  assumes "1 \<le> q"
  shows "hs_eps2 (int q) = int ((q - 1) div 2) mod 2"
  using assms by (simp add: hs_eps2_def zdiv_int of_nat_diff)

lemma hs_omega2_int:
  assumes "1 \<le> q"
  shows "hs_omega2 (int q) = int ((q ^ 2 - 1) div 8) mod 2"
proof -
  have h: "1 \<le> q ^ 2" using assms by (intro one_le_power) simp_all
  show ?thesis using h by (simp add: hs_omega2_def zdiv_int of_nat_diff power2_eq_square)
qed

lemma hs_sign_eps2_int:
  assumes "1 \<le> q"
  shows "hs_sign (hs_eps2 (int q)) = hs_sign (int ((q - 1) div 2))"
  by (simp add: hs_eps2_int[OF assms] hs_sign_mod2)

lemma hs_sign_omega2_int:
  assumes "1 \<le> q"
  shows "hs_sign (hs_omega2 (int q)) = hs_sign (int ((q ^ 2 - 1) div 8))"
  by (simp add: hs_omega2_int[OF assms] hs_sign_mod2)

subsection \<open>Reciprocity for the generators\<close>

text \<open>The generators of the group of rational classes modulo squares are $-1$ and the primes. In each case below,
  the symbol is $1$ at all primes outside the displayed finite set, and the product over that set is computed from
  the two supplementary laws or from quadratic reciprocity.\<close>

lemma hilbert_prod_int_one_left:
  assumes "\<forall>p\<in>S. prime p" "b \<noteq> 0"
  shows "hilbert_prod_int S 1 b = 1"
proof -
  have "\<And>p. p \<in> S \<Longrightarrow> hilbert_int p 1 b = 1"
    using hilbert_int_unit_sq[OF _ _ assms(2), where t = 1] assms(1) by force
  then have "(\<Prod>p\<in>S. hilbert_int p 1 b) = 1" by simp
  then show ?thesis by (simp add: hilbert_prod_int_def hilbert_inf_def)
qed

lemma hs_recip_ok_mm: "hs_recip_ok (-1) (-1)"
proof (rule recip_okI)
  fix S :: "nat set"
  assume fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * (-1) * (-1) \<Longrightarrow> p \<in> S"
  have two: "2 \<in> S" by (rule cov[OF prime_two_nat]) simp
  have rest: "\<And>p. p \<in> S \<Longrightarrow> p \<notin> {2} \<Longrightarrow> hilbert_int p (-1) (-1) = 1"
  proof -
    fix p assume "p \<in> S" "p \<notin> {2}"
    then have pp: "prime p" "p \<noteq> 2" using pr by auto
    show "hilbert_int p (-1) (-1) = 1"
      by (rule hilbert_int_away[OF pp(1) pp(2) hs_avoids_prime_m1 hs_avoids_prime_m1])
  qed
  have supp: "hilbert_prod_int S (-1) (-1) = hilbert_inf (of_int (-1)) (of_int (-1)) * (\<Prod>p\<in>{2}. hilbert_int p (-1) (-1))"
    by (rule hilbert_prod_int_support[OF fin _ rest]) (use two in simp)
  have h2: "hilbert_int 2 (-1) (-1) = -1" by eval
  show "hilbert_prod_int S (-1) (-1) = 1" using supp h2 by (simp add: hilbert_inf_def)
qed

lemma hs_recip_ok_m2: "hs_recip_ok (-1) (int 2)"
proof (rule recip_okI)
  fix S :: "nat set"
  assume fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * (-1) * int 2 \<Longrightarrow> p \<in> S"
  have two: "2 \<in> S" by (rule cov[OF prime_two_nat]) simp
  have rest: "\<And>p. p \<in> S \<Longrightarrow> p \<notin> {2} \<Longrightarrow> hilbert_int p (-1) (int 2) = 1"
  proof -
    fix p assume "p \<in> S" "p \<notin> {2}"
    then have pp: "prime p" "p \<noteq> 2" using pr by auto
    show "hilbert_int p (-1) (int 2) = 1"
      by (rule hilbert_int_away[OF pp(1) pp(2) hs_avoids_prime_m1 hs_avoids_prime_int[OF prime_two_nat pp(2)]])
  qed
  have supp: "hilbert_prod_int S (-1) (int 2) = hilbert_inf (of_int (-1)) (of_int (int 2)) * (\<Prod>p\<in>{2}. hilbert_int p (-1) (int 2))"
    by (rule hilbert_prod_int_support[OF fin _ rest]) (use two in simp)
  have h2: "hilbert_int 2 (-1) (int 2) = 1" by eval
  show "hilbert_prod_int S (-1) (int 2) = 1" using supp h2 by (simp add: hilbert_inf_def)
qed

lemma hs_recip_ok_22: "hs_recip_ok (int 2) (int 2)"
proof (rule recip_okI)
  fix S :: "nat set"
  assume fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * int 2 * int 2 \<Longrightarrow> p \<in> S"
  have two: "2 \<in> S" by (rule cov[OF prime_two_nat]) simp
  have rest: "\<And>p. p \<in> S \<Longrightarrow> p \<notin> {2} \<Longrightarrow> hilbert_int p (int 2) (int 2) = 1"
  proof -
    fix p assume "p \<in> S" "p \<notin> {2}"
    then have pp: "prime p" "p \<noteq> 2" using pr by auto
    show "hilbert_int p (int 2) (int 2) = 1"
      by (rule hilbert_int_away[OF pp(1) pp(2) hs_avoids_prime_int[OF prime_two_nat pp(2)] hs_avoids_prime_int[OF prime_two_nat pp(2)]])
  qed
  have supp: "hilbert_prod_int S (int 2) (int 2) = hilbert_inf (of_int (int 2)) (of_int (int 2)) * (\<Prod>p\<in>{2}. hilbert_int p (int 2) (int 2))"
    by (rule hilbert_prod_int_support[OF fin _ rest]) (use two in simp)
  have h2: "hilbert_int 2 (int 2) (int 2) = 1" by eval
  show "hilbert_prod_int S (int 2) (int 2) = 1" using supp h2 by (simp add: hilbert_inf_def)
qed

lemma hs_recip_ok_mq:
  assumes q: "prime q" "q \<noteq> 2"
  shows "hs_recip_ok (-1) (int q)"
proof (rule recip_okI)
  fix S :: "nat set"
  assume fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * (-1) * int q \<Longrightarrow> p \<in> S"
  have two: "2 \<in> S" by (rule cov[OF prime_two_nat]) simp
  have qS: "q \<in> S" by (rule cov[OF q(1)]) simp
  have rest: "\<And>p. p \<in> S \<Longrightarrow> p \<notin> {2, q} \<Longrightarrow> hilbert_int p (-1) (int q) = 1"
  proof -
    fix p assume "p \<in> S" "p \<notin> {2, q}"
    then have pp: "prime p" "p \<noteq> 2" "p \<noteq> q" using pr by auto
    show "hilbert_int p (-1) (int q) = 1"
      by (rule hilbert_int_away[OF pp(1) pp(2) hs_avoids_prime_m1 hs_avoids_prime_int[OF q(1) pp(3)]])
  qed
  have supp: "hilbert_prod_int S (-1) (int q) = hilbert_inf (of_int (-1)) (of_int (int q)) * (\<Prod>p\<in>{2, q}. hilbert_int p (-1) (int q))"
    by (rule hilbert_prod_int_support[OF fin _ rest]) (use two qS in simp)
  have q1: "1 \<le> q" using prime_gt_1_nat[OF q(1)] by simp
  have h2: "hilbert_int 2 (-1) (int q) = hs_sign (int ((q - 1) div 2))"
  proof -
    have "hilbert_int 2 (-1) (int q) = hs_sign (hs_eps2 (hs_unit 2 (-1)) * hs_eps2 (hs_unit 2 (int q)) + int (hs_val 2 (-1)) * hs_omega2 (hs_unit 2 (int q))
                                  + int (hs_val 2 (int q)) * hs_omega2 (hs_unit 2 (-1)))"
      by (rule hilbert_int_two) simp
    also have "\<dots> = hs_sign (hs_eps2 (int q))"
      using hs_valunit_m1[OF prime_two_nat] hs_valunit_other[OF prime_two_nat q(1)] q(2) by simp
    also have "\<dots> = hs_sign (int ((q - 1) div 2))" by (rule hs_sign_eps2_int[OF q1])
    finally show ?thesis .
  qed
  have hq: "hilbert_int q (-1) (int q) = hs_sign (int ((q - 1) div 2))"
  proof -
    have "hilbert_int q (-1) (int q) = hs_sign (int (hs_val q (-1) * hs_val q (int q)) * int ((q - 1) div 2))
          * hs_legendre q (hs_unit q (-1)) ^ hs_val q (int q) * hs_legendre q (hs_unit q (int q)) ^ hs_val q (-1)"
      by (rule hilbert_int_odd[OF q(2)])
    also have "\<dots> = hs_legendre q (-1)" using hs_valunit_m1[OF q(1)] hs_valunit_self[OF q(1)] by simp
    also have "\<dots> = hs_sign (int ((q - 1) div 2))" by (rule hs_legendre_m1[OF q(1) q(2)])
    finally show ?thesis .
  qed
  have inf: "hilbert_inf (of_int (-1)) (of_int (int q)) = 1" by (simp add: hilbert_inf_def)
  have "q \<noteq> 2" using q(2) .
  then show "hilbert_prod_int S (-1) (int q) = 1" using supp inf h2 hq hs_sign_sq by simp
qed

lemma hs_recip_ok_2q:
  assumes q: "prime q" "q \<noteq> 2"
  shows "hs_recip_ok (int 2) (int q)"
proof (rule recip_okI)
  fix S :: "nat set"
  assume fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * int 2 * int q \<Longrightarrow> p \<in> S"
  have two: "2 \<in> S" by (rule cov[OF prime_two_nat]) simp
  have qS: "q \<in> S" by (rule cov[OF q(1)]) simp
  have rest: "\<And>p. p \<in> S \<Longrightarrow> p \<notin> {2, q} \<Longrightarrow> hilbert_int p (int 2) (int q) = 1"
  proof -
    fix p assume "p \<in> S" "p \<notin> {2, q}"
    then have pp: "prime p" "p \<noteq> 2" "p \<noteq> q" using pr by auto
    show "hilbert_int p (int 2) (int q) = 1"
      by (rule hilbert_int_away[OF pp(1) pp(2) hs_avoids_prime_int[OF prime_two_nat pp(2)] hs_avoids_prime_int[OF q(1) pp(3)]])
  qed
  have supp: "hilbert_prod_int S (int 2) (int q) = hilbert_inf (of_int (int 2)) (of_int (int q)) * (\<Prod>p\<in>{2, q}. hilbert_int p (int 2) (int q))"
    by (rule hilbert_prod_int_support[OF fin _ rest]) (use two qS in simp)
  have q1: "1 \<le> q" using prime_gt_1_nat[OF q(1)] by simp
  have h2: "hilbert_int 2 (int 2) (int q) = hs_sign (int ((q ^ 2 - 1) div 8))"
  proof -
    have "hilbert_int 2 (int 2) (int q) = hs_sign (hs_eps2 (hs_unit 2 (int 2)) * hs_eps2 (hs_unit 2 (int q)) + int (hs_val 2 (int 2)) * hs_omega2 (hs_unit 2 (int q))
                                  + int (hs_val 2 (int q)) * hs_omega2 (hs_unit 2 (int 2)))"
      by (rule hilbert_int_two) simp
    also have "\<dots> = hs_sign (hs_omega2 (int q))"
      using hs_valunit_self[OF prime_two_nat] hs_valunit_other[OF prime_two_nat q(1)] q(2) by simp
    also have "\<dots> = hs_sign (int ((q ^ 2 - 1) div 8))" by (rule hs_sign_omega2_int[OF q1])
    finally show ?thesis .
  qed
  have hq: "hilbert_int q (int 2) (int q) = hs_sign (int ((q ^ 2 - 1) div 8))"
  proof -
    have "hilbert_int q (int 2) (int q) = hs_sign (int (hs_val q (int 2) * hs_val q (int q)) * int ((q - 1) div 2))
          * hs_legendre q (hs_unit q (int 2)) ^ hs_val q (int q) * hs_legendre q (hs_unit q (int q)) ^ hs_val q (int 2)"
      by (rule hilbert_int_odd[OF q(2)])
    also have "\<dots> = hs_legendre q 2"
      using hs_valunit_other[OF q(1) prime_two_nat] hs_valunit_self[OF q(1)] q(2) by simp
    also have "\<dots> = Legendre 2 (int q)" by (rule hs_legendre_eq[OF q(1) q(2)])
    also have "\<dots> = (-1) ^ (((nat (int q)) ^ 2 - 1) div 8)"
    proof (rule supplement2_Legendre)
      have "2 < q" using prime_gt_1_nat[OF q(1)] q(2) by arith
      then show "2 < int q" by simp
      show "prime (int q)" using q(1) by simp
    qed
    also have "\<dots> = hs_sign (int ((q ^ 2 - 1) div 8))" by (simp add: hs_sign_neg_one_pow)
    finally show ?thesis .
  qed
  have inf: "hilbert_inf (of_int (int 2)) (of_int (int q)) = 1" by (simp add: hilbert_inf_def)
  have "q \<noteq> 2" using q(2) .
  then show "hilbert_prod_int S (int 2) (int q) = 1" using supp inf h2 hq hs_sign_sq by simp
qed

lemma hs_recip_ok_qq:
  assumes q: "prime q" "q \<noteq> 2"
  shows "hs_recip_ok (int q) (int q)"
proof (rule recip_okI)
  fix S :: "nat set"
  assume fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * int q * int q \<Longrightarrow> p \<in> S"
  have two: "2 \<in> S" by (rule cov[OF prime_two_nat]) simp
  have qS: "q \<in> S" by (rule cov[OF q(1)]) simp
  have rest: "\<And>p. p \<in> S \<Longrightarrow> p \<notin> {2, q} \<Longrightarrow> hilbert_int p (int q) (int q) = 1"
  proof -
    fix p assume "p \<in> S" "p \<notin> {2, q}"
    then have pp: "prime p" "p \<noteq> 2" "p \<noteq> q" using pr by auto
    show "hilbert_int p (int q) (int q) = 1"
      by (rule hilbert_int_away[OF pp(1) pp(2) hs_avoids_prime_int[OF q(1) pp(3)] hs_avoids_prime_int[OF q(1) pp(3)]])
  qed
  have supp: "hilbert_prod_int S (int q) (int q) = hilbert_inf (of_int (int q)) (of_int (int q)) * (\<Prod>p\<in>{2, q}. hilbert_int p (int q) (int q))"
    by (rule hilbert_prod_int_support[OF fin _ rest]) (use two qS in simp)
  have q1: "1 \<le> q" using prime_gt_1_nat[OF q(1)] by simp
  have h2: "hilbert_int 2 (int q) (int q) = hs_sign (int ((q - 1) div 2))"
  proof -
    have "hilbert_int 2 (int q) (int q) = hs_sign (hs_eps2 (hs_unit 2 (int q)) * hs_eps2 (hs_unit 2 (int q)) + int (hs_val 2 (int q)) * hs_omega2 (hs_unit 2 (int q))
                                  + int (hs_val 2 (int q)) * hs_omega2 (hs_unit 2 (int q)))"
      by (rule hilbert_int_two) simp
    also have "\<dots> = hs_sign (hs_eps2 (int q) * hs_eps2 (int q))"
      using hs_valunit_other[OF prime_two_nat q(1)] q(2) by simp
    also have "\<dots> = hs_sign (int ((q - 1) div 2) mod 2 * (int ((q - 1) div 2) mod 2))"
      by (simp add: hs_eps2_int[OF q1])
    also have "\<dots> = hs_sign (int ((q - 1) div 2))" by (simp only: hs_sign_self hs_sign_mod2)
    finally show ?thesis .
  qed
  have hq: "hilbert_int q (int q) (int q) = hs_sign (int ((q - 1) div 2))"
  proof -
    have "hilbert_int q (int q) (int q) = hs_sign (int (hs_val q (int q) * hs_val q (int q)) * int ((q - 1) div 2))
          * hs_legendre q (hs_unit q (int q)) ^ hs_val q (int q) * hs_legendre q (hs_unit q (int q)) ^ hs_val q (int q)"
      by (rule hilbert_int_odd[OF q(2)])
    then show ?thesis using hs_valunit_self[OF q(1)] hs_legendre_one[OF q(1) q(2)] by simp
  qed
  have inf: "hilbert_inf (of_int (int q)) (of_int (int q)) = 1" by (simp add: hilbert_inf_def)
  have "q \<noteq> 2" using q(2) .
  then show "hilbert_prod_int S (int q) (int q) = 1" using supp inf h2 hq hs_sign_sq by simp
qed

lemma hs_recip_ok_qr:
  assumes q: "prime q" "q \<noteq> 2" and r: "prime r" "r \<noteq> 2" and qr: "q \<noteq> r"
  shows "hs_recip_ok (int q) (int r)"
proof (rule recip_okI)
  fix S :: "nat set"
  assume fin: "finite S" and pr: "\<forall>p\<in>S. prime p"
    and cov: "\<And>p. prime p \<Longrightarrow> int p dvd 2 * int q * int r \<Longrightarrow> p \<in> S"
  have two: "2 \<in> S" by (rule cov[OF prime_two_nat]) simp
  have qS: "q \<in> S" by (rule cov[OF q(1)]) simp
  have rS: "r \<in> S" by (rule cov[OF r(1)]) simp
  have rest: "\<And>p. p \<in> S \<Longrightarrow> p \<notin> {2, q, r} \<Longrightarrow> hilbert_int p (int q) (int r) = 1"
  proof -
    fix p assume "p \<in> S" "p \<notin> {2, q, r}"
    then have pp: "prime p" "p \<noteq> 2" "p \<noteq> q" "p \<noteq> r" using pr by auto
    show "hilbert_int p (int q) (int r) = 1"
      by (rule hilbert_int_away[OF pp(1) pp(2) hs_avoids_prime_int[OF q(1) pp(3)] hs_avoids_prime_int[OF r(1) pp(4)]])
  qed
  have supp: "hilbert_prod_int S (int q) (int r) = hilbert_inf (of_int (int q)) (of_int (int r))
        * (\<Prod>p\<in>{2, q, r}. hilbert_int p (int q) (int r))"
    by (rule hilbert_prod_int_support[OF fin _ rest]) (use two qS rS in simp)
  have q1: "1 \<le> q" using prime_gt_1_nat[OF q(1)] by simp
  have r1: "1 \<le> r" using prime_gt_1_nat[OF r(1)] by simp
  have q2: "2 < q" using prime_gt_1_nat[OF q(1)] q(2) by arith
  have r2: "2 < r" using prime_gt_1_nat[OF r(1)] r(2) by arith
  have h2: "hilbert_int 2 (int q) (int r) = hs_sign (int ((q - 1) div 2) * int ((r - 1) div 2))"
  proof -
    have "hilbert_int 2 (int q) (int r) = hs_sign (hs_eps2 (hs_unit 2 (int q)) * hs_eps2 (hs_unit 2 (int r)) + int (hs_val 2 (int q)) * hs_omega2 (hs_unit 2 (int r))
                                  + int (hs_val 2 (int r)) * hs_omega2 (hs_unit 2 (int q)))"
      by (rule hilbert_int_two) simp
    also have "\<dots> = hs_sign (hs_eps2 (int q) * hs_eps2 (int r))"
      using hs_valunit_other[OF prime_two_nat q(1)] hs_valunit_other[OF prime_two_nat r(1)] q(2) r(2) by simp
    also have "\<dots> = hs_sign (int ((q - 1) div 2) mod 2 * (int ((r - 1) div 2) mod 2))"
      by (simp add: hs_eps2_int[OF q1] hs_eps2_int[OF r1])
    finally show ?thesis by (simp only: hs_sign_mod2_mult)
  qed
  have hq: "hilbert_int q (int q) (int r) = Legendre (int r) (int q)"
  proof -
    have "hilbert_int q (int q) (int r) = hs_sign (int (hs_val q (int q) * hs_val q (int r)) * int ((q - 1) div 2))
          * hs_legendre q (hs_unit q (int q)) ^ hs_val q (int r) * hs_legendre q (hs_unit q (int r)) ^ hs_val q (int q)"
      by (rule hilbert_int_odd[OF q(2)])
    also have "\<dots> = hs_legendre q (int r)"
      using hs_valunit_self[OF q(1)] hs_valunit_other[OF q(1) r(1) qr] by simp
    finally show ?thesis by (simp add: hs_legendre_eq[OF q(1) q(2)])
  qed
  have hr: "hilbert_int r (int q) (int r) = Legendre (int q) (int r)"
  proof -
    have "hilbert_int r (int q) (int r) = hs_sign (int (hs_val r (int q) * hs_val r (int r)) * int ((r - 1) div 2))
          * hs_legendre r (hs_unit r (int q)) ^ hs_val r (int r) * hs_legendre r (hs_unit r (int r)) ^ hs_val r (int q)"
      by (rule hilbert_int_odd[OF r(2)])
    also have "\<dots> = hs_legendre r (int q)"
      using hs_valunit_self[OF r(1)] hs_valunit_other[OF r(1) q(1)] qr by simp
    finally show ?thesis by (simp add: hs_legendre_eq[OF r(1) r(2)])
  qed
  have QR: "Legendre (int q) (int r) * Legendre (int r) (int q) = hs_sign (int ((q - 1) div 2) * int ((r - 1) div 2))"
    using Quadratic_Reciprocity[OF r(1) r2 q(1) q2 qr[symmetric]]
    by (simp add: mult.commute hs_sign_neg_one_pow)
  have inf: "hilbert_inf (of_int (int q)) (of_int (int r)) = 1" by (simp add: hilbert_inf_def)
  have d: "2 \<noteq> q" "2 \<noteq> r" "q \<noteq> r" using q(2) r(2) qr by simp_all
  have "(\<Prod>p\<in>{2, q, r}. hilbert_int p (int q) (int r)) = hilbert_int 2 (int q) (int r) * (hilbert_int q (int q) (int r) * hilbert_int r (int q) (int r))"
    using d by simp
  also have "\<dots> = hs_sign (int ((q - 1) div 2) * int ((r - 1) div 2))
        * (Legendre (int q) (int r) * Legendre (int r) (int q))"
    by (simp only: h2 hq hr mult.commute)
  also have "\<dots> = 1" using QR hs_sign_sq by simp
  finally show "hilbert_prod_int S (int q) (int r) = 1" using supp inf by simp
qed

subsection \<open>Reciprocity for all pairs of integers\<close>

definition hs_generator :: "int \<Rightarrow> bool" where
  "hs_generator a \<longleftrightarrow> a = 1 \<or> a = -1 \<or> (\<exists>q. prime q \<and> a = int q)"

lemma hs_generator_nonzero: "hs_generator a \<Longrightarrow> a \<noteq> 0"
  unfolding hs_generator_def using prime_gt_1_nat by auto

lemma hs_recip_ok_one_left:
  assumes "b \<noteq> 0"
  shows "hs_recip_ok 1 b"
  by (rule recip_okI) (simp add: hilbert_prod_int_one_left assms)

lemma hs_recip_ok_m_prime:
  assumes "prime q"
  shows "hs_recip_ok (-1) (int q)"
proof (cases "q = 2")
  case True
  then show ?thesis by (subst True) (rule hs_recip_ok_m2)
next
  case False
  then show ?thesis using hs_recip_ok_mq[OF assms] by simp
qed

lemma hs_recip_ok_prime_prime:
  assumes q: "prime q" and r: "prime r"
  shows "hs_recip_ok (int q) (int r)"
proof (cases "q = 2")
  case q2: True
  show ?thesis
  proof (cases "r = 2")
    case True
    then show ?thesis using q2 by (subst q2, subst True) (rule hs_recip_ok_22)
  next
    case False
    then show ?thesis using q2 hs_recip_ok_2q[OF r] by (subst q2) simp
  qed
next
  case q2: False
  show ?thesis
  proof (cases "r = 2")
    case True
    have "hs_recip_ok (int r) (int q)" using q2 q by (subst True) (rule hs_recip_ok_2q, simp_all)
    then show ?thesis by (rule hs_recip_ok_sym)
  next
    case r2: False
    show ?thesis
    proof (cases "q = r")
      case True
      then show ?thesis using hs_recip_ok_qq[OF q q2] by (subst True[symmetric]) simp
    next
      case False
      then show ?thesis using hs_recip_ok_qr[OF q q2 r r2] by simp
    qed
  qed
qed

lemma hs_recip_ok_gen:
  assumes "hs_generator a" "hs_generator b"
  shows "hs_recip_ok a b"
proof -
  have one: "\<And>c. hs_generator c \<Longrightarrow> hs_recip_ok 1 c"
    using hs_recip_ok_one_left hs_generator_nonzero by blast
  have one': "\<And>c. hs_generator c \<Longrightarrow> hs_recip_ok c 1" using one hs_recip_ok_sym by blast
  from assms(2) consider (b_one) "b = 1" | (b_m1) "b = -1" | (b_pr) r where "prime r" "b = int r"
    unfolding hs_generator_def by blast
  then show ?thesis
  proof cases
    case b_one
    then show ?thesis using one'[OF assms(1)] by (simp add: b_one)
  next
    case b_m1
    from assms(1) consider (a_one) "a = 1" | (a_m1) "a = -1" | (a_pr) q where "prime q" "a = int q"
      unfolding hs_generator_def by blast
    then show ?thesis
    proof cases
      case a_one
      then show ?thesis using one[where c = "-1"] by (simp add: a_one b_m1 hs_generator_def)
    next
      case a_m1
      then show ?thesis using hs_recip_ok_mm by (simp add: a_m1 b_m1)
    next
      case a_pr
      then have "hs_recip_ok (-1) (int q)" using hs_recip_ok_m_prime by blast
      then have "hs_recip_ok (int q) (-1)" by (rule hs_recip_ok_sym)
      then show ?thesis using a_pr(2) b_m1 by simp
    qed
  next
    case b_pr
    from assms(1) consider (a_one) "a = 1" | (a_m1) "a = -1" | (a_pr) q where "prime q" "a = int q"
      unfolding hs_generator_def by blast
    then show ?thesis
    proof cases
      case a_one
      then show ?thesis using one[OF assms(2)] by (simp add: a_one)
    next
      case a_m1
      then show ?thesis using hs_recip_ok_m_prime[OF b_pr(1)] by (simp add: a_m1 b_pr(2))
    next
      case a_pr
      then show ?thesis using hs_recip_ok_prime_prime[OF a_pr(1) b_pr(1)] by (simp add: a_pr(2) b_pr(2))
    qed
  qed
qed
text \<open>Induction over the factorisation of a nonzero integer into $\pm 1$ and primes.\<close>

lemma int_factor_induct:
  assumes "P 1" "P (-1)" "\<And>q. prime q \<Longrightarrow> P (int q)"
    and "\<And>x y. x \<noteq> 0 \<Longrightarrow> y \<noteq> 0 \<Longrightarrow> P x \<Longrightarrow> P y \<Longrightarrow> P (x * y)"
    and "n \<noteq> 0"
  shows "P n"
proof -
  have main: "\<And>m. \<forall>n. n \<noteq> 0 \<longrightarrow> nat \<bar>n\<bar> = m \<longrightarrow> P n"
  proof -
    fix m
    show "\<forall>n. n \<noteq> 0 \<longrightarrow> nat \<bar>n\<bar> = m \<longrightarrow> P n"
    proof (induction m rule: less_induct)
      case (less m)
      show ?case
      proof (intro allI impI)
        fix n :: int
        assume n0: "n \<noteq> 0" and hm: "nat \<bar>n\<bar> = m"
        show "P n"
        proof (cases "nat \<bar>n\<bar> = 1")
          case True
          then have "\<bar>n\<bar> = 1" by (simp add: nat_eq_iff)
          then have "n = 1 \<or> n = -1" by (cases "0 \<le> n") auto
          then show ?thesis using assms(1,2) by auto
        next
          case False
          obtain q where q: "prime q" "q dvd nat \<bar>n\<bar>" using prime_factor_nat[OF False] by blast
          have "int q dvd int (nat \<bar>n\<bar>)" using q(2) by simp
          then have "int q dvd n" by simp
          then obtain n' where n': "n = int q * n'" by blast
          have q1: "1 < q" by (rule prime_gt_1_nat[OF q(1)])
          have n'0: "n' \<noteq> 0" using n0 n' by auto
          have lt: "nat \<bar>n'\<bar> < m"
          proof -
            have "\<bar>n'\<bar> \<ge> 1" using n'0 by simp
            then have "int q * \<bar>n'\<bar> > 1 * \<bar>n'\<bar>" using q1
              by (intro mult_strict_right_mono) simp_all
            then have "\<bar>n'\<bar> < \<bar>n\<bar>" using n' by (simp add: abs_mult)
            then show ?thesis using hm by arith
          qed
          have "P n'" using less.IH[OF lt] n'0 by blast
          moreover have "P (int q)" by (rule assms(3)[OF q(1)])
          ultimately have "P (int q * n')" using assms(4)[where x = "int q" and y = n'] n'0 q1 by simp
          then show ?thesis using n' by simp
        qed
      qed
    qed
  qed
  show ?thesis using main[where m = "nat \<bar>n\<bar>"] assms(5) by blast
qed

lemma hs_recip_ok_gen_all:
  assumes "hs_generator a" "b \<noteq> 0"
  shows "hs_recip_ok a b"
proof (rule int_factor_induct[where P = "\<lambda>b. hs_recip_ok a b"])
  show "hs_recip_ok a 1" using hs_recip_ok_gen[OF assms(1)] by (simp add: hs_generator_def)
  show "hs_recip_ok a (-1)" using hs_recip_ok_gen[OF assms(1)] by (simp add: hs_generator_def)
  show "\<And>q. prime q \<Longrightarrow> hs_recip_ok a (int q)" using hs_recip_ok_gen[OF assms(1)]
    by (auto simp: hs_generator_def)
  show "\<And>x y. x \<noteq> 0 \<Longrightarrow> y \<noteq> 0 \<Longrightarrow> hs_recip_ok a x \<Longrightarrow> hs_recip_ok a y \<Longrightarrow> hs_recip_ok a (x * y)"
    using hs_recip_ok_mult_right hs_generator_nonzero[OF assms(1)] by blast
  show "b \<noteq> 0" by (rule assms(2))
qed

lemma hs_recip_ok_all:
  assumes "a \<noteq> 0" "b \<noteq> 0"
  shows "hs_recip_ok a b"
proof (rule int_factor_induct[where P = "\<lambda>a. hs_recip_ok a b"])
  show "hs_recip_ok 1 b" by (rule hs_recip_ok_gen_all[OF _ assms(2)]) (simp add: hs_generator_def)
  show "hs_recip_ok (-1) b" by (rule hs_recip_ok_gen_all[OF _ assms(2)]) (simp add: hs_generator_def)
  show "\<And>q. prime q \<Longrightarrow> hs_recip_ok (int q) b"
    by (rule hs_recip_ok_gen_all[OF _ assms(2)]) (auto simp: hs_generator_def)
  show "\<And>x y. x \<noteq> 0 \<Longrightarrow> y \<noteq> 0 \<Longrightarrow> hs_recip_ok x b \<Longrightarrow> hs_recip_ok y b \<Longrightarrow> hs_recip_ok (x * y) b"
  proof -
    fix x y assume xy: "x \<noteq> 0" "y \<noteq> 0" "hs_recip_ok x b" "hs_recip_ok y b"
    have "hs_recip_ok b (x * y)"
      using hs_recip_ok_mult_right[OF hs_recip_ok_sym[OF xy(3)] hs_recip_ok_sym[OF xy(4)] assms(2) xy(1) xy(2)]
      .
    then show "hs_recip_ok (x * y) b" by (rule hs_recip_ok_sym)
  qed
  show "a \<noteq> 0" by (rule assms(1))
qed

theorem hilbert_reciprocity_int:
  assumes "a \<noteq> 0" "b \<noteq> 0" "finite S" "\<forall>p\<in>S. prime p"
    and "\<And>p. prime p \<Longrightarrow> int p dvd 2 * a * b \<Longrightarrow> p \<in> S"
  shows "hilbert_inf (of_int a) (of_int b) * (\<Prod>p\<in>S. hilbert p (of_int a) (of_int b)) = 1"
proof -
  have "hilbert_prod_int S a b = 1"
    using hs_recip_ok_all[OF assms(1,2)] assms(3,4,5) unfolding hs_recip_ok_def by blast
  then show ?thesis by (simp add: hilbert_prod_int_def hilbert_of_int)
qed

subsection \<open>Reciprocity for rational numbers\<close>

lemma hs_sqclass_square:
  assumes "a \<noteq> 0"
  obtains c where "c \<noteq> 0" "a = of_int (hs_sqclass a) * c\<^sup>2"
proof -
  obtain n d where nd: "a = of_int n / of_int d" "n \<noteq> 0" "d \<noteq> 0" "hs_sqclass a = n * d"
    using qparts[OF assms] .
  have d0: "(of_int d :: rat) \<noteq> 0" using nd(3) by simp
  have "a = of_int (n * d) * (1 / of_int d)\<^sup>2" using nd(1) d0
    by (simp add: field_simps power2_eq_square)
  then show thesis using that[where c = "1 / of_int d"] d0 nd(4) by simp
qed

lemma hilbert_sqclass_left:
  assumes "prime p" "a \<noteq> 0" "b \<noteq> 0"
  shows "hilbert p a b = hilbert p (of_int (hs_sqclass a)) b"
proof -
  obtain c where c: "c \<noteq> 0" "a = of_int (hs_sqclass a) * c\<^sup>2"
    using hs_sqclass_square[OF assms(2)] .
  have A: "(of_int (hs_sqclass a) :: rat) \<noteq> 0" using hs_sqclass_ne0[OF assms(2)] by simp
  have "hilbert p (of_int (hs_sqclass a) * c\<^sup>2) b = hilbert p (of_int (hs_sqclass a)) b"
    by (rule hilbert_square_invariant[OF assms(1) A c(1) assms(3)])
  then show ?thesis using c(2) by simp
qed

lemma hilbert_sqclass:
  assumes "prime p" "a \<noteq> 0" "b \<noteq> 0"
  shows "hilbert p a b = hilbert p (of_int (hs_sqclass a)) (of_int (hs_sqclass b))"
proof -
  have A: "(of_int (hs_sqclass a) :: rat) \<noteq> 0" using hs_sqclass_ne0[OF assms(2)] by simp
  have "hilbert p a b = hilbert p (of_int (hs_sqclass a)) b" by (rule hilbert_sqclass_left[OF assms])
  also have "\<dots> = hilbert p b (of_int (hs_sqclass a))" by (rule hilbert_sym)
  also have "\<dots> = hilbert p (of_int (hs_sqclass b)) (of_int (hs_sqclass a))"
    by (rule hilbert_sqclass_left[OF assms(1) assms(3) A])
  also have "\<dots> = hilbert p (of_int (hs_sqclass a)) (of_int (hs_sqclass b))" by (rule hilbert_sym)
  finally show ?thesis .
qed

lemma hilbert_inf_sqclass:
  assumes "a \<noteq> 0" "b \<noteq> 0"
  shows "hilbert_inf a b = hilbert_inf (of_int (hs_sqclass a)) (of_int (hs_sqclass b))"
proof -
  obtain c where c: "c \<noteq> 0" "a = of_int (hs_sqclass a) * c\<^sup>2"
    using hs_sqclass_square[OF assms(1)] .
  obtain d where d: "d \<noteq> 0" "b = of_int (hs_sqclass b) * d\<^sup>2"
    using hs_sqclass_square[OF assms(2)] .
  have "hilbert_inf a b = hilbert_inf (of_int (hs_sqclass a) * c\<^sup>2) b" using c(2) by simp
  also have "\<dots> = hilbert_inf (of_int (hs_sqclass a)) b" by (rule hilbert_inf_square[OF c(1)])
  also have "\<dots> = hilbert_inf b (of_int (hs_sqclass a))" by (rule hilbert_inf_sym)
  also have "\<dots> = hilbert_inf (of_int (hs_sqclass b) * d\<^sup>2) (of_int (hs_sqclass a))" using d(2)
    by simp
  also have "\<dots> = hilbert_inf (of_int (hs_sqclass b)) (of_int (hs_sqclass a))"
    by (rule hilbert_inf_square[OF d(1)])
  also have "\<dots> = hilbert_inf (of_int (hs_sqclass a)) (of_int (hs_sqclass b))" by (rule hilbert_inf_sym)
  finally show ?thesis .
qed

text \<open>The set of primes at which the symbol of $a$ and $b$ can differ from $1$: the primes dividing $2$, the
  numerators or the denominators of $a$ and $b$.\<close>

definition hilbert_primes :: "rat \<Rightarrow> rat \<Rightarrow> nat set" where
  "hilbert_primes a b = {p. prime p \<and> int p dvd 2 * hs_sqclass a * hs_sqclass b}"

lemma finite_hilbert_primes:
  assumes "a \<noteq> 0" "b \<noteq> 0"
  shows "finite (hilbert_primes a b)"
proof -
  let ?m = "2 * hs_sqclass a * hs_sqclass b"
  have m0: "?m \<noteq> 0" using hs_sqclass_ne0[OF assms(1)] hs_sqclass_ne0[OF assms(2)] by simp
  have "hilbert_primes a b \<subseteq> {..nat \<bar>?m\<bar>}"
  proof
    fix p assume p: "p \<in> hilbert_primes a b"
    then have "int p dvd \<bar>?m\<bar>" unfolding hilbert_primes_def by simp
    then have "int p \<le> \<bar>?m\<bar>" using m0 by (intro zdvd_imp_le) simp_all
    then show "p \<in> {..nat \<bar>?m\<bar>}" by (simp add: le_nat_iff)
  qed
  then show ?thesis by (rule finite_subset) simp
qed

lemma hilbert_primes_prime: "p \<in> hilbert_primes a b \<Longrightarrow> prime p"
  unfolding hilbert_primes_def by simp

text \<open>Outside @{term "hilbert_primes a b"} the symbol is $1$.\<close>

lemma hilbert_outside:
  assumes "prime p" "p \<notin> hilbert_primes a b" "a \<noteq> 0" "b \<noteq> 0"
  shows "hilbert p a b = 1"
proof -
  have dv: "\<not> int p dvd 2 * hs_sqclass a * hs_sqclass b" using assms(1,2) unfolding hilbert_primes_def
    by simp
  have p2: "p \<noteq> 2"
  proof
    assume "p = 2"
    then have "int p dvd 2 * hs_sqclass a * hs_sqclass b" by simp
    then show False using dv by simp
  qed
  have na: "\<not> int p dvd hs_sqclass a"
  proof
    assume h: "int p dvd hs_sqclass a"
    have "int p dvd 2 * hs_sqclass a * hs_sqclass b" by (rule dvd_mult2[OF dvd_mult[OF h]])
    then show False using dv by simp
  qed
  have nb: "\<not> int p dvd hs_sqclass b"
  proof
    assume h: "int p dvd hs_sqclass b"
    have "int p dvd 2 * hs_sqclass a * hs_sqclass b" by (rule dvd_mult[OF h])
    then show False using dv by simp
  qed
  have "hilbert_int p (hs_sqclass a) (hs_sqclass b) = 1" by (rule hilbert_int_units[OF assms(1) p2 na nb])
  then show ?thesis by (simp add: hilbert_def)
qed

theorem hilbert_reciprocity_finite:
  assumes "a \<noteq> 0" "b \<noteq> 0" "finite S" "\<forall>p\<in>S. prime p"
    and "\<And>p. prime p \<Longrightarrow> int p dvd 2 * hs_sqclass a * hs_sqclass b \<Longrightarrow> p \<in> S"
  shows "hilbert_inf a b * (\<Prod>p\<in>S. hilbert p a b) = 1"
proof -
  have "(\<Prod>p\<in>S. hilbert p a b) = (\<Prod>p\<in>S. hilbert p (of_int (hs_sqclass a)) (of_int (hs_sqclass b)))"
    using hilbert_sqclass[OF _ assms(1) assms(2)] assms(4) by (intro prod.cong) auto
  moreover have "hilbert_inf a b = hilbert_inf (of_int (hs_sqclass a)) (of_int (hs_sqclass b))"
    by (rule hilbert_inf_sqclass[OF assms(1) assms(2)])
  ultimately show ?thesis
    using hilbert_reciprocity_int[OF hs_sqclass_ne0[OF assms(1)] hs_sqclass_ne0[OF assms(2)] assms(3) assms(4) assms(5)] by simp
qed

theorem hilbert_reciprocity:
  assumes "a \<noteq> 0" "b \<noteq> 0"
  shows "hilbert_inf a b * (\<Prod>p\<in>hilbert_primes a b. hilbert p a b) = 1"
  by (rule hilbert_reciprocity_finite[OF assms finite_hilbert_primes[OF assms]])
     (auto simp: hilbert_primes_def)

end
