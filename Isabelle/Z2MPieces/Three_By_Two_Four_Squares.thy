(*  Title:      Three_By_Two_Four_Squares.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    A sum of five squares of bilinear forms (3 x 2) is a sum of four squares, via a root of 4t^6 - 4t^2 + 1.
*)

theory Three_By_Two_Four_Squares
  imports "HOL-Analysis.Analysis"
begin

lemma root_exists: "\<exists>t :: real. 1/2 < t \<and> t < 3/5 \<and> 4*t^6 - 4*t^2 + 1 = 0"
proof -
  let ?g = "\<lambda>t :: real. 4*t^6 - 4*t^2 + 1"
  have g35: "?g (3/5) \<le> 0" by (simp add: power_divide)
  have g12: "0 \<le> ?g (1/2)" by (simp add: power_divide)
  have ab: "(1/2 :: real) \<le> 3/5" by simp
  have cont: "continuous_on {1/2 .. 3/5} ?g" by (intro continuous_intros)
  have "\<exists>t. 1/2 \<le> t \<and> t \<le> 3/5 \<and> ?g t = 0"
    using IVT2'[where f = ?g and a = "1/2" and b = "3/5" and y = 0, OF g35 g12 ab cont] .
  then obtain t where t: "1/2 \<le> t" "t \<le> 3/5" "?g t = 0" by blast
  have ne1: "t \<noteq> 1/2"
  proof
    assume h: "t = 1/2"
    have "4*t^6 - 4*t^2 + 1 = (1/16 :: real)" unfolding h by (simp add: power_divide)
    with t(3) show False by simp
  qed
  have ne2: "t \<noteq> 3/5"
  proof
    assume h: "t = 3/5"
    have "4*t^6 - 4*t^2 + 1 = (-3959/15625 :: real)" unfolding h by (simp add: power_divide)
    with t(3) show False by simp
  qed
  have l1: "1/2 < t" by (rule le_neq_trans[OF t(1) ne1[symmetric]])
  have l2: "t < 3/5" by (rule le_neq_trans[OF t(2) ne2])
  have l3: "4*t^6 - 4*t^2 + 1 = 0" using t(3) by simp
  show ?thesis by (rule exI[of _ t], intro conjI l1 l2 l3)
qed

lemma five_squares_to_four:
  fixes t x0 x1 x2 y0 y1 :: real
  assumes g: "4*t^6 - 4*t^2 + 1 = 0"
  defines "p \<equiv> 2*t^3 - 2*t" and "q \<equiv> 2*t^2 - 2*t^4" and "s \<equiv> 4*t^5 - 2*t^3 - 2*t"
  shows "(x1*y0)^2 + (x1*y1)^2 + (x2*y1)^2 + (x0*y0 + x2*y0)^2 + (x0*y1 + x2*y0)^2
    = (x0*y1 - p*x1*y0 + (1 - q)*x2*y0)^2 + (x1*y1 + p*x0*y0 - t*x2*y0)^2
      + (x2*y1 + q*x0*y0 + t*x1*y0)^2 + (- t*x0*y0 + q*x1*y0 + s*x2*y0)^2"
proof -
  let ?Q = "(4*t^3*x1*x2*y0^2 + t^2*(3*x2^2*y0^2 - x0^2*y0^2 - x1^2*y0^2)
            + (x0^2*y0^2 + 2*x0*x2*y0^2 + x1^2*y0^2 + x2^2*y0^2))
            - (4*t^4*x2^2*y0^2 + 4*t*x1*x2*y0^2)"
  have "(x1*y0)^2 + (x1*y1)^2 + (x2*y1)^2 + (x0*y0 + x2*y0)^2 + (x0*y1 + x2*y0)^2
    - ((x0*y1 - p*x1*y0 + (1 - q)*x2*y0)^2 + (x1*y1 + p*x0*y0 - t*x2*y0)^2
      + (x2*y1 + q*x0*y0 + t*x1*y0)^2 + (- t*x0*y0 + q*x1*y0 + s*x2*y0)^2)
    = (4*t^6 - 4*t^2 + 1) * ?Q"
    unfolding p_def q_def s_def by (simp add: power2_eq_square algebra_simps power_numeral_reduce)
  then show ?thesis using g by simp
qed

definition bilinear3x2 :: "(real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> bool"
  where "bilinear3x2 f \<longleftrightarrow> (\<exists>c1 c2 c3 c4 c5 c6. \<forall>x0 x1 x2 y0 y1. f x0 x1 x2 y0 y1
          = c1*(x0*y0) + c2*(x0*y1) + c3*(x1*y0) + c4*(x1*y1) + c5*(x2*y0) + c6*(x2*y1))"

corollary five_squares_is_four_squares:
  "\<exists>f1 f2 f3 f4. bilinear3x2 f1 \<and> bilinear3x2 f2 \<and> bilinear3x2 f3 \<and> bilinear3x2 f4
     \<and> (\<forall>x0 x1 x2 y0 y1. (x1*y0)^2 + (x1*y1)^2 + (x2*y1)^2 + (x0*y0 + x2*y0)^2 + (x0*y1 + x2*y0)^2
       = (f1 x0 x1 x2 y0 y1)^2 + (f2 x0 x1 x2 y0 y1)^2 + (f3 x0 x1 x2 y0 y1)^2 + (f4 x0 x1 x2 y0 y1)^2)"
proof -
  obtain t :: real where g: "4*t^6 - 4*t^2 + 1 = 0" using root_exists by blast
  define p where "p = 2*t^3 - 2*t"
  define q where "q = 2*t^2 - 2*t^4"
  define s where "s = 4*t^5 - 2*t^3 - 2*t"
  have b1: "bilinear3x2 (\<lambda>x0 x1 x2 y0 y1. x0*y1 - p*x1*y0 + (1 - q)*x2*y0)"
    unfolding bilinear3x2_def
    by (intro exI[of _ 0] exI[of _ 1] exI[of _ "-p"] exI[of _ "1 - q"]) (simp add: algebra_simps)
  have b2: "bilinear3x2 (\<lambda>x0 x1 x2 y0 y1. x1*y1 + p*x0*y0 - t*x2*y0)"
    unfolding bilinear3x2_def
    by (intro exI[of _ p] exI[of _ 0] exI[of _ 1] exI[of _ "-t"]) (simp add: algebra_simps)
  have b3: "bilinear3x2 (\<lambda>x0 x1 x2 y0 y1. x2*y1 + q*x0*y0 + t*x1*y0)"
    unfolding bilinear3x2_def
    by (intro exI[of _ q] exI[of _ 0] exI[of _ t] exI[of _ 1]) (simp add: algebra_simps)
  have b4: "bilinear3x2 (\<lambda>x0 x1 x2 y0 y1. - t*x0*y0 + q*x1*y0 + s*x2*y0)"
    unfolding bilinear3x2_def
    by (intro exI[of _ "-t"] exI[of _ 0] exI[of _ q] exI[of _ s]) (simp add: algebra_simps)
  show ?thesis
    apply (rule exI[of _ "\<lambda>x0 x1 x2 y0 y1. x0*y1 - p*x1*y0 + (1 - q)*x2*y0"])
    apply (rule exI[of _ "\<lambda>x0 x1 x2 y0 y1. x1*y1 + p*x0*y0 - t*x2*y0"])
    apply (rule exI[of _ "\<lambda>x0 x1 x2 y0 y1. x2*y1 + q*x0*y0 + t*x1*y0"])
    apply (rule exI[of _ "\<lambda>x0 x1 x2 y0 y1. - t*x0*y0 + q*x1*y0 + s*x2*y0"])
    using b1 b2 b3 b4 five_squares_to_four[OF g]
    unfolding p_def q_def s_def by simp
qed

lemma quartic_positive:
  fixes r :: real
  shows "2*r^4 + 2*r^3 - 4*r^2 - 2*r + 3 = 2*(r^2 + r/2 - 7/6)^2 + (r + 1)^2/6 + 1/9"
    and "0 < 2*r^4 + 2*r^3 - 4*r^2 - 2*r + 3"
proof -
  have eq: "2*r^4 + 2*r^3 - 4*r^2 - 2*r + 3 = 2*(r^2 + r/2 - 7/6)^2 + (r + 1)^2/6 + 1/9"
    by (simp add: power2_eq_square power3_eq_cube power4_eq_xxxx field_simps)
  show "2*r^4 + 2*r^3 - 4*r^2 - 2*r + 3 = 2*(r^2 + r/2 - 7/6)^2 + (r + 1)^2/6 + 1/9" by (rule eq)
  have a: "0 \<le> 2*(r^2 + r/2 - 7/6)^2" by simp
  have b: "0 \<le> (r + 1)^2/6" by simp
  show "0 < 2*r^4 + 2*r^3 - 4*r^2 - 2*r + 3" using eq a b by linarith
qed

lemma cubic_no_rational_root:
  fixes z :: rat
  shows "4*z^3 - 4*z + 1 \<noteq> 0"
proof
  assume h: "4*z^3 - 4*z + 1 = 0"
  obtain n d where z: "z = Fract n d" and d: "d > 0" and cop: "coprime n d"
    using Rat_cases[of z] by blast
  have hz: "4*n^3 - 4*n*d^2 + d^3 = 0"
  proof -
    have "(of_int d :: rat) \<noteq> 0" using d by simp
    then have "(4*((of_int n)^3) - 4*(of_int n)*((of_int d)^2) + ((of_int d)^3) :: rat) = 0"
      using h z by (simp add: Fract_of_int_quotient field_simps power2_eq_square power3_eq_cube)
    then have "of_int (4*n^3 - 4*n*d^2 + d^3) = (0 :: rat)" by simp
    then show ?thesis by (simp only: of_int_eq_0_iff)
  qed
  have "d dvd 4*n^3"
  proof -
    have "4*n^3 = d*(4*n*d - d^2)" using hz by (simp add: algebra_simps power2_eq_square power3_eq_cube)
    then show ?thesis by simp
  qed
  moreover have "coprime d (n^3)" using cop by (simp add: coprime_commute)
  ultimately have d4: "d dvd 4" using coprime_dvd_mult_left_iff by blast
  have "n dvd d^3"
  proof -
    have "d^3 = n*(4*d^2 - 4*n^2)" using hz by (simp add: algebra_simps power2_eq_square power3_eq_cube)
    then show ?thesis by simp
  qed
  moreover have "coprime n (d^3)" using cop by simp
  ultimately have "n dvd 1" using coprime_dvd_mult_right_iff[of n "d^3" 1] by simp
  then have n: "n = 1 \<or> n = -1" by (simp add: zdvd1_eq abs_if split: if_splits)
  have "d \<le> 4" using zdvd_imp_le[OF d4] by simp
  then have "d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4" using d by linarith
  with n hz d4 show False by auto
qed

end
