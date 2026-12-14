(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Classifies the maxima of a real profile on x >= 1 by the sign changes of
   its derivative. Separates the monotone case from the two-peak case. *)
theory GHU_Profile
  imports GHU_Peaks
begin

text \<open>Reusable sign arguments. The real derivative of the profile is
  n divided by a strictly positive function on the half-line.\<close>

locale ghu_profile =
  fixes f n h :: "real \<Rightarrow> real"
  assumes regular: "\<And>x. 1 \<le> x \<Longrightarrow> (f has_real_derivative n x / h x) (at x)"
      and positive: "\<And>x. 1 \<le> x \<Longrightarrow> 0 < h x"
      and cts: "\<And>x y. continuous_on {x..y} n"
begin

lemma rising:
  assumes a: "1 \<le> x" and b: "x < y" and nz: "\<And>z. x < z \<Longrightarrow> z < y \<Longrightarrow> 0 < n z"
  shows "f x < f y"
proof -
  have deriv: "(f has_real_derivative n z / h z) (at z)" if "x \<le> z" "z \<le> y" for z
    by (rule regular) (use a that in linarith)
  obtain z where z: "x < z" "z < y" "f y - f x = (y-x)*(n z/h z)"
    using MVT2[OF b, where f=f and f'="\<lambda>z. n z / h z"] deriv by blast
  have "0 < (y-x)*(n z/h z)"
    by (intro mult_pos_pos divide_pos_pos nz positive) (use a b z in linarith)+
  then show ?thesis using z(3) by linarith
qed

lemma falling:
  assumes a: "1 \<le> x" and b: "x < y" and nz: "\<And>z. x < z \<Longrightarrow> z < y \<Longrightarrow> n z < 0"
  shows "f y < f x"
proof -
  have deriv: "(f has_real_derivative n z / h z) (at z)" if "x \<le> z" "z \<le> y" for z
    by (rule regular) (use a that in linarith)
  obtain z where z: "x < z" "z < y" "f y - f x = (y-x)*(n z/h z)"
    using MVT2[OF b, where f=f and f'="\<lambda>z. n z / h z"] deriv by blast
  have "(y-x)*(n z/h z) < 0"
    by (intro mult_pos_neg divide_neg_pos nz positive) (use a b z in linarith)+
  then show ?thesis using z(3) by linarith
qed

lemma down_root:
  assumes a: "x < y" "0 < n x" "n y < 0"
  obtains z where "x < z" "z < y" "n z = 0"
proof -
  obtain z where z: "x \<le> z" "z \<le> y" "n z = 0"
    using IVT2'[OF less_imp_le[OF a(3)] less_imp_le[OF a(2)] less_imp_le[OF a(1)] cts] by blast
  have "x \<noteq> z" "z \<noteq> y" using a z by auto
  then show thesis by (intro that[OF _ _ z(3)]; use z in linarith)
qed

lemma up_root:
  assumes a: "x < y" "n x < 0" "0 < n y"
  obtains z where "x < z" "z < y" "n z = 0"
proof -
  obtain z where z: "x \<le> z" "z \<le> y" "n z = 0"
    using IVT'[OF less_imp_le[OF a(2)] less_imp_le[OF a(3)] less_imp_le[OF a(1)] cts] by blast
  have "x \<noteq> z" "z \<noteq> y" using a z by auto
  then show thesis by (intro that[OF _ _ z(3)]; use z in linarith)
qed

lemma main_peak:
  assumes a: "1 < t" and b: "n t < 0"
    and dec: "\<And>x y. 1 \<le> x \<Longrightarrow> x < y \<Longrightarrow> y \<le> t \<Longrightarrow> n y < n x"
    and bound: "\<And>x. t < x \<Longrightarrow> f x < f t"
  obtains p where "1 \<le> p" "p < t" "first_peak n p" "summit f 1 p"
    "\<And>x. 1 < x \<Longrightarrow> x < p \<Longrightarrow> 0 < n x"
    "\<And>x. p < x \<Longrightarrow> x \<le> t \<Longrightarrow> n x < 0"
proof -
  obtain p where p: "1 \<le> p" "p < t" "first_peak n p"
      "\<And>x. 1 < x \<Longrightarrow> x < p \<Longrightarrow> 0 < n x"
      "\<And>x. p < x \<Longrightarrow> x \<le> t \<Longrightarrow> n x < 0"
  proof (cases "0 < n 1")
    case True
    obtain p where z: "1 < p" "p < t" "n p = 0" by (rule down_root[OF a True b])
    have before: "0 < n x" if "1 < x" "x < p" for x
      using dec[of x p] z that by linarith
    have after: "n x < 0" if "p < x" "x \<le> t" for x
      using dec[of p x] z that by linarith
    have "first_peak n p" unfolding first_peak_def using True z before by blast
    then show thesis by (rule that[OF less_imp_le[OF z(1)] z(2) _ before after])
  next
    case False
    have after: "n x < 0" if "1 < x" "x \<le> t" for x
      using dec[of 1 x] that False by linarith
    have "first_peak n 1" unfolding first_peak_def using False by auto
    then show thesis by (rule that[OF order.refl a _ _ after]) linarith
  qed
  have high: "f x < f p" if "1 \<le> x" "x \<noteq> p" for x
  proof (cases "x < p")
    case True
    show ?thesis by (rule rising[OF that(1) True]) (use p(4) that in \<open>intro p(4); linarith\<close>)
  next
    case False
    have lower: "f y < f p" if "p < y" "y \<le> t" for y
      by (rule falling[OF p(1) that(1)]) (use that in \<open>intro p(5); linarith\<close>)
    show ?thesis
    proof (cases "x \<le> t")
      case True
      show ?thesis by (rule lower[OF _ True]) (use False that in linarith)
    next
      case False
      show ?thesis using lower[OF p(2) order.refl] bound[of x] False by linarith
    qed
  qed
  have "summit f 1 p" unfolding summit_def using p(1) high by blast
  then show thesis by (rule that[OF p(1-3) _ p(4-5)])
qed

lemma no_peak_before:
  assumes pk: "peak f 1 x" and xb: "x < b" and s: "\<And>z. x < z \<Longrightarrow> z < b \<Longrightarrow> 0 < n z"
  shows False
proof (rule peak_excludes_rise[OF pk xb])
  fix y assume y: "x < y" "y < b"
  have "1 \<le> x" using pk unfolding peak_def by blast
  then show "f x < f y" by (rule rising[OF _ y(1)]) (use y in \<open>intro s; linarith\<close>)
qed

lemma no_peak_after:
  assumes pk: "peak f 1 x" and la: "1 \<le> a" and ax: "a < x"
    and s: "\<And>z. a < z \<Longrightarrow> z < x \<Longrightarrow> n z < 0"
  shows False
proof (rule peak_excludes_fall[OF pk la ax])
  fix y assume y: "a < y" "y < x"
  have "1 \<le> y" using y la by linarith
  then show "f x < f y" by (rule falling[OF _ y(2)]) (use y in \<open>intro s; linarith\<close>)
qed

lemma one_peak:
  assumes ss: "summit f 1 p" and pu: "p < u"
    and before: "\<And>z. 1 < z \<Longrightarrow> z < p \<Longrightarrow> 0 < n z"
    and middle: "\<And>z. p < z \<Longrightarrow> z < u \<Longrightarrow> n z < 0"
    and tail: "\<And>z. u < z \<Longrightarrow> n z < 0"
  shows "peak_set f 1 p False"
proof -
  have p: "1 \<le> p" using ss unfolding summit_def by blast
  have only: "x = p" if pk: "peak f 1 x" for x
  proof (rule ccontr)
    assume neq: "x \<noteq> p"
    have lx: "1 \<le> x" using pk unfolding peak_def by blast
    show False
    proof (cases "x < p")
      case True
      show False by (rule no_peak_before[OF pk True]) (use lx in \<open>intro before; linarith\<close>)
    next
      case False
      have px: "p < x" using False neq by linarith
      show False
      proof (cases "x \<le> u")
        case True
        show False by (rule no_peak_after[OF pk p px]) (use True in \<open>intro middle; linarith\<close>)
      next
        case False
        have u: "1 \<le> u" "u < x" using p pu False by linarith+
        show False by (rule no_peak_after[OF pk u]) (rule tail)
      qed
    qed
  qed
  show ?thesis unfolding peak_set_def
  proof (simp only: if_False, intro allI iffI)
    fix x
    show "peak f 1 x \<Longrightarrow> x = p" by (rule only)
    show "x = p \<Longrightarrow> peak f 1 x" using summit_peak[OF ss] by simp
  qed
qed

lemma two_peaks:
  assumes ss: "summit f 1 p" and pw: "p < w" and wq: "w < q"
    and before: "\<And>z. 1 < z \<Longrightarrow> z < p \<Longrightarrow> 0 < n z"
    and middle: "\<And>z. p < z \<Longrightarrow> z < w \<Longrightarrow> n z < 0"
    and climb: "\<And>z. w < z \<Longrightarrow> z < q \<Longrightarrow> 0 < n z"
    and tail: "\<And>z. q < z \<Longrightarrow> n z < 0"
  shows "peak_set f 1 p True"
proof -
  have p: "1 \<le> p" using ss unfolding summit_def by blast
  have w: "1 \<le> w" and q: "1 \<le> q" using p pw wq by linarith+
  have second: "peak f 1 q"
  proof (rule peak_between[OF w wq, where b="q+1"])
    show "q < q+1" by simp
  next
    fix y assume y: "w < y" "y < q"
    have "1 \<le> y" using w y by linarith
    then show "f y < f q" by (rule rising[OF _ y(2)]) (use y in \<open>intro climb; linarith\<close>)
  next
    fix y assume y: "q < y" "y < q+1"
    show "f y < f q" by (rule falling[OF q y(1)]) (rule tail)
  qed
  have "x = p \<or> x = q" if pk: "peak f 1 x" for x
  proof (rule ccontr)
    assume neq: "\<not> (x = p \<or> x = q)"
    have lx: "1 \<le> x" using pk unfolding peak_def by blast
    show False
    proof (cases "x < p")
      case True
      show False by (rule no_peak_before[OF pk True]) (use lx in \<open>intro before; linarith\<close>)
    next
      case False
      have px: "p < x" using False neq by linarith
      show False
      proof (cases "x \<le> w")
        case True
        show False by (rule no_peak_after[OF pk p px]) (use True in \<open>intro middle; linarith\<close>)
      next
        case False
        show False
        proof (cases "x < q")
          case True
          show False by (rule no_peak_before[OF pk True]) (use False in \<open>intro climb; linarith\<close>)
        next
          case False
          have "q < x" using False neq by linarith
          then show False by (rule no_peak_after[OF pk q]) (rule tail)
        qed
      qed
    qed
  qed
  moreover have "p < q" using pw wq by linarith
  ultimately have peaks: "p < q \<and> (\<forall>x. peak f 1 x \<longleftrightarrow> x = p \<or> x = q)"
    using summit_peak[OF ss] second by blast
  show ?thesis unfolding peak_set_def by (simp only: if_True; rule exI[of _ q]; rule peaks)
qed

end

end
