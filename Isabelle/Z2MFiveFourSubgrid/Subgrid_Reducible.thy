(*  Title:      Subgrid_Reducible.thy
    Author:     Carles Marin
*)

theory Subgrid_Reducible
  imports Complex_Main
begin

text \<open>Sums of squares of real bilinear forms on a grid, and the «subgrid» step of the z_2M(5,4)
certificate. A bilinear form on the grid @{text "R \<times> C"} is given by a coefficient matrix
@{text "M :: nat \<Rightarrow> nat \<Rightarrow> real"}; its value at the vectors @{text x}, @{text y} is
@{text "\<Sum>r\<in>R. \<Sum>c\<in>C. M r c * x r * y c"}. The Blekherman--Plaumann--Sinn--Vinzant value
BSR(a,2) = a + 1 (Theorem 1.1 of their paper) is NOT proved here: it is the explicit hypothesis
@{text "BSR_2 a"} of the theorems.\<close>

section \<open>Definitions\<close>

definition bf :: "nat set \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "bf R C M x y = (\<Sum>r\<in>R. \<Sum>c\<in>C. M r c * x r * y c)"

text \<open>Sum of squares of a list of bilinear forms (all on the grid @{text "R \<times> C"}).\<close>

definition sos :: "nat set \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) list \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "sos R C Ms x y = sum_list (map (\<lambda>M. (bf R C M x y)\<^sup>2) Ms)"

text \<open>A display of forms on the full @{text "m \<times> n"} grid is reducible when its sum of squares equals
the sum of squares of strictly fewer bilinear forms (of the same grid, arbitrary coefficients).\<close>

definition red :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) list \<Rightarrow> bool" where
  "red m n Ms \<longleftrightarrow> (\<exists>Ns. length Ns < length Ms \<and> (\<forall>x y. sos {..<m} {..<n} Ms x y = sos {..<m} {..<n} Ns x y))"

text \<open>The hypothesis BSR(a,2) = a + 1: every sum of squares of (any number of) bilinear forms on a
grid of a rows and 2 columns is a sum of a + 1 squares of bilinear forms on the same grid.\<close>

definition BSR_2 :: "nat \<Rightarrow> bool" where
  "BSR_2 a \<longleftrightarrow> (\<forall>R C Ms. finite R \<longrightarrow> card R = a \<longrightarrow> card C = 2 \<longrightarrow>
     (\<exists>Ns. length Ns = a + 1 \<and> (\<forall>x y. sos R C Ms x y = sos R C Ns x y)))"

definition supp_in :: "nat set \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> bool" where
  "supp_in R C M \<longleftrightarrow> (\<forall>r c. M r c \<noteq> 0 \<longrightarrow> r \<in> R \<and> c \<in> C)"

definition restr :: "nat set \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "restr R C M r c = (if r \<in> R \<and> c \<in> C then M r c else 0)"

section \<open>Elementary facts\<close>

lemma bf_supp:
  assumes fin: "finite R'" "finite C'" and sub: "R \<subseteq> R'" "C \<subseteq> C'" and s: "supp_in R C M"
  shows "bf R' C' M x y = bf R C M x y"
proof -
  have inner: "(\<Sum>c\<in>C'. M r c * x r * y c) = (if r \<in> R then (\<Sum>c\<in>C. M r c * x r * y c) else 0)" for r
  proof (cases "r \<in> R")
    case True
    have "(\<Sum>c\<in>C'. M r c * x r * y c) = (\<Sum>c\<in>C. M r c * x r * y c)"
      using fin sub s True unfolding supp_in_def by (intro sum.mono_neutral_right) auto
    then show ?thesis using True by simp
  next
    case False
    have "(\<Sum>c\<in>C'. M r c * x r * y c) = 0"
      using s False unfolding supp_in_def by (intro sum.neutral) auto
    then show ?thesis using False by simp
  qed
  have "bf R' C' M x y = (\<Sum>r\<in>R'. if r \<in> R then (\<Sum>c\<in>C. M r c * x r * y c) else 0)"
    unfolding bf_def by (simp add: inner)
  also have "\<dots> = (\<Sum>r\<in>R. (\<Sum>c\<in>C. M r c * x r * y c))"
    using fin sub by (subst sum.inter_restrict[symmetric]) (auto simp: Int_absorb1)
  finally show ?thesis unfolding bf_def .
qed

lemma bf_restr: "bf R C (restr R C M) x y = bf R C M x y"
  unfolding bf_def restr_def by (intro sum.cong refl) simp

lemma supp_restr: "supp_in R C (restr R C M)"
  unfolding supp_in_def restr_def by auto

lemma sos_Nil: "sos R C [] x y = 0"
  unfolding sos_def by simp

lemma sos_Cons: "sos R C (M # Ms) x y = (bf R C M x y)\<^sup>2 + sos R C Ms x y"
  unfolding sos_def by simp

lemma sos_append: "sos R C (As @ Bs) x y = sos R C As x y + sos R C Bs x y"
  unfolding sos_def by simp

lemma sos_filter_split:
  "sos R C Ms x y = sos R C (filter P Ms) x y + sos R C (filter (\<lambda>M. \<not> P M) Ms) x y"
proof (induction Ms)
  case Nil
  show ?case by (simp add: sos_Nil)
next
  case (Cons M Ms)
  show ?case by (cases "P M") (simp_all add: sos_Cons Cons.IH)
qed

lemma sos_cong_supp:
  assumes fin: "finite R'" "finite C'" and sub: "R \<subseteq> R'" "C \<subseteq> C'" and s: "\<forall>M\<in>set Ms. supp_in R C M"
  shows "sos R' C' Ms x y = sos R C Ms x y"
using s
proof (induction Ms)
  case Nil
  show ?case by (simp add: sos_Nil)
next
  case (Cons M Ms)
  then show ?case using bf_supp[OF fin sub, of M x y] by (simp add: sos_Cons)
qed

definition tr :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "tr M r c = M c r"

lemma bf_tr: "bf C R (tr M) y x = bf R C M x y"
  unfolding bf_def tr_def by (subst sum.swap) (simp add: ac_simps)

lemma sos_tr: "sos C R (map tr Ms) y x = sos R C Ms x y"
  unfolding sos_def by (simp add: comp_def bf_tr)

lemma supp_tr: "supp_in C R (tr M) \<longleftrightarrow> supp_in R C M"
  unfolding supp_in_def tr_def by auto

lemma length_filter_split: "length (filter P Ms) + length (filter (\<lambda>M. \<not> P M) Ms) = length Ms"
  by (rule sum_length_filter_compl)

section \<open>The subgrid step, for matrices\<close>

theorem subgrid_matrix:
  assumes B: "BSR_2 a" and R: "R \<subseteq> {..<m}" and C: "C \<subseteq> {..<n}"
    and cC: "card C = 2" and cR: "card R = a"
    and big: "a + 1 < length (filter (supp_in R C) Ms)"
  shows "red m n Ms"
proof -
  have finR: "finite R" using R finite_subset by blast
  have finC: "finite C" using C finite_subset by blast
  let ?I = "filter (supp_in R C) Ms"
  let ?O = "filter (\<lambda>M. \<not> supp_in R C M) Ms"
  obtain Ns' where lN: "length Ns' = a + 1" and eN: "\<And>x y. sos R C ?I x y = sos R C Ns' x y"
    using B finR cR cC unfolding BSR_2_def by blast
  let ?Ns'' = "map (restr R C) Ns'"
  let ?Ns = "?Ns'' @ ?O"
  have sI: "\<forall>M\<in>set ?I. supp_in R C M" by simp
  have sN: "\<forall>M\<in>set ?Ns''. supp_in R C M" using supp_restr by auto
  have eqN: "sos R C ?Ns'' x y = sos R C Ns' x y" for x y
    unfolding sos_def by (simp add: comp_def bf_restr)
  have fin: "finite {..<m}" "finite {..<n}" by simp_all
  have len: "length ?Ns < length Ms"
    using lN big length_filter_split[of "supp_in R C" Ms] by simp
  have "sos {..<m} {..<n} Ms x y = sos {..<m} {..<n} ?Ns x y" for x y
  proof -
    have "sos {..<m} {..<n} ?I x y = sos {..<m} {..<n} ?Ns'' x y"
      using sos_cong_supp[OF fin R C sI] sos_cong_supp[OF fin R C sN] eN eqN by simp
    then show ?thesis
      using sos_filter_split[where R = "{..<m}" and C = "{..<n}" and Ms = Ms and P = "supp_in R C"] by (simp add: sos_append)
  qed
  then show ?thesis unfolding red_def using len by blast
qed

theorem subgrid_matrix_tr:
  assumes B: "BSR_2 a" and R: "R \<subseteq> {..<m}" and C: "C \<subseteq> {..<n}"
    and cR: "card R = 2" and cC: "card C = a"
    and big: "a + 1 < length (filter (supp_in R C) Ms)"
  shows "red m n Ms"
proof -
  have big': "a + 1 < length (filter (supp_in C R) (map tr Ms))"
    using big by (simp add: filter_map comp_def supp_tr)
  have "red n m (map tr Ms)"
    by (rule subgrid_matrix[OF B C R cR cC big'])
  then obtain Ns where lNs: "length Ns < length Ms" and eNs: "\<And>y x. sos {..<n} {..<m} (map tr Ms) y x = sos {..<n} {..<m} Ns y x"
    unfolding red_def by auto
  then show ?thesis
    unfolding red_def
  proof (intro exI[of _ "map tr Ns"] conjI allI)
    show "length (map tr Ns) < length Ms" using lNs by simp
  next
    fix x y
    have "sos {..<m} {..<n} Ms x y = sos {..<n} {..<m} (map tr Ms) y x" by (rule sos_tr[symmetric])
    also have "\<dots> = sos {..<n} {..<m} Ns y x" using eNs by blast
    also have "\<dots> = sos {..<m} {..<n} (map tr Ns) x y" by (rule sos_tr[symmetric])
    finally show "sos {..<m} {..<n} Ms x y = sos {..<m} {..<n} (map tr Ns) x y" .
  qed
qed

section \<open>Cell lists\<close>

text \<open>A form of a display is a list of cells; cell @{text k} of an @{text "m \<times> n"} grid is row
@{text "k div n"}, column @{text "k mod n"}, and the form is the sum of the products
@{text "x (k div n) * y (k mod n)"} over its cells.\<close>

definition cellmat :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "cellmat n cs r c = (if c < n \<and> r * n + c \<in> set cs then 1 else 0)"

definition cell_inside :: "nat \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat list \<Rightarrow> bool" where
  "cell_inside n R C cs \<longleftrightarrow> (\<forall>k\<in>set cs. k div n \<in> R \<and> k mod n \<in> C)"

lemma cell_supp:
  assumes n: "0 < n"
  shows "supp_in R C (cellmat n cs) \<longleftrightarrow> cell_inside n R C cs"
proof
  assume s: "supp_in R C (cellmat n cs)"
  show "cell_inside n R C cs" unfolding cell_inside_def
  proof
    fix k assume k: "k \<in> set cs"
    have "cellmat n cs (k div n) (k mod n) \<noteq> 0"
      using k n unfolding cellmat_def by simp
    then show "k div n \<in> R \<and> k mod n \<in> C" using s unfolding supp_in_def by blast
  qed
next
  assume s: "cell_inside n R C cs"
  show "supp_in R C (cellmat n cs)" unfolding supp_in_def
  proof (intro allI impI)
    fix r c assume ne: "cellmat n cs r c \<noteq> 0"
    then have c: "c < n" and k: "r * n + c \<in> set cs" unfolding cellmat_def by (auto split: if_splits)
    have d: "(r * n + c) div n = r" and m: "(r * n + c) mod n = c"
      using c by (simp_all add: add.commute)
    show "r \<in> R \<and> c \<in> C" using s k d m unfolding cell_inside_def by metis
  qed
qed

theorem subgrid_reducible:
  assumes B: "BSR_2 a" and n: "0 < n" and R: "R \<subseteq> {..<m}" and C: "C \<subseteq> {..<n}"
    and shape: "(card C = 2 \<and> card R = a) \<or> (card R = 2 \<and> card C = a)"
    and big: "a + 1 < length (filter (cell_inside n R C) css)"
  shows "red m n (map (cellmat n) css)"
proof -
  have big': "a + 1 < length (filter (supp_in R C) (map (cellmat n) css))"
    using big by (simp add: filter_map comp_def cell_supp[OF n])
  from shape show ?thesis
  proof
    assume "card C = 2 \<and> card R = a"
    then show ?thesis using subgrid_matrix[OF B R C _ _ big'] by blast
  next
    assume "card R = 2 \<and> card C = a"
    then show ?thesis using subgrid_matrix_tr[OF B R C _ _ big'] by blast
  qed
qed

end
