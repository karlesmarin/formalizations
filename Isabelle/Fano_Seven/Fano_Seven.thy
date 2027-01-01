(*
Copyright (c) 2027 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)
(* Title: Fano Seven
   Author: Carles Marín
   Copyright: 2027 Carles Marín
   License: Apache 2.0
*)
(* Fano plane in dimension three, with the label convention of the paper. *)
theory Fano_Seven
  imports Main
begin

paragraph \<open>Idea.\<close>
text \<open>A nonzero normal defines one plane. A reading assigns one bit to each
nonzero point. A plane tests the parity of the three bits in its kernel.
I compare the surviving readings with the readings that satisfy all seven tests.\<close>

paragraph \<open>Scope.\<close>
text \<open>The incidence calculation is over the binary field in dimension three.
Each four-element set of distinct normals is counted once. The correspondence
between compatible readings and unary operations is the reduction in the
unary reconstruction theorem of the paper. This theory starts with those equations.\<close>

paragraph \<open>Open.\<close>
text \<open>The counts below keep the point labels. Counting designs up to a change
of basis in arbitrary dimension is a different problem.\<close>

datatype label = A | B | C | D | E | F | G

type_synonym vector3 = "bool \<times> bool \<times> bool"

fun vec :: "label \<Rightarrow> vector3" where
  "vec A = (True, False, False)"
| "vec B = (False, True, False)"
| "vec C = (True, True, False)"
| "vec D = (False, False, True)"
| "vec E = (True, False, True)"
| "vec F = (False, True, True)"
| "vec G = (True, True, True)"

definition points :: "label list" where
  "points = [A,B,C,D,E,F,G]"

definition dot :: "vector3 \<Rightarrow> vector3 \<Rightarrow> bool" where
  "dot u v = (case (u,v) of ((a,b,c),(x,y,z)) \<Rightarrow> (((a \<and> x) \<noteq> (b \<and> y)) \<noteq> (c \<and> z)))"

definition row :: "label \<Rightarrow> label list" where
  "row l = filter (\<lambda>p. \<not> dot (vec l) (vec p)) points"

text \<open>Reason: Every constructor occurs once in the chosen order.\<close>
lemma all_points: "set points = UNIV"
  by (auto simp: points_def; metis label.exhaust)

text \<open>Reason: Labelling by the three bits gives a coordinate system, so distinct labels refer to distinct nonzero functionals.\<close>
lemma coordinates: "bij_betw vec UNIV (UNIV - {(False,False,False)})"
proof -
  have "distinct (map vec points)" by (simp add: points_def)
  then have inj: "inj_on vec UNIV" by (simp add: distinct_map all_points)
  have range: "vec ` UNIV = UNIV - {(False,False,False)}"
    by (subst all_points[symmetric]) (auto simp: points_def; metis (full_types) bool.exhaust)
  show ?thesis using inj range unfolding bij_betw_def by simp
qed

text \<open>Reason: An independently written incidence table catches a changed kernel before the count is used.\<close>
lemma rows_by_number:
  "map row points = [[B,D,F],[A,D,E],[C,D,G],[A,B,C],[B,E,G],[A,F,G],[C,E,F]]"
  by (simp add: row_def points_def dot_def)

type_synonym panel = "bool \<times> bool \<times> bool \<times> bool \<times> bool \<times> bool \<times> bool"

fun light :: "panel \<Rightarrow> label \<Rightarrow> bool" where
  "light (a,b,c,d,e,f,g) A = a"
| "light (a,b,c,d,e,f,g) B = b"
| "light (a,b,c,d,e,f,g) C = c"
| "light (a,b,c,d,e,f,g) D = d"
| "light (a,b,c,d,e,f,g) E = e"
| "light (a,b,c,d,e,f,g) F = f"
| "light (a,b,c,d,e,f,g) G = g"

definition bits :: "bool list" where
  "bits = [False, True]"

definition panels :: "panel list" where
  "panels = [(a,b,c,d,e,f,g). a \<leftarrow> bits, b \<leftarrow> bits, c \<leftarrow> bits,
               d \<leftarrow> bits, e \<leftarrow> bits, f \<leftarrow> bits, g \<leftarrow> bits]"

definition passes :: "panel \<Rightarrow> label \<Rightarrow> bool" where
  "passes t l = (case row l of [p,q,r] \<Rightarrow> ((light t p \<noteq> light t q) = light t r) | _ \<Rightarrow> False)"

definition survivors :: "label list \<Rightarrow> panel list" where
  "survivors ls = filter (\<lambda>t. list_all (passes t) ls) panels"

definition designs :: "label list list" where
  "designs = filter (\<lambda>ls. length ls = 4) (subseqs points)"

definition missing :: "label list \<Rightarrow> label list" where
  "missing ls = filter (\<lambda>p. list_all (\<lambda>l. p \<notin> set (row l)) ls) points"

definition exceptions :: "label \<Rightarrow> label list" where
  "exceptions p = filter (\<lambda>l. p \<notin> set (row l)) points"

definition recovers :: "label list \<Rightarrow> bool" where
  "recovers ls = (survivors ls = survivors points)"

text \<open>Reason: listing the subsets in point order keeps one copy of each
design. Equality of survivors can therefore be tested without quotienting by
permutations of equations or of readings.\<close>


lemma all_designs:
  "set (map set designs) = {L. L \<subseteq> set points \<and> card L = 4}"
proof -
  have unique_rows: "distinct xs" if "xs \<in> set (subseqs points)" for xs
    using that by (rule subseqs_distinctD) (simp add: points_def)
  have size: "card (set xs) = length xs" if "xs \<in> set (subseqs points)" for xs
    using distinct_card[OF unique_rows[OF that]] .
  have "set (map set designs) =
        {L \<in> set ` set (subseqs points). card L = 4}"
    by (auto simp: designs_def size)
  then show ?thesis by (simp add: subseqs_powset Pow_def)
qed

text \<open>Reason: Listing a subset in point order keeps one copy, even though testing the same equations in two orders gives the same answer.\<close>
lemma each_design_once: "distinct (map set designs)"
proof -
  have orig: "distinct (map set (subseqs points))"
    by (rule distinct_set_subseqs) (simp add: points_def)
  have no_dupes: "distinct designs"
    using orig by (simp add: distinct_map designs_def)
  have "inj_on set (set (subseqs points))"
    using orig by (simp only: distinct_map)
  then have "inj_on set (set designs)"
    by (rule inj_on_subset) (auto simp: designs_def)
  with no_dupes show ?thesis by (simp only: distinct_map)
qed

text \<open>Reason: Choosing the seven bits independently produces every possible unary table.\<close>
lemma all_panels: "set panels = UNIV"
proof (rule set_eqI)
  fix t :: panel
  obtain a b c d e f g where "t = (a,b,c,d,e,f,g)" by (cases t) auto
  moreover have "z \<in> set bits" for z by (cases z) (simp_all add: bits_def)
  ultimately show "t \<in> set panels \<longleftrightarrow> t \<in> UNIV"
    by (auto simp add: panels_def image_iff)
qed

definition good :: "label list list" where
  "good = filter recovers designs"

definition bad :: "label list list" where
  "bad = filter (\<lambda>ls. \<not> recovers ls) designs"

text \<open>Reason: Counting the distinct panels lets me interpret every length below as a count of functions.\<close>
lemma count_panels: "length panels = 128 \<and> distinct panels"
proof -
  have n: "length panels = 128" by code_simp
  have "card (set panels) = length panels" by (simp only: n all_panels UNIV_Times_UNIV[symmetric] card_cartesian_product; simp)
  with n show ?thesis by (simp add: card_distinct)
qed

text \<open>Reason: The three free coordinates leave eight possibilities when all seven equations hold.\<close>
lemma full_table: "length (survivors points) = 8"
  by code_simp

text \<open>Reason: Choosing four of the seven rows without repetition gives the comparison class for the two counts.\<close>
lemma number_of_designs: "length designs = 35"
  by code_simp

text \<open>Reason: A design succeeds exactly when it preserves the entire table of eight readings.\<close>
lemma good_count: "length good = 28"
  by code_simp

text \<open>Reason: Among the choices of four kernels, seven admit at least one additional reading.\<close>
lemma bad_count: "length bad = 7"
  by code_simp

text \<open>Reason: The size of a failed table is the same for all seven exceptions. The statement tests each exception separately.\<close>
lemma sixteen: "list_all (\<lambda>ls. length (survivors ls) = 16) bad"
  by code_simp

text \<open>Reason: Exactly three normals annihilate a given nonzero point. Taking the complementary four planes leaves exactly that point untested.\<close>
lemma omitted: "list_all (\<lambda>p. missing (exceptions p) = [p]) points"
  by code_simp

text \<open>Reason: The seven choices obtained by omitting one point each are among the designs that fail to recover the full table.\<close>
lemma exhaustive: "list_all (\<lambda>ls. List.member bad ls) (map exceptions points)"
  by code_simp

text \<open>Reason: The omitted point recovers its own design, so the seven possible omissions give seven different failures. Their number exhausts the list of failures.\<close>
theorem seven:
  "length designs = 35 \<and> length good = 28 \<and> length bad = 7 \<and>
   (\<forall>ls \<in> set bad. length (survivors ls) = 16) \<and>
   bij_betw exceptions UNIV (set bad) \<and>
   (\<forall>p. missing (exceptions p) = [p])"
proof -
  have omitted_one: "missing (exceptions p) = [p]" for p
    using omitted by (simp add: list_all_iff all_points)
  have injective: "inj_on exceptions UNIV"
  proof (rule inj_onI)
    fix x y
    assume "exceptions x = exceptions y"
    then have "[x] = [y]" by (metis omitted_one)
    then show "x = y" by simp
  qed
  have within: "exceptions ` UNIV \<subseteq> set bad"
    using exhaustive by (simp add: list_all_iff List.member_iff all_points image_subset_iff)
  have size: "card (exceptions ` UNIV) = 7"
  proof -
    have "card (UNIV :: label set) = 7"
      by (subst all_points[symmetric]) (simp add: points_def)
    with card_image[OF injective] show ?thesis by simp
  qed
  have complete: "exceptions ` UNIV = set bad"
    by (rule card_seteq[OF finite_set within]) (use size bad_count card_length[of bad] in simp)
  show ?thesis
    using number_of_designs good_count bad_count sixteen omitted_one injective complete
    by (simp add: bij_betw_def list_all_iff)
qed

end
