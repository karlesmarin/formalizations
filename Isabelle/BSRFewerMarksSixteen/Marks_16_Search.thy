(*  Title:      Marks_16_Search.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   The finite part of the classification of the 16-cell rectangle-free tables of the 6 by 6 grid:
   the five rows other than the largest one, once the largest one has been moved to an initial segment.
*)

section \<open>A finite check on rows of the 6 by 6 grid\<close>

theory Marks_16_Search
  imports Marks_16_Data
begin

paragraph \<open>Idea.\<close>

text \<open>Rows of a table are subsets of the six columns. After a permutation of the columns the largest row
  is \<open>{0, ..., k-1}\<close> with \<open>k\<close> equal to 3 or 4, and the other five rows are small subsets that meet each other
  and the first row in at most one column. Their sizes add up to \<open>16 - k\<close>. A search through the ascending
  choices of five candidate rows, pruned at each step, finds no choice for \<open>k = 4\<close> and exactly the 18 choices
  listed in \<open>Marks_16_Data\<close> for \<open>k = 3\<close>, each with a permutation of the columns that takes the reference table
  onto it. The search is a function inside the logic and is evaluated by the kernel with \<open>code_simp\<close>;
  nothing is trusted from the generator except the shape of the witnesses.\<close>

paragraph \<open>Scope.\<close>

text \<open>This theory only holds the finite check and the lemmas that read it. It does not mention tables of
  cells and it does not give \<open>z\<^sub>2M(6,6) \<le> 25\<close>.\<close>

paragraph \<open>Open.\<close>

text \<open>Is there a proof of the case \<open>k = 3\<close> that does not enumerate, for instance through the six points of
  \<open>K\<^sub>4\<close> that the four triples determine?\<close>

subsection \<open>Definitions\<close>

text \<open>Rows are lists without repeats. \<open>cap ys zs\<close> counts the columns that two rows share.\<close>

definition cands :: "nat list list" where
  "cands = filter (\<lambda>ys. 1 \<le> length ys \<and> length ys \<le> 4) (subseqs [0..<6])"

definition cap :: "nat list \<Rightarrow> nat list \<Rightarrow> nat" where
  "cap ys zs = length (filter (\<lambda>x. x \<in> set zs) ys)"

definition ref_lists :: "nat list list" where
  "ref_lists = [[0, 1, 2], [0, 3, 4], [0, 5], [1, 3, 5], [1, 4], [2, 4, 5]]"

text \<open>The pruning test for the next row \<open>A\<close>, when the rows \<open>rs\<close> have been chosen besides the first row \<open>F\<close>
  of size \<open>k\<close>: the row is not larger than \<open>k\<close>, it meets the others in at most one column, and the five sizes
  can still add up to 16.\<close>

definition stage :: "nat \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list \<Rightarrow> bool" where
  "stage k F rs A =
    (if length A \<le> k then
      (if cap A F \<le> 1 then
        (if list_all (\<lambda>B. cap A B \<le> 1) rs then
          (let s = k + sum_list (map length rs) + length A; r = length rs + 1
           in s + (5 - r) \<le> 16 \<and> 16 \<le> s + (5 - r) * k)
         else False)
       else False)
     else False)"

text \<open>\<open>good ks F rows\<close>: \<open>ks\<close> is a permutation of the six columns taking every row of the reference table
  onto one of the six rows \<open>F # rows\<close>.\<close>

definition good :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "good ks F rows =
    (length ks = 6 \<and> distinct ks \<and> list_all (\<lambda>x. x < 6) ks \<and>
     list_all (\<lambda>r. let I = map (\<lambda>j. ks ! j) r in
        list_ex (\<lambda>X. list_all (\<lambda>x. x \<in> set X) I \<and> list_all (\<lambda>x. x \<in> set I) X) (F # rows))
       ref_lists)"

definition leaf :: "nat \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "leaf k l rows =
    (if k + sum_list (map length rows) = 16
     then k = 3 \<and> list_ex (\<lambda>w. fst w = l \<and> good (snd w) [0..<3] rows) witnesses
     else True)"

definition lev5 :: "nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "lev5 cs k a b c d =
    list_all (\<lambda>e. if stage k [0..<k] [cs ! a, cs ! b, cs ! c, cs ! d] (cs ! e)
                  then leaf k [a, b, c, d, e] [cs ! a, cs ! b, cs ! c, cs ! d, cs ! e] else True)
      [d + 1..<length cs]"

definition lev4 :: "nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "lev4 cs k a b c =
    list_all (\<lambda>d. if stage k [0..<k] [cs ! a, cs ! b, cs ! c] (cs ! d) then lev5 cs k a b c d else True)
      [c + 1..<length cs]"

definition lev3 :: "nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "lev3 cs k a b =
    list_all (\<lambda>c. if stage k [0..<k] [cs ! a, cs ! b] (cs ! c) then lev4 cs k a b c else True)
      [b + 1..<length cs]"

definition lev2 :: "nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "lev2 cs k a =
    list_all (\<lambda>b. if stage k [0..<k] [cs ! a] (cs ! b) then lev3 cs k a b else True) [a + 1..<length cs]"

definition chk :: "nat list list \<Rightarrow> nat \<Rightarrow> bool" where
  "chk cs k =
    list_all (\<lambda>a. if stage k [0..<k] [] (cs ! a) then lev2 cs k a else True) [0..<length cs]"

subsection \<open>The finite checks\<close>

text \<open>Every ascending choice of five candidate rows that passes the tests has its witness for \<open>k = 3\<close>, and
  none passes for \<open>k = 4\<close> (the leaf then reads \<open>4 = 3\<close>). Reason: this is the exhaustive search;
  the kernel evaluates the functions above on the explicit list of the 56 candidate rows.\<close>

lemma chk_3: "chk cands 3"
  by code_simp

lemma chk_4: "chk cands 4"
  by code_simp

text \<open>The reference rows meet in at most one column and have at least two cells. Reason: this is what makes
  the six images of the reference rows different.\<close>

lemma ref_lists_cap:
  "list_all (\<lambda>i. list_all (\<lambda>j. i = j \<or> cap (ref_lists ! i) (ref_lists ! j) \<le> 1) [0..<6]) [0..<6]"
  by code_simp

lemma ref_lists_length: "list_all (\<lambda>i. 2 \<le> length (ref_lists ! i)) [0..<6]"
  by code_simp

lemma ref_lists_range: "list_all (\<lambda>i. list_all (\<lambda>x. x < 6) (ref_lists ! i)) [0..<6]"
  by code_simp

lemma length_ref_lists: "length ref_lists = 6"
  unfolding ref_lists_def by simp

subsection \<open>Reading the checks\<close>

lemma stage_iff:
  "stage k F rs A \<longleftrightarrow> length A \<le> k \<and> cap A F \<le> 1 \<and> (\<forall>B \<in> set rs. cap A B \<le> 1) \<and>
    (k + sum_list (map length rs) + length A) + (5 - (length rs + 1)) \<le> 16 \<and>
    16 \<le> (k + sum_list (map length rs) + length A) + (5 - (length rs + 1)) * k"
  unfolding stage_def Let_def list_all_iff by (auto split: if_splits)

lemma chk_elim:
  assumes chk: "chk cs k" and ab: "a < b" and bc: "b < c" and cd: "c < d" and de: "d < e"
    and e: "e < length cs"
    and sa: "stage k [0..<k] [] (cs ! a)"
    and sb: "stage k [0..<k] [cs ! a] (cs ! b)"
    and sc: "stage k [0..<k] [cs ! a, cs ! b] (cs ! c)"
    and sd: "stage k [0..<k] [cs ! a, cs ! b, cs ! c] (cs ! d)"
    and se: "stage k [0..<k] [cs ! a, cs ! b, cs ! c, cs ! d] (cs ! e)"
  shows "leaf k [a, b, c, d, e] [cs ! a, cs ! b, cs ! c, cs ! d, cs ! e]"
proof -
  have a: "a \<in> set [0..<length cs]" and b: "b \<in> set [a + 1..<length cs]"
    and c: "c \<in> set [b + 1..<length cs]" and d: "d \<in> set [c + 1..<length cs]"
    and e': "e \<in> set [d + 1..<length cs]"
    using ab bc cd de e by auto
  have "lev2 cs k a"
    using chk a sa unfolding chk_def list_all_iff by fastforce
  then have "lev3 cs k a b"
    using b sb unfolding lev2_def list_all_iff by fastforce
  then have "lev4 cs k a b c"
    using c sc unfolding lev3_def list_all_iff by fastforce
  then have "lev5 cs k a b c d"
    using d sd unfolding lev4_def list_all_iff by fastforce
  then show ?thesis
    using e' se unfolding lev5_def list_all_iff by fastforce
qed

end
