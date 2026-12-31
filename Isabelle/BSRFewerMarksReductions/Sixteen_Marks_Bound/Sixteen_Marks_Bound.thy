(*  Title:      Sixteen_Marks_Bound.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A display on the 6 by 6 grid with sixteen marks and ten or more unions in stars is never irreducible.
*)

section \<open>Sixteen marks allow at most twenty-five squares\<close>

theory Sixteen_Marks_Bound
  imports Pattern_Check Display_Identities.Ident_Display Marks_16.Marks_16 Star_Count.Star_Count
begin

paragraph \<open>Idea.\<close>

text \<open>A rectangle-free set of sixteen cells is the reference table with its rows and columns permuted
  (\<open>c4_free_6_6_card_16_unique\<close>). On that table ten unions that form stars contain one of the patterns
  (\<open>ten_unions_contain_pattern\<close>), and a display that contains a pattern is a sum of fewer squares
  (\<open>display_shortens\<close>). So an irreducible display has at most nine unions.\<close>

paragraph \<open>Scope.\<close>

text \<open>This is the upper bound \<open>z\<^sub>2M(6,6) \<le> 25\<close> of the second-order Zarankiewicz number, for displays with the maximum
  number of marks. It is not a bound for all sums of squares: with thirteen marks there is a display that needs
  26 squares (\<open>six_by_six_needs_26_squares\<close> in the session \<open>Display_Chain\<close>).\<close>

paragraph \<open>Open.\<close>

text \<open>Is there a reason, and not a computation, for nine unions being the maximum?\<close>

subsection \<open>Displays on sets of cells\<close>

text \<open>A cell is a pair of numbers, and \<open>r\<close> and \<open>c\<close> say which variable corresponds to each row and column. A union is a
  set of two cells.\<close>

definition cell_value :: "(nat \<Rightarrow> 'm::finite) \<Rightarrow> (nat \<Rightarrow> 'n::finite) \<Rightarrow> nat \<times> nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where
  "cell_value r c p x y = x $ r (fst p) * y $ c (snd p)"

definition display ::
  "(nat \<Rightarrow> 'm::finite) \<Rightarrow> (nat \<Rightarrow> 'n::finite) \<Rightarrow> (nat \<times> nat) set \<Rightarrow> (nat \<times> nat) set set \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where
  "display r c S E x y = (\<Sum>p\<in>S. (cell_value r c p x y)\<^sup>2) + (\<Sum>e\<in>E. (\<Sum>p\<in>e. cell_value r c p x y)\<^sup>2)"

text \<open>The unions are pairs of different cells outside the marks, and every union has a cell that is in no other
  union: this says that the graph is a disjoint union of stars.\<close>

definition stars_outside :: "(nat \<times> nat) set \<Rightarrow> (nat \<times> nat) set set \<Rightarrow> bool" where
  "stars_outside S E \<longleftrightarrow>
    (\<forall>e\<in>E. \<exists>p q. e = {p, q} \<and> p \<noteq> q \<and> p \<in> {0..<6} \<times> {0..<6} - S \<and> q \<in> {0..<6} \<times> {0..<6} - S) \<and>
    (\<forall>e\<in>E. \<exists>p\<in>e. \<forall>e'\<in>E. p \<in> e' \<longrightarrow> e' = e)"

subsection \<open>The numbered cells\<close>

text \<open>The cell with number \<open>6i + j\<close>, moved by the two permutations.\<close>

definition moved :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "moved \<rho> \<kappa> n = (\<rho> (n div 6), \<kappa> (n mod 6))"

text \<open>The moved numbering is a bijection onto the grid. Reason: quotient and remainder are one, and the permutations
  act on each coordinate.\<close>

lemma bij_moved:
  assumes \<rho>: "bij_betw \<rho> {0..<6} {0..<6}" and \<kappa>: "bij_betw \<kappa> {0..<6} {0..<6}"
  shows "bij_betw (moved \<rho> \<kappa>) {0..<36} ({0..<6} \<times> {0..<6})"
proof -
  have split: "bij_betw (\<lambda>n::nat. (n div 6, n mod 6)) {0..<36} ({0..<6} \<times> {0..<6})"
    by (rule bij_betwI[where g = "\<lambda>(i, j). 6 * i + j"]) auto
  have "bij_betw (map_prod \<rho> \<kappa>) ({0..<6} \<times> {0..<6}) ({0..<6} \<times> {0..<6})"
    by (rule bij_betw_map_prod[OF \<rho> \<kappa>])
  from bij_betw_trans[OF split this] show ?thesis
    unfolding moved_def comp_def map_prod_def by simp
qed

text \<open>The reference table of the classification is the list of numbers used by the identities. Reason: both sets have
  sixteen members, which are compared.\<close>

lemma ref_table_numbers: "ref_table = (\<lambda>n. (n div 6, n mod 6)) ` set P_ref"
proof -
  have "ref_table = set (concat (map (\<lambda>i. map (Pair i) (ref_lists ! i)) [0..<6]))"
    unfolding ref_table_def by auto
  also have "\<dots> = (\<lambda>n. (n div 6, n mod 6)) ` set P_ref"
    unfolding ref_lists_def P_ref_def by code_simp
  finally show ?thesis .
qed

lemma marks_moved: "(\<lambda>(i, j). (\<rho> i, \<kappa> j)) ` ref_table = moved \<rho> \<kappa> ` set P_ref"
  unfolding ref_table_numbers moved_def by (auto simp: image_image)

subsection \<open>The numbered unions\<close>

text \<open>The list of unions has 190 different pairs of increasing free numbers, and every pair of increasing free numbers is
  there. Reason: this is computed.\<close>

lemma unions_length: "length unions = 190"
  unfolding unions_defs by code_simp

lemma unions_distinct: "distinct unions"
  unfolding unions_defs by code_simp

lemma unions_ordered: "list_all (\<lambda>(a, b). a < b \<and> b < 36) unions"
  unfolding unions_defs by code_simp

lemma unions_complete:
  "list_all (\<lambda>a. a \<in> set P_ref \<or> list_all (\<lambda>b. b \<le> a \<or> b \<in> set P_ref \<or> (a, b) \<in> set unions) [0..<36]) [0..<36]"
  unfolding unions_defs P_ref_def by code_simp

text \<open>In each path some union has both its cells in other unions. Reason: this is computed.\<close>

definition has_middle :: "(nat \<times> nat) list \<Rightarrow> bool" where
  "has_middle L \<longleftrightarrow> list_ex (\<lambda>u. list_ex (\<lambda>v. v \<noteq> u \<and> (fst u = fst v \<or> fst u = snd v)) L \<and>
     list_ex (\<lambda>v. v \<noteq> u \<and> (snd u = fst v \<or> snd u = snd v)) L) L"

lemma paths_middle: "list_all (\<lambda>p. has_middle (map ((!) unions) p)) paths"
  unfolding paths_def list_all_append by (intro conjI; code_simp)

subsection \<open>The theorem\<close>

text \<open>With sixteen marks and at least ten unions a display is a sum of \<open>15 + #unions\<close> squares. Reason: the display is
  moved to the reference table, where its unions get numbers. Ten numbers contain a path, which stars exclude, or a
  pattern, whose certificate shortens the display.\<close>

theorem sixteen_marks_ten_unions_shorten:
  fixes r :: "nat \<Rightarrow> 'm::finite" and c :: "nat \<Rightarrow> 'n::finite"
  assumes S: "S \<subseteq> {0..<6} \<times> {0..<6}" "c4_free S" "card S = 16"
    and E: "stars_outside S E" and ten: "10 \<le> card E"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<15 + card E. (g t x y)\<^sup>2) = display r c S E x y)"
proof -
  obtain \<rho> \<kappa> where \<rho>: "bij_betw \<rho> {0..<6} {0..<6}" and \<kappa>: "bij_betw \<kappa> {0..<6} {0..<6}"
    and Sm: "S = moved \<rho> \<kappa> ` set P_ref"
    using c4_free_6_6_card_16_unique[OF S] unfolding marks_moved by blast
  have ends: "\<exists>p q. e = {p, q} \<and> p \<noteq> q \<and> p \<in> {0..<6} \<times> {0..<6} - S \<and> q \<in> {0..<6} \<times> {0..<6} - S" if "e \<in> E" for e
    by (rule bspec[OF conjunct1[OF E[unfolded stars_outside_def]] that])
  have leaf: "\<exists>p\<in>e. \<forall>e'\<in>E. p \<in> e' \<longrightarrow> e' = e" if "e \<in> E" for e
    by (rule bspec[OF conjunct2[OF E[unfolded stars_outside_def]] that])
  define \<Phi> where "\<Phi> = moved \<rho> \<kappa>"
  have \<Phi>: "bij_betw \<Phi> {0..<36} ({0..<6} \<times> {0..<6})"
    unfolding \<Phi>_def by (rule bij_moved[OF \<rho> \<kappa>])
  have inj: "a = b" if "\<Phi> a = \<Phi> b" "a < 36" "b < 36" for a b
    using bij_betw_imp_inj_on[OF \<Phi>] that unfolding inj_on_def by simp
  have P36: "a < 36" if "a \<in> set P_ref" for a
    using that unfolding P_ref_def by auto
  define pair where "pair = (\<lambda>(a, b). {\<Phi> a, \<Phi> b})"
  have ord: "a < b \<and> b < 36" if "(a, b) \<in> set unions" for a b
    using unions_ordered that unfolding list_all_iff by auto
  have pair_inj: "inj_on pair (set unions)"
  proof (rule inj_onI)
    fix u v
    assume u: "u \<in> set unions" and v: "v \<in> set unions" and eq: "pair u = pair v"
    obtain a b where ab: "u = (a, b)"
      by (cases u)
    obtain a' b' where ab': "v = (a', b')"
      by (cases v)
    have o: "a < b" "b < 36" "a < 36" "a' < b'" "b' < 36" "a' < 36"
      using ord[of a b] ord[of a' b'] u v ab ab' by simp_all
    have "{\<Phi> a, \<Phi> b} = {\<Phi> a', \<Phi> b'}"
      using eq unfolding pair_def ab ab' by simp
    then have "(\<Phi> a = \<Phi> a' \<and> \<Phi> b = \<Phi> b') \<or> (\<Phi> a = \<Phi> b' \<and> \<Phi> b = \<Phi> a')"
      by (simp add: doubleton_eq_iff)
    then have "(a = a' \<and> b = b') \<or> (a = b' \<and> b = a')"
      using inj o by blast
    then show "u = v"
      using o(1,4) ab ab' by auto
  qed
  define W where "W = {u \<in> set unions. pair u \<in> E}"
  have finW: "finite W"
    unfolding W_def by simp
  have in_unions: "(a, b) \<in> set unions" if "a < b" "b < 36" "a \<notin> set P_ref" "b \<notin> set P_ref" for a b
  proof -
    have "a \<in> set [0..<36]" "b \<in> set [0..<36]" "\<not> b \<le> a"
      using that by simp_all
    then show ?thesis
      using unions_complete that(3,4) unfolding list_all_iff by blast
  qed
  have onto: "pair ` W = E"
  proof
    show "pair ` W \<subseteq> E"
      unfolding W_def by auto
    show "E \<subseteq> pair ` W"
    proof
      fix e
      assume e: "e \<in> E"
      obtain p q where pq: "e = {p, q}" "p \<noteq> q" "p \<in> {0..<6} \<times> {0..<6} - S" "q \<in> {0..<6} \<times> {0..<6} - S"
        using ends[OF e] by (elim exE conjE) (rule that)
      have number: "\<exists>a<36. s = \<Phi> a \<and> a \<notin> set P_ref" if "s \<in> {0..<6} \<times> {0..<6} - S" for s
      proof -
        have "s \<in> \<Phi> ` {0..<36}"
          unfolding bij_betw_imp_surj_on[OF \<Phi>] using that by (rule DiffD1)
        then obtain a where a: "a \<in> {0..<36}" "s = \<Phi> a"
          by blast
        have "a \<notin> set P_ref"
          using that a(2) unfolding Sm \<Phi>_def by blast
        then show ?thesis
          using a by auto
      qed
      obtain a where a: "a < 36" "p = \<Phi> a" "a \<notin> set P_ref"
        using number[OF pq(3)] by blast
      obtain b where b: "b < 36" "q = \<Phi> b" "b \<notin> set P_ref"
        using number[OF pq(4)] by blast
      have eab: "e = pair (a, b)" "e = pair (b, a)"
        unfolding pair_def pq(1) a(2) b(2) by auto
      have "a \<noteq> b"
        using pq(2) a(2) b(2) by blast
      then have "a < b \<or> b < a"
        by linarith
      then have "(a, b) \<in> set unions \<or> (b, a) \<in> set unions"
        using in_unions a b by blast
      then have "(a, b) \<in> W \<or> (b, a) \<in> W"
        unfolding W_def using eab e by auto
      then show "e \<in> pair ` W"
        using eab by blast
    qed
  qed
  have injW: "inj_on pair W"
    by (rule inj_on_subset[OF pair_inj]) (simp add: W_def)
  have cardW: "card W = card E"
    using card_image[OF injW] onto by simp
  define U where "U = {e. e < 190 \<and> unions ! e \<in> W}"
  have U190: "U \<subseteq> {0..<190}"
    unfolding U_def by auto
  have nth_inj: "e = e'" if "unions ! e = unions ! e'" "e < 190" "e' < 190" for e e'
    using nth_eq_iff_index_eq[OF unions_distinct] that unfolding unions_length by blast
  have nth_U: "(!) unions ` U = W"
  proof
    show "(!) unions ` U \<subseteq> W"
      unfolding U_def by auto
    show "W \<subseteq> (!) unions ` U"
    proof
      fix w
      assume w: "w \<in> W"
      then have "w \<in> set unions"
        unfolding W_def by simp
      then obtain e where "e < 190" "unions ! e = w"
        unfolding in_set_conv_nth unions_length by blast
      then show "w \<in> (!) unions ` U"
        using w unfolding U_def by blast
    qed
  qed
  have "inj_on ((!) unions) U"
    unfolding inj_on_def U_def using nth_inj by blast
  from card_image[OF this] have cardU: "card U = card W"
    unfolding nth_U by simp
  have no_path: "\<not> set p \<subseteq> U" if p: "p \<in> set paths" for p
  proof
    assume pU: "set p \<subseteq> U"
    define L where "L = map ((!) unions) p"
    have LW: "u \<in> W" if "u \<in> set L" for u
      using that pU unfolding L_def U_def by auto
    have "has_middle L"
      using paths_middle p unfolding list_all_iff L_def by blast
    then obtain u where u: "u \<in> set L"
      and first: "\<exists>v\<in>set L. v \<noteq> u \<and> (fst u = fst v \<or> fst u = snd v)"
      and second: "\<exists>v\<in>set L. v \<noteq> u \<and> (snd u = fst v \<or> snd u = snd v)"
      unfolding has_middle_def list_ex_iff by blast
    have pair_eq: "pair v = {\<Phi> (fst v), \<Phi> (snd v)}" for v
      unfolding pair_def by (simp add: case_prod_beta)
    have inE: "pair v \<in> E" if "v \<in> set L" for v
      using LW[OF that] unfolding W_def by simp
    obtain q where q: "q \<in> pair u" and only: "\<forall>e'\<in>E. q \<in> e' \<longrightarrow> e' = pair u"
      using leaf[OF inE[OF u]] by blast
    obtain v where v: "v \<in> set L" "v \<noteq> u" "q \<in> pair v"
    proof -
      have "q = \<Phi> (fst u) \<or> q = \<Phi> (snd u)"
        using q unfolding pair_eq by simp
      then show ?thesis
        using first second that unfolding pair_eq by auto
    qed
    have "pair v = pair u"
      using only inE[OF v(1)] v(3) by simp
    then have "v = u"
      by (rule inj_onD[OF injW _ LW[OF v(1)] LW[OF u]])
    then show False
      using v(2) by simp
  qed
  have "10 \<le> card U"
    using ten cardU cardW by simp
  from ten_unions_contain_pattern[OF U190 this]
  obtain ks where ks: "ks \<in> set (pats @ map (\<lambda>e. [e]) singles)" "set ks \<subseteq> U"
    using no_path by fastforce
  obtain A ce where ok: "chk_ident (A, ce)" and A: "set A = (!) unions ` set ks"
    using pattern_certificate[OF ks(1)] by blast
  have sub: "set A \<subseteq> W"
    using A ks(2) nth_U by blast
  obtain g where g: "\<And>t. bilinear (g t)"
    and sum: "\<And>x y. (\<Sum>t<15 + card W. (g t x y)\<^sup>2) = ref_display (r \<circ> \<rho>) (c \<circ> \<kappa>) W x y"
    using display_shortens[OF ok sub finW, of "r \<circ> \<rho>" "c \<circ> \<kappa>"] by blast
  have value_moved: "cellv (r \<circ> \<rho>) (c \<circ> \<kappa>) n x y = cell_value r c (\<Phi> n) x y" for n x y
    unfolding cellv_def cell_value_def \<Phi>_def moved_def by simp
  have same: "ref_display (r \<circ> \<rho>) (c \<circ> \<kappa>) W x y = display r c S E x y" for x y
  proof -
    have "inj_on \<Phi> (set P_ref)"
      unfolding inj_on_def using inj P36 by blast
    from sum.reindex[OF this, of "\<lambda>p. (cell_value r c p x y)\<^sup>2"]
    have marks: "(\<Sum>p\<in>S. (cell_value r c p x y)\<^sup>2) = (\<Sum>n\<in>set P_ref. (cell_value r c (\<Phi> n) x y)\<^sup>2)"
      unfolding Sm \<Phi>_def[symmetric] by simp
    have "(\<Sum>e\<in>E. (\<Sum>p\<in>e. cell_value r c p x y)\<^sup>2) = (\<Sum>u\<in>W. (\<Sum>p\<in>pair u. cell_value r c p x y)\<^sup>2)"
      using sum.reindex[OF injW, of "\<lambda>e. (\<Sum>p\<in>e. cell_value r c p x y)\<^sup>2"] unfolding onto by simp
    also have "\<dots> = (\<Sum>u\<in>W. (cell_value r c (\<Phi> (fst u)) x y + cell_value r c (\<Phi> (snd u)) x y)\<^sup>2)"
    proof (rule sum.cong[OF refl])
      fix u
      assume u: "u \<in> W"
      obtain a b where ab: "u = (a, b)"
        by (cases u)
      have "a < b" "b < 36"
        using ord[of a b] u ab unfolding W_def by simp_all
      then have "\<Phi> a \<noteq> \<Phi> b"
        using inj[of a b] by auto
      then show "(\<Sum>p\<in>pair u. cell_value r c p x y)\<^sup>2 = (cell_value r c (\<Phi> (fst u)) x y + cell_value r c (\<Phi> (snd u)) x y)\<^sup>2"
        unfolding pair_def ab by simp
    qed
    finally show ?thesis
      unfolding display_def ref_display_def value_moved using marks by simp
  qed
  show ?thesis
    using g sum unfolding same cardW by blast
qed

subsection \<open>The bound\<close>

text \<open>A display is irreducible if no sum of fewer squares of bilinear forms gives it.\<close>

definition irreducible_display ::
  "(nat \<Rightarrow> 'm::finite) \<Rightarrow> (nat \<Rightarrow> 'n::finite) \<Rightarrow> (nat \<times> nat) set \<Rightarrow> (nat \<times> nat) set set \<Rightarrow> bool" where
  "irreducible_display r c S E \<longleftrightarrow> (\<forall>K (g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real).
     (\<forall>t<K. bilinear (g t)) \<longrightarrow> (\<forall>x y. (\<Sum>t<K. (g t x y)\<^sup>2) = display r c S E x y) \<longrightarrow> card S + card E \<le> K)"

text \<open>An irreducible display with sixteen marks has at most 25 squares. Reason: with ten unions or more it is a sum of
  fewer squares, so there are at most nine.\<close>

theorem sixteen_marks_at_most_25:
  fixes r :: "nat \<Rightarrow> 'm::finite" and c :: "nat \<Rightarrow> 'n::finite"
  assumes S: "S \<subseteq> {0..<6} \<times> {0..<6}" "c4_free S" "card S = 16"
    and E: "stars_outside S E" and irr: "irreducible_display r c S E"
  shows "card S + card E \<le> 25"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have "10 \<le> card E"
    using S(3) by simp
  from sixteen_marks_ten_unions_shorten[OF S E this, of r c]
  obtain g :: "nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where g: "\<forall>t. bilinear (g t)"
    and sum: "\<forall>x y. (\<Sum>t<15 + card E. (g t x y)\<^sup>2) = display r c S E x y"
    by blast
  have "card S + card E \<le> 15 + card E"
    using irr[unfolded irreducible_display_def, rule_format, of "15 + card E" g] g sum by blast
  then show False
    using S(3) by simp
qed

end
