(*  Title:      Two_Mirrors.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A block of t rows and n columns with one free cell per row and all other cells matched in
   pairs: the two families of linear conditions have a non-zero solution as soon as the pairing
   contains a column pair, a row pair or a crossing.
*)

section \<open>Two mirrors: a block without holes keeps a non-zero solution\<close>

theory Two_Mirrors
  imports "HOL-New_Algebra.Linear_System"
begin

paragraph \<open>Idea.\<close>

text \<open>The unknowns are the values \<open>a r i k\<close>, antisymmetric in \<open>i\<close> and \<open>k\<close>. There are
  \<open>t * n * (n - 1) / 2\<close> of them. Each pair of cells gives \<open>n\<close> linear equations, and with
  \<open>t * (n - 1)\<close> paired cells there are also \<open>t * n * (n - 1) / 2\<close> equations. The system is
  square. A column pair gives the equation \<open>0 = 0\<close>, and a row pair or a crossing gives the same
  equation twice. Hence the equations that matter are fewer than the unknowns.\<close>

paragraph \<open>Scope.\<close>

text \<open>A marked cell (the one cell per row that is not paired) imposes no condition. If it
  imposed \<open>a r i k = 0\<close>, the statement would be false (lemma \<open>marked_cells_must_be_free\<close>). Only
  the number of paired cells is used: it has to be at most \<open>t * (n - 1)\<close>. The coefficients may
  lie in any field. The theory says nothing about pairings without a column pair, a row pair or
  a crossing, and nothing about how these linear conditions arise from a Gram matrix.\<close>

paragraph \<open>Open.\<close>

text \<open>Which pairings without a column pair, a row pair or a crossing have only the zero
  solution?\<close>


subsection \<open>Two facts on finite sets\<close>

text \<open>A fixed-point-free involution of a finite set splits it into two halves that it exchanges.
  Reason: take any element \<open>x\<close> into the first half, remove \<open>x\<close> and its image, and repeat.\<close>

lemma involution_halves:
  assumes "finite S" and "\<And>x. x \<in> S \<Longrightarrow> p x \<in> S \<and> p x \<noteq> x \<and> p (p x) = x"
  shows "\<exists>T\<subseteq>S. T \<union> p ` T = S \<and> T \<inter> p ` T = {}"
  using assms
proof (induction S rule: finite_psubset_induct)
  case (psubset S)
  show ?case
  proof (cases "S = {}")
    case True
    then show ?thesis
      by simp
  next
    case False
    then obtain x where x: "x \<in> S"
      by blast
    define R where "R = S - {x, p x}"
    have smaller: "R \<subset> S"
      using x by (auto simp: R_def)
    have closed: "p y \<in> R \<and> p y \<noteq> y \<and> p (p y) = y" if "y \<in> R" for y
    proof -
      have "y \<in> S" "y \<noteq> x" "y \<noteq> p x"
        using that by (auto simp: R_def)
      then show ?thesis
        using psubset.prems[of y] psubset.prems[OF x] by (auto simp: R_def)
    qed
    obtain T where T: "T \<subseteq> R" "T \<union> p ` T = R" "T \<inter> p ` T = {}"
      using psubset.IH[OF smaller closed] by blast
    have "insert x T \<subseteq> S"
      using x T(1) by (auto simp: R_def)
    moreover have "insert x T \<union> p ` insert x T = S"
      using x psubset.prems[OF x] T(2) by (auto simp: R_def)
    moreover have "insert x T \<inter> p ` insert x T = {}"
    proof -
      have "x \<notin> p ` T" "p x \<notin> T"
        using T(1,2) by (auto simp: R_def)
      then show ?thesis
        using psubset.prems[OF x] T(3) by auto
    qed
    ultimately show ?thesis
      by blast
  qed
qed

text \<open>There are \<open>n * (n - 1) / 2\<close> pairs \<open>i < k\<close> of columns. Reason: column \<open>n\<close> adds \<open>n\<close>
  pairs.\<close>

lemma card_column_pairs:
  "2 * card {(i, k). i < k \<and> k < (n::nat)} = n * (n - 1)"
proof (induction n)
  case 0
  then show ?case
    by simp
next
  case (Suc n)
  have split: "{(i, k). i < k \<and> k < Suc n}
      = {(i, k). i < k \<and> k < n} \<union> (\<lambda>i. (i, n)) ` {..<n}"
    by (auto simp: less_Suc_eq)
  have fin: "finite {(i, k). i < k \<and> k < n}"
    by (rule finite_subset[of _ "{..<n} \<times> {..<n}"]) auto
  have "card {(i, k). i < k \<and> k < Suc n} = card {(i, k). i < k \<and> k < n} + n"
    unfolding split
    by (subst card_Un_disjoint) (use fin in \<open>auto simp: card_image inj_on_def\<close>)
  then show ?case
    using Suc.IH by (cases n) (simp_all add: algebra_simps)
qed


subsection \<open>The two mirrors\<close>

text \<open>A cell is a pair (row, column). The value \<open>a r i k\<close> belongs to the cell \<open>(r, i)\<close> and the
  column \<open>k\<close>. The first mirror is the antisymmetry in \<open>i\<close> and \<open>k\<close>, with zero diagonal. The
  second mirror says that two paired cells have the same values.\<close>

definition mirrors ::
  "nat \<Rightarrow> (nat \<times> nat) set \<Rightarrow> (nat \<times> nat \<Rightarrow> nat \<times> nat) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a::field) \<Rightarrow> bool"
  where
  "mirrors n S p a \<longleftrightarrow>
     (\<forall>r i k. a r i k = - a r k i) \<and> (\<forall>r i. a r i i = 0) \<and>
     (\<forall>c\<in>S. \<forall>k<n. a (fst c) (snd c) k = a (fst (p c)) (snd (p c)) k)"

text \<open>The pairing can start in two ways: a pair inside one column, or two cells \<open>(r, i)\<close> and
  \<open>(r, j)\<close> of one row whose partners lie in the columns \<open>j\<close> and \<open>i\<close>. The second way contains
  the row pair (the two cells are partners) and the crossing (the partners are the other two
  corners of a rectangle).\<close>

definition mirror_start ::
  "(nat \<times> nat) set \<Rightarrow> (nat \<times> nat \<Rightarrow> nat \<times> nat) \<Rightarrow> bool"
  where
  "mirror_start S p \<longleftrightarrow>
     (\<exists>c\<in>S. snd (p c) = snd c) \<or>
     (\<exists>r i j. i \<noteq> j \<and> (r, i) \<in> S \<and> (r, j) \<in> S \<and> snd (p (r, i)) = j \<and> snd (p (r, j)) = i)"

text \<open>Main theorem. If at most \<open>t * (n - 1)\<close> cells of a \<open>t\<close> by \<open>n\<close> block are paired and the
  pairing has a start, the two mirrors have a non-zero solution. Reason: the unknowns are the
  \<open>a r i k\<close> with \<open>i < k\<close>. Each pair of cells and each column \<open>k\<close> give one equation, so there
  are at most as many equations as unknowns. The start provides one equation that follows from
  the others: \<open>0 = 0\<close> for a column pair, and twice \<open>a r i j = 0\<close> in the other case. Without it,
  there are fewer equations than unknowns, and a homogeneous linear system of this kind has a
  non-zero solution (library theorem \<open>underdetermined_solution\<close>).\<close>

theorem two_mirrors_general:
  fixes p :: "nat \<times> nat \<Rightarrow> nat \<times> nat" and t n :: nat
  assumes S: "S \<subseteq> {..<t} \<times> {..<n}"
    and p: "\<And>c. c \<in> S \<Longrightarrow> p c \<in> S \<and> p c \<noteq> c \<and> p (p c) = c"
    and count: "card S \<le> t * (n - 1)"
    and start: "mirror_start S p"
  shows "\<exists>a :: nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a::field.
      mirrors n S p a \<and> (\<exists>r<t. \<exists>i<n. \<exists>k<n. a r i k \<noteq> 0)"
proof -
  define P where "P = {(i, k). i < k \<and> k < n}"
  define U where "U = {..<t} \<times> P"
  have "finite P"
    unfolding P_def by (rule finite_subset[of _ "{..<n} \<times> {..<n}"]) auto
  then have finU: "finite U"
    by (simp add: U_def)
  have finS: "finite S"
    using S by (rule finite_subset) simp

  obtain T where T: "T \<subseteq> S" "T \<union> p ` T = S" "T \<inter> p ` T = {}"
    using involution_halves[OF finS p] by blast
  define E where "E = T \<times> {..<n}"
  have finT: "finite T"
    using T(1) finS by (rule finite_subset)
  then have finE: "finite E"
    by (simp add: E_def)

  have "inj_on p T"
  proof (rule inj_onI)
    fix x y assume "x \<in> T" "y \<in> T" "p x = p y"
    then show "x = y"
      using p[of x] p[of y] T(1) by (metis subsetD)
  qed
  then have "card S = 2 * card T"
    using card_Un_disjoint[of T "p ` T"] finT T(2,3) by (simp add: card_image)
  then have "2 * card E = card S * n"
    by (simp add: E_def card_cartesian_product)
  also have "\<dots> \<le> t * (n - 1) * n"
    using count by (rule mult_le_mono1)
  also have "\<dots> = t * (2 * card P)"
    unfolding P_def card_column_pairs by (simp add: mult_ac)
  also have "\<dots> = 2 * card U"
    by (simp add: U_def card_cartesian_product)
  finally have le: "card E \<le> card U"
    by simp

  define A :: "(nat \<times> nat \<times> nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a"
    where "A x r i k = (if (r, i, k) \<in> U then x (r, i, k) else 0)
                     - (if (r, k, i) \<in> U then x (r, k, i) else 0)" for x r i k
  define ev :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat \<Rightarrow> 'a"
    where "ev r i k u = (if u = (r, i, k) then 1 else 0) - (if u = (r, k, i) then 1 else 0)"
    for r i k u
  define co where "co e u = ev (fst (fst e)) (snd (fst e)) (snd e) u
      - ev (fst (p (fst e))) (snd (p (fst e))) (snd e) u" for e u
  define eq where "eq x c k \<longleftrightarrow> A x (fst c) (snd c) k = A x (fst (p c)) (snd (p c)) k" for x c k

  have anti: "A x r i k = - A x r k i" and diag: "A x r i i = 0" for x r i k
    by (simp_all add: A_def)
  have delta: "(\<Sum>u\<in>U. (if u = v then 1 else 0) * x u) = (if v \<in> U then x v else 0)"
    for v and x :: "nat \<times> nat \<times> nat \<Rightarrow> 'a"
  proof -
    have "(\<Sum>u\<in>U. (if u = v then 1 else 0) * x u) = (\<Sum>u\<in>U. if u = v then x u else 0)"
      by (rule sum.cong) auto
    then show ?thesis
      using finU by simp
  qed
  have ev: "(\<Sum>u\<in>U. ev r i k u * x u) = A x r i k" for r i k x
    unfolding ev_def A_def left_diff_distrib sum_subtractf delta by (rule refl)
  have co: "(\<Sum>u\<in>U. co e u * x u) = 0 \<longleftrightarrow> eq x (fst e) (snd e)" for e x
    unfolding co_def left_diff_distrib sum_subtractf ev eq_def by simp
  have swap: "eq x (p c) k \<longleftrightarrow> eq x c k" if "c \<in> S" for x c k
    using p[OF that] by (auto simp: eq_def)

  text \<open>One of the equations follows from the others, or is trivial.\<close>
  have redundant: "\<exists>e\<in>E. \<forall>x. (\<forall>f\<in>E - {e}. eq x (fst f) (snd f)) \<longrightarrow> eq x (fst e) (snd e)"
  proof -
    have rep: "\<exists>c'\<in>T. \<forall>x k. eq x c' k \<longleftrightarrow> eq x c k" if c: "c \<in> S" for c
    proof (cases "c \<in> T")
      case True
      then show ?thesis
        by blast
    next
      case False
      then have "c \<in> p ` T"
        using c T(2) by blast
      then obtain d where d: "d \<in> T" "c = p d"
        by blast
      then have "d \<in> S"
        using T(1) by blast
      then have "\<forall>x k. eq x d k \<longleftrightarrow> eq x c k"
        using d(2) swap[of d] by simp
      then show ?thesis
        using d(1) by blast
    qed
    from start consider
        (column) c where "c \<in> S" "snd (p c) = snd c"
      | (cross) r i j where "i \<noteq> j" "(r, i) \<in> S" "(r, j) \<in> S"
          "snd (p (r, i)) = j" "snd (p (r, j)) = i"
      unfolding mirror_start_def by blast
    then show ?thesis
    proof cases
      case column
      obtain c' where c': "c' \<in> T" "\<forall>x k. eq x c' k \<longleftrightarrow> eq x c k"
        using rep[OF column(1)] by blast
      have "snd c < n"
        using column(1) S by auto
      then have "(c', snd c) \<in> E"
        using c'(1) by (simp add: E_def)
      moreover have "eq x c' (snd c)" for x
        using c'(2) column(2) by (simp add: eq_def diag)
      ultimately show ?thesis
        by (intro bexI[of _ "(c', snd c)"]) auto
    next
      case cross
      obtain c1 where c1: "c1 \<in> T" "\<forall>x k. eq x c1 k \<longleftrightarrow> eq x (r, i) k"
        using rep[OF cross(2)] by blast
      obtain c2 where c2: "c2 \<in> T" "\<forall>x k. eq x c2 k \<longleftrightarrow> eq x (r, j) k"
        using rep[OF cross(3)] by blast
      have "i < n" "j < n"
        using cross(2,3) S by auto
      then have in_E: "(c1, j) \<in> E" "(c2, i) \<in> E"
        using c1(1) c2(1) by (simp_all add: E_def)
      have first: "eq x (r, i) j \<longleftrightarrow> A x r i j = 0" for x
        unfolding eq_def cross(4) by (simp add: diag)
      have second: "eq x (r, j) i \<longleftrightarrow> A x r j i = 0" for x
        unfolding eq_def cross(5) by (simp add: diag)
      have follows: "eq x c2 i" if "eq x c1 j" for x
        using that c1(2) c2(2) first second anti[of x r j i] by simp
      have "(c1, j) \<noteq> (c2, i)"
        using cross(1) by simp
      with in_E(1) have other: "(c1, j) \<in> E - {(c2, i)}"
        by simp
      have "eq x c2 i" if all: "\<forall>f\<in>E - {(c2, i)}. eq x (fst f) (snd f)" for x
      proof (rule follows)
        show "eq x c1 j"
          using bspec[OF all other] by simp
      qed
      then show ?thesis
        using in_E(2) by (intro bexI[of _ "(c2, i)"]) auto
    qed
  qed
  then obtain e where e: "e \<in> E"
      "\<And>x. \<forall>f\<in>E - {e}. eq x (fst f) (snd f) \<Longrightarrow> eq x (fst e) (snd e)"
    by blast

  have less: "card (E - {e}) < card U"
    using card_Diff1_less[OF finE e(1)] le by (rule less_le_trans)
  interpret Subfield "UNIV :: 'a set"
    by unfold_locales simp_all
  have fin: "finite (E - {e})"
    using finE by simp
  obtain x where x: "\<exists>u\<in>U. x u \<noteq> 0" "\<forall>f\<in>E - {e}. (\<Sum>u\<in>U. co f u * x u) = 0"
    using underdetermined_solution[OF fin finU less, of co] by blast
  have rest: "\<forall>f\<in>E - {e}. eq x (fst f) (snd f)"
    using x(2) unfolding co by blast
  then have "eq x (fst e) (snd e)"
    by (rule e(2))
  with rest have all_E: "eq x (fst f) (snd f)" if "f \<in> E" for f
    using that by (cases "f = e") auto

  have "eq x c k" if c: "c \<in> S" and k: "k < n" for c k
  proof (cases "c \<in> T")
    case True
    then show ?thesis
      using all_E[of "(c, k)"] k by (simp add: E_def)
  next
    case False
    then have "c \<in> p ` T"
      using c T(2) by blast
    then obtain d where d: "d \<in> T" "c = p d"
      by blast
    then have "eq x d k"
      using all_E[of "(d, k)"] k by (simp add: E_def)
    then show ?thesis
      using d T(1) swap by blast
  qed
  then have "mirrors n S p (A x)"
    unfolding mirrors_def eq_def using anti diag by blast
  moreover have "\<exists>r<t. \<exists>i<n. \<exists>k<n. A x r i k \<noteq> 0"
  proof -
    obtain r i k where u: "(r, i, k) \<in> U" "x (r, i, k) \<noteq> 0"
      using x(1) by auto
    then have bounds: "r < t" "i < k" "k < n" and "(r, k, i) \<notin> U"
      by (auto simp: U_def P_def)
    with u have "A x r i k \<noteq> 0"
      by (simp add: A_def)
    moreover have "i < n"
      using bounds by simp
    ultimately show ?thesis
      using bounds by blast
  qed
  ultimately show ?thesis
    by blast
qed


subsection \<open>The block with one marked cell in each row\<close>

text \<open>The cells of the block that are not marked, when row \<open>r\<close> has its mark in column \<open>m r\<close>.\<close>

definition unmarked :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<times> nat) set" where
  "unmarked t n m = {..<t} \<times> {..<n} - (\<lambda>r. (r, m r)) ` {..<t}"

text \<open>There are \<open>t * (n - 1)\<close> unmarked cells. Reason: each of the \<open>t\<close> rows loses one cell.\<close>

lemma card_unmarked:
  assumes "\<And>r. r < t \<Longrightarrow> m r < n"
  shows "card (unmarked t n m) = t * (n - 1)"
proof -
  have "(\<lambda>r. (r, m r)) ` {..<t} \<subseteq> {..<t} \<times> {..<n}"
    using assms by auto
  moreover have "card ((\<lambda>r. (r, m r)) ` {..<t}) = t"
    by (simp add: card_image inj_on_def)
  ultimately show ?thesis
    unfolding unmarked_def
    by (simp add: card_Diff_subset card_cartesian_product diff_mult_distrib2)
qed

text \<open>A block of \<open>t\<close> rows and \<open>n\<close> columns, one mark per row, all other cells paired: a row
  pair, a column pair, or two crossed diagonals of a rectangle give a non-zero solution of the
  two mirrors. Reason: each of the three is a start in the sense above, and there are
  \<open>t * (n - 1)\<close> paired cells.\<close>

theorem two_mirrors:
  fixes p :: "nat \<times> nat \<Rightarrow> nat \<times> nat" and t n :: nat
  assumes m: "\<And>r. r < t \<Longrightarrow> m r < n"
    and p: "\<And>c. c \<in> unmarked t n m \<Longrightarrow> p c \<in> unmarked t n m \<and> p c \<noteq> c \<and> p (p c) = c"
    and start:
      "(\<exists>r i j. (r, i) \<in> unmarked t n m \<and> p (r, i) = (r, j)) \<or>
       (\<exists>r s i. (r, i) \<in> unmarked t n m \<and> p (r, i) = (s, i)) \<or>
       (\<exists>r s i j. r \<noteq> s \<and> i \<noteq> j \<and> (r, i) \<in> unmarked t n m \<and> (r, j) \<in> unmarked t n m \<and>
          p (r, i) = (s, j) \<and> p (r, j) = (s, i))"
  shows "\<exists>a :: nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a::field.
      mirrors n (unmarked t n m) p a \<and> (\<exists>r<t. \<exists>i<n. \<exists>k<n. a r i k \<noteq> 0)"
proof (rule two_mirrors_general)
  show "unmarked t n m \<subseteq> {..<t} \<times> {..<n}"
    by (auto simp: unmarked_def)
  show "card (unmarked t n m) \<le> t * (n - 1)"
    using card_unmarked[of t m n] m by simp
  show "p c \<in> unmarked t n m \<and> p c \<noteq> c \<and> p (p c) = c" if "c \<in> unmarked t n m" for c
    using that by (rule p)
  have row: "mirror_start (unmarked t n m) p"
    if ri: "(r, i) \<in> unmarked t n m" "p (r, i) = (r, j)" for r i j
  proof -
    have "(r, j) \<in> unmarked t n m" "i \<noteq> j" "p (r, j) = (r, i)"
      using p[OF ri(1)] ri(2) by auto
    then have "\<exists>r i j. i \<noteq> j \<and> (r, i) \<in> unmarked t n m \<and> (r, j) \<in> unmarked t n m \<and>
        snd (p (r, i)) = j \<and> snd (p (r, j)) = i"
      using ri by (intro exI[of _ r] exI[of _ i] exI[of _ j]) simp
    then show ?thesis
      unfolding mirror_start_def by (rule disjI2)
  qed
  have column: "mirror_start (unmarked t n m) p"
    if "(r, i) \<in> unmarked t n m" "p (r, i) = (s, i)" for r s i
    unfolding mirror_start_def using that by (intro disjI1 bexI[of _ "(r, i)"]) simp_all
  have cross: "mirror_start (unmarked t n m) p"
    if "i \<noteq> j" "(r, i) \<in> unmarked t n m" "(r, j) \<in> unmarked t n m"
      "p (r, i) = (s, j)" "p (r, j) = (s, i)" for r s i j
  proof -
    have "\<exists>r i j. i \<noteq> j \<and> (r, i) \<in> unmarked t n m \<and> (r, j) \<in> unmarked t n m \<and>
        snd (p (r, i)) = j \<and> snd (p (r, j)) = i"
      using that by (intro exI[of _ r] exI[of _ i] exI[of _ j]) simp
    then show ?thesis
      unfolding mirror_start_def by (rule disjI2)
  qed
  show "mirror_start (unmarked t n m) p"
    using start row column cross by blast
qed


subsection \<open>The marked cells must be free\<close>

text \<open>If the marked cells also forced their values to vanish, the theorem would be false. In the
  2 by 2 block with both marks in column 0, the other two cells form a column pair, and all the
  values are then zero. Reason: the marks give \<open>a r 0 1 = 0\<close> in both rows, and antisymmetry
  does the rest.\<close>

lemma marked_cells_must_be_free:
  fixes a :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a::field"
  assumes a: "mirrors 2 (unmarked 2 2 (\<lambda>_. 0)) (\<lambda>(r, i). (1 - r, i)) a"
    and marks: "\<And>r k. r < 2 \<Longrightarrow> a r 0 k = 0"
    and rik: "r < 2" "i < 2" "k < 2"
  shows "a r i k = 0"
proof -
  have "a r 1 0 = - a r 0 1" and "a r 0 0 = 0" and "a r 1 1 = 0"
    using a unfolding mirrors_def by blast+
  moreover have "a r 0 1 = 0"
    using marks rik(1) by blast
  moreover have "i = 0 \<or> i = 1" "k = 0 \<or> k = 1"
    using rik(2,3) by auto
  ultimately show ?thesis
    by auto
qed

end
