(*  Title:      Z2M64_Corollary.thy
    Author:     Carles Marin
*)

theory Z2M64_Corollary
  imports Z2M64_Combinatorics
begin

text \<open>"z_2M(6,4) = 16 is a corollary of z_2M(5,4) = 13": the combinatorial core. The 5 x 4 result is
an explicit ASSUMPTION of the final theorem (the predicate @{text claim_5x4}), not an axiom.\<close>

section \<open>Definitions\<close>

text \<open>An item is a set of one or two cells: @{text "{c}"} is a single (a 1-edge), @{text "{c, d}"} a
2-edge. Its form at the point p = (x, y) is the sum of x_i y_j over its cells.\<close>

definition form :: "(nat \<times> nat) set \<Rightarrow> (nat \<Rightarrow> real) \<times> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "form s p = (\<Sum>c\<in>s. fst p (fst c) * snd p (snd c))"

definition items :: "(nat \<times> nat) set \<Rightarrow> (nat \<times> nat) set set \<Rightarrow> (nat \<times> nat) set set" where
  "items E1 E2 = (\<lambda>c. {c}) ` E1 \<union> E2"

text \<open>Reducible, in the (weaker, Qi-Yu) sense used by the Gram and subgrid certificates: the sum of
the squares of the forms of the display equals a sum of strictly fewer squares of real bilinear
forms of the m x 4 grid, i.e. of arbitrary forms @{text "sum_c N c * x_i * y_j"} in the cells
c = (i, j) of the grid (NOT necessarily linear combinations of the display's forms).\<close>

definition bil :: "nat \<Rightarrow> (nat \<times> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<times> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "bil m N p = (\<Sum>c\<in>cells m. N c * fst p (fst c) * snd p (snd c))"

definition red :: "nat \<Rightarrow> (nat \<times> nat) set set \<Rightarrow> bool" where
  "red m F \<longleftrightarrow> (\<exists>Ns. length Ns < card F \<and>
      (\<forall>p. (\<Sum>s\<in>F. (form s p)\<^sup>2) = sum_list (map (\<lambda>N. (bil m N p)\<^sup>2) Ns)))"

definition reducible :: "nat \<Rightarrow> (nat \<times> nat) set \<Rightarrow> (nat \<times> nat) set set \<Rightarrow> bool" where
  "reducible m E1 E2 \<longleftrightarrow> red m (items E1 E2)"

text \<open>(S_M): the 2-edges form a star forest, i.e. every 2-edge has a cell lying in no other 2-edge.
Only the following is used: the property is inherited by any subfamily of 2-edges.\<close>

definition sm :: "(nat \<times> nat) set set \<Rightarrow> bool" where
  "sm E2 \<longleftrightarrow> (\<forall>e\<in>E2. \<exists>c\<in>e. \<forall>f\<in>E2. c \<in> f \<longrightarrow> f = e)"

definition disp :: "nat \<Rightarrow> (nat \<times> nat) set \<Rightarrow> (nat \<times> nat) set set \<Rightarrow> bool" where
  "disp m E1 E2 \<longleftrightarrow> E1 \<subseteq> cells m \<and> (\<forall>e\<in>E2. card e = 2 \<and> e \<subseteq> cells m \<and> e \<inter> E1 = {})"

definition claim_5x4 :: bool where
  "claim_5x4 \<longleftrightarrow> (\<forall>E1 E2. disp 5 E1 E2 \<longrightarrow> card E1 = 10 \<longrightarrow> c4free E1 \<longrightarrow> sm E2
      \<longrightarrow> 4 \<le> card E2 \<longrightarrow> reducible 5 E1 E2)"

definition claim_6x4 :: bool where
  "claim_6x4 \<longleftrightarrow> (\<forall>E1 E2. disp 6 E1 E2 \<longrightarrow> card E1 = 12 \<longrightarrow> c4free E1 \<longrightarrow> sm E2
      \<longrightarrow> card E2 = 5 \<longrightarrow> reducible 6 E1 E2)"

lemma finite_cells: "finite (cells m)" unfolding cells_def by simp

lemma disp_finite:
  assumes "disp m E1 E2"
  shows "finite E1" and "finite E2"
proof -
  have s1: "E1 \<subseteq> cells m" using assms unfolding disp_def by simp
  show "finite E1" by (rule finite_subset[OF s1 finite_cells])
  have s2: "E2 \<subseteq> Pow (cells m)" using assms unfolding disp_def by auto
  have fp: "finite (Pow (cells m))" using finite_cells by simp
  show "finite E2" by (rule finite_subset[OF s2 fp])
qed

section \<open>Heredity for the weaker notion\<close>

text \<open>Keep the other squares: each form of the display is itself a bilinear form of the grid.\<close>

lemma items_sub:
  assumes "disp m E1 E2" and "s \<in> items E1 E2"
  shows "s \<subseteq> cells m"
proof -
  have e1: "E1 \<subseteq> cells m" using assms(1) unfolding disp_def by simp
  have e2: "\<And>e. e \<in> E2 \<Longrightarrow> e \<subseteq> cells m" using assms(1) unfolding disp_def by blast
  show ?thesis using assms(2) e1 e2 unfolding items_def by auto
qed

lemma form_as_bil:
  assumes "s \<subseteq> cells m"
  shows "form s p = bil m (\<lambda>c. if c \<in> s then 1 else 0) p"
proof -
  have "bil m (\<lambda>c. if c \<in> s then 1 else 0) p
      = (\<Sum>c\<in>cells m. if c \<in> s then fst p (fst c) * snd p (snd c) else 0)"
    unfolding bil_def by (intro sum.cong refl) simp
  also have "\<dots> = (\<Sum>c\<in>cells m \<inter> s. fst p (fst c) * snd p (snd c))"
    by (rule sum.inter_restrict[symmetric]) (simp add: finite_cells)
  also have "cells m \<inter> s = s" using assms by auto
  finally show ?thesis unfolding form_def by simp
qed

lemma red_hered:
  assumes fin: "finite A" and sub: "S \<subseteq> A" and supp: "\<And>s. s \<in> A \<Longrightarrow> s \<subseteq> cells m"
    and r: "red m S"
  shows "red m A"
proof -
  obtain Ns where len: "length Ns < card S"
    and eq: "\<And>p. (\<Sum>s\<in>S. (form s p)\<^sup>2) = sum_list (map (\<lambda>N. (bil m N p)\<^sup>2) Ns)"
    using r unfolding red_def by blast
  have finD: "finite (A - S)" using fin by simp
  obtain l where l: "set l = A - S" "distinct l" using finite_distinct_list[OF finD] by blast
  define Nf :: "(nat \<times> nat) set \<Rightarrow> nat \<times> nat \<Rightarrow> real" where
    "Nf s = (\<lambda>c. if c \<in> s then 1 else 0)" for s
  have cl: "length l = card (A - S)" using l distinct_card[OF l(2)] by simp
  have cD: "card (A - S) = card A - card S" by (rule card_Diff_subset[OF finite_subset[OF sub fin] sub])
  have cle: "card S \<le> card A" by (rule card_mono[OF fin sub])
  have "length (Ns @ map Nf l) < card A" using len cl cD cle by simp
  moreover have "\<forall>p. (\<Sum>s\<in>A. (form s p)\<^sup>2) = sum_list (map (\<lambda>N. (bil m N p)\<^sup>2) (Ns @ map Nf l))"
  proof
    fix p
    have "(\<Sum>s\<in>A. (form s p)\<^sup>2) = (\<Sum>s\<in>A - S. (form s p)\<^sup>2) + (\<Sum>s\<in>S. (form s p)\<^sup>2)"
      by (rule sum.subset_diff[OF sub fin])
    also have "(\<Sum>s\<in>A - S. (form s p)\<^sup>2) = sum_list (map (\<lambda>s. (form s p)\<^sup>2) l)"
      using sum.distinct_set_conv_list[OF l(2), of "\<lambda>s. (form s p)\<^sup>2"] l(1) by simp
    also have "map (\<lambda>s. (form s p)\<^sup>2) l = map (\<lambda>N. (bil m N p)\<^sup>2) (map Nf l)"
    proof -
      have "map (\<lambda>N. (bil m N p)\<^sup>2) (map Nf l) = map (\<lambda>s. (bil m (Nf s) p)\<^sup>2) l"
        by (simp add: comp_def)
      moreover have "map (\<lambda>s. (form s p)\<^sup>2) l = map (\<lambda>s. (bil m (Nf s) p)\<^sup>2) l"
      proof (rule map_cong[OF refl])
        fix s assume "s \<in> set l"
        then have "s \<subseteq> cells m" using supp l(1) by auto
        then show "(form s p)\<^sup>2 = (bil m (Nf s) p)\<^sup>2"
          using form_as_bil[of s m p] unfolding Nf_def by simp
      qed
      ultimately show ?thesis by simp
    qed
    also have "(\<Sum>s\<in>S. (form s p)\<^sup>2) = sum_list (map (\<lambda>N. (bil m N p)\<^sup>2) Ns)" by (rule eq)
    finally show "(\<Sum>s\<in>A. (form s p)\<^sup>2) = sum_list (map (\<lambda>N. (bil m N p)\<^sup>2) (Ns @ map Nf l))"
      by simp
  qed
  ultimately show ?thesis unfolding red_def by blast
qed

section \<open>Renaming rows\<close>

definition rowmap :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<times> nat \<Rightarrow> nat \<times> nat" where
  "rowmap \<rho> c = (\<rho> (fst c), snd c)"

lemma inj_rowmap: "inj \<rho> \<Longrightarrow> inj (rowmap \<rho>)"
  unfolding rowmap_def inj_def by (auto simp: prod_eq_iff)

lemma sum_reindex_inj:
  assumes "inj_on h A"
  shows "(\<Sum>y\<in>h ` A. g y) = (\<Sum>x\<in>A. g (h x))"
  using sum.reindex[OF assms, of g] by (simp add: o_def)

lemma form_rowmap:
  assumes "inj \<rho>"
  shows "form (rowmap \<rho> ` s) p = form s (fst p \<circ> \<rho>, snd p)"
proof -
  have "form (rowmap \<rho> ` s) p = (\<Sum>c\<in>s. fst p (fst (rowmap \<rho> c)) * snd p (snd (rowmap \<rho> c)))"
    unfolding form_def by (subst sum_reindex_inj) (use inj_rowmap[OF assms] in \<open>auto simp: inj_on_def\<close>)
  also have "\<dots> = form s (fst p \<circ> \<rho>, snd p)" unfolding form_def rowmap_def by simp
  finally show ?thesis .
qed

lemma items_rowmap:
  "items (rowmap \<rho> ` E1) ((\<lambda>s. rowmap \<rho> ` s) ` E2) = (\<lambda>s. rowmap \<rho> ` s) ` items E1 E2"
  unfolding items_def by (auto simp: image_Un image_image)

section \<open>Deleting a row\<close>

definition rho :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "rho r i = (if i < r then i else Suc i)"
definition psi :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "psi r i = (if i < r then i else i - 1)"

lemma inj_rho: "inj (rho r)" unfolding rho_def inj_def by auto
lemma rho_ne: "rho r i \<noteq> r" unfolding rho_def by auto
lemma rho_psi: "i \<noteq> r \<Longrightarrow> rho r (psi r i) = i" unfolding rho_def psi_def by auto
lemma psi_rho: "psi r (rho r i) = i" unfolding rho_def psi_def by auto
lemma rho_lt: "i < 5 \<Longrightarrow> r < 6 \<Longrightarrow> rho r i < 6" unfolding rho_def by auto
lemma psi_lt: "i < 6 \<Longrightarrow> r < 6 \<Longrightarrow> i \<noteq> r \<Longrightarrow> psi r i < 5" unfolding psi_def by auto

text \<open>Deleting a row: a reduction of the five-row display on the 5 x 4 grid becomes a reduction of
its image on the 6 x 4 grid (the row r is given coefficient 0).\<close>

lemma cells_image:
  assumes "r < 6"
  shows "rowmap (rho r) ` cells 5 = {c \<in> cells 6. fst c \<noteq> r}"
proof
  show "rowmap (rho r) ` cells 5 \<subseteq> {c \<in> cells 6. fst c \<noteq> r}"
    unfolding rowmap_def cells_def using rho_lt[OF _ assms] rho_ne by auto
  show "{c \<in> cells 6. fst c \<noteq> r} \<subseteq> rowmap (rho r) ` cells 5"
  proof
    fix c assume c: "c \<in> {c \<in> cells 6. fst c \<noteq> r}"
    obtain i j where cij: "c = (i, j)" by (cases c)
    have ij: "i < 6" "j < 4" "i \<noteq> r" using c cij unfolding cells_def by auto
    have "(psi r i, j) \<in> cells 5" using ij assms psi_lt unfolding cells_def by auto
    moreover have "rowmap (rho r) (psi r i, j) = c" using cij ij rho_psi unfolding rowmap_def by auto
    ultimately have "rowmap (rho r) (psi r i, j) \<in> rowmap (rho r) ` cells 5" by (intro imageI)
    then show "c \<in> rowmap (rho r) ` cells 5" using \<open>rowmap (rho r) (psi r i, j) = c\<close> by simp
  qed
qed

lemma bil_relabel:
  assumes r: "r < 6"
  shows "bil 6 (\<lambda>c. if fst c = r then 0 else N (rowmap (psi r) c)) p
      = bil 5 N (fst p \<circ> rho r, snd p)"
proof -
  define g where "g c = (if fst c = r then 0 else N (rowmap (psi r) c)) * fst p (fst c) * snd p (snd c)" for c
  have "bil 6 (\<lambda>c. if fst c = r then 0 else N (rowmap (psi r) c)) p = (\<Sum>c\<in>cells 6. g c)"
    unfolding bil_def g_def by simp
  also have "\<dots> = (\<Sum>c\<in>{c \<in> cells 6. fst c \<noteq> r}. g c)"
    by (rule sum.mono_neutral_right) (use finite_cells[of 6] in \<open>auto simp: g_def\<close>)
  also have "\<dots> = (\<Sum>c\<in>rowmap (rho r) ` cells 5. g c)" using cells_image[OF r] by simp
  also have "\<dots> = (\<Sum>c\<in>cells 5. g (rowmap (rho r) c))"
    by (rule sum_reindex_inj) (use inj_rowmap[OF inj_rho] in \<open>auto simp: inj_on_def\<close>)
  also have "\<dots> = bil 5 N (fst p \<circ> rho r, snd p)"
    unfolding bil_def g_def by (intro sum.cong refl) (simp add: rowmap_def psi_rho rho_ne)
  finally show ?thesis .
qed

lemma red_relabel:
  assumes fin: "finite F" and r: "r < 6" and h: "red 5 F"
  shows "red 6 ((\<lambda>s. rowmap (rho r) ` s) ` F)"
proof -
  define im where "im s = rowmap (rho r) ` s" for s
  have inji: "inj im" unfolding im_def using inj_rowmap[OF inj_rho] by (simp add: inj_image_eq_iff inj_def)
  have cG: "card (im ` F) = card F" by (rule card_image) (rule inj_on_subset[OF inji subset_UNIV])
  obtain Ns where len: "length Ns < card F"
    and eq: "\<And>p. (\<Sum>s\<in>F. (form s p)\<^sup>2) = sum_list (map (\<lambda>N. (bil 5 N p)\<^sup>2) Ns)"
    using h unfolding red_def by blast
  define Nf :: "(nat \<times> nat \<Rightarrow> real) \<Rightarrow> nat \<times> nat \<Rightarrow> real" where
    "Nf N = (\<lambda>c. if fst c = r then 0 else N (rowmap (psi r) c))" for N
  have fm: "form (im s) p = form s (fst p \<circ> rho r, snd p)" for s p
    unfolding im_def by (rule form_rowmap[OF inj_rho])
  have "red 6 (im ` F)" unfolding red_def
  proof (rule exI[of _ "map Nf Ns"], intro conjI allI)
    show "length (map Nf Ns) < card (im ` F)" using len cG by simp
    fix p
    have "(\<Sum>t\<in>im ` F. (form t p)\<^sup>2) = (\<Sum>s\<in>F. (form (im s) p)\<^sup>2)"
      by (subst sum_reindex_inj) (use inji in \<open>auto simp: inj_def inj_on_def\<close>)
    also have "\<dots> = (\<Sum>s\<in>F. (form s (fst p \<circ> rho r, snd p))\<^sup>2)" using fm by simp
    also have "\<dots> = sum_list (map (\<lambda>N. (bil 5 N (fst p \<circ> rho r, snd p))\<^sup>2) Ns)" by (rule eq)
    also have "\<dots> = sum_list (map (\<lambda>N. (bil 6 (Nf N) p)\<^sup>2) Ns)"
      by (rule arg_cong[where f = sum_list], rule list.map_cong0)
         (simp add: Nf_def bil_relabel[OF r])
    finally show "(\<Sum>t\<in>im ` F. (form t p)\<^sup>2) = sum_list (map (\<lambda>N. (bil 6 N p)\<^sup>2) (map Nf Ns))"
      by (simp add: o_def)
  qed
  then show ?thesis unfolding im_def .
qed

text \<open>The display on five rows obtained by deleting row r (rows above r shift down).\<close>

definition E1d :: "nat \<Rightarrow> (nat \<times> nat) set \<Rightarrow> (nat \<times> nat) set" where
  "E1d r E1 = {c \<in> cells 5. rowmap (rho r) c \<in> E1}"

definition E2d :: "nat \<Rightarrow> (nat \<times> nat) set set \<Rightarrow> (nat \<times> nat) set set" where
  "E2d r E2 = {e. e \<subseteq> cells 5 \<and> card e = 2 \<and> rowmap (rho r) ` e \<in> E2}"

lemma image_E1d:
  assumes "E1 \<subseteq> cells 6" and "r < 6"
  shows "rowmap (rho r) ` E1d r E1 = {c \<in> E1. fst c \<noteq> r}"
proof
  show "rowmap (rho r) ` E1d r E1 \<subseteq> {c \<in> E1. fst c \<noteq> r}"
    unfolding E1d_def rowmap_def using rho_ne by auto
  show "{c \<in> E1. fst c \<noteq> r} \<subseteq> rowmap (rho r) ` E1d r E1"
  proof
    fix c assume c: "c \<in> {c \<in> E1. fst c \<noteq> r}"
    obtain i j where cij: "c = (i, j)" by (cases c)
    have ij: "i < 6" "j < 4" "i \<noteq> r" "(i, j) \<in> E1" using c cij assms(1) unfolding cells_def by auto
    have "(psi r i, j) \<in> E1d r E1"
      using ij assms(2) psi_lt rho_psi unfolding E1d_def cells_def rowmap_def by auto
    then show "c \<in> rowmap (rho r) ` E1d r E1"
      using cij ij rho_psi unfolding rowmap_def by (auto intro: image_eqI[of _ _ "(psi r i, j)"])
  qed
qed

lemma card_E1d:
  assumes sub: "E1 \<subseteq> cells 6" and r: "r < 6" and c4: "c4free E1" and card: "card E1 = 12"
  shows "card (E1d r E1) = 10"
proof -
  have fin: "finite E1" using sub finite_subset[OF _ finite_cells] by blast
  have "card (E1d r E1) = card (rowmap (rho r) ` E1d r E1)"
    by (rule card_image[symmetric]) (use inj_rowmap[OF inj_rho] in \<open>auto simp: inj_def inj_on_def\<close>)
  also have "\<dots> = card {c \<in> E1. fst c \<noteq> r}" using image_E1d[OF sub r] by simp
  finally have e: "card (E1d r E1) = card {c \<in> E1. fst c \<noteq> r}" .
  have rr: "card (row E1 r) = 2" by (rule rows_exactly_two[OF sub c4 card r])
  have "{c \<in> E1. fst c = r} = (\<lambda>j. (r, j)) ` row E1 r" unfolding row_def by auto
  then have "card {c \<in> E1. fst c = r} = 2" using rr by (simp add: card_image inj_on_def)
  moreover have "card E1 = card {c \<in> E1. fst c \<noteq> r} + card {c \<in> E1. fst c = r}"
  proof -
    have "E1 = {c \<in> E1. fst c \<noteq> r} \<union> {c \<in> E1. fst c = r}" by auto
    then have "card E1 = card ({c \<in> E1. fst c \<noteq> r} \<union> {c \<in> E1. fst c = r})" by simp
    also have "\<dots> = card {c \<in> E1. fst c \<noteq> r} + card {c \<in> E1. fst c = r}"
      by (rule card_Un_disjoint) (use fin in auto)
    finally show ?thesis .
  qed
  ultimately show ?thesis using e card by simp
qed

lemma c4free_E1d:
  assumes "c4free E1"
  shows "c4free (E1d r E1)"
  unfolding c4free_def
proof (intro allI impI)
  fix i i' j j'
  assume ne: "i \<noteq> i'" "j \<noteq> j'" and a: "(i, j) \<in> E1d r E1" "(i, j') \<in> E1d r E1"
    and b: "(i', j) \<in> E1d r E1" "(i', j') \<in> E1d r E1"
  have "(rho r i, j) \<in> E1" "(rho r i, j') \<in> E1" "(rho r i', j) \<in> E1" "(rho r i', j') \<in> E1"
    using a b unfolding E1d_def rowmap_def by auto
  moreover have "rho r i \<noteq> rho r i'" using ne inj_rho unfolding inj_def by blast
  ultimately show False using assms ne unfolding c4free_def by blast
qed

lemma sm_E2d:
  assumes "sm E2"
  shows "sm (E2d r E2)"
  unfolding sm_def
proof
  fix e assume e: "e \<in> E2d r E2"
  then have im: "rowmap (rho r) ` e \<in> E2" unfolding E2d_def by simp
  obtain d where d: "d \<in> rowmap (rho r) ` e" "\<forall>f\<in>E2. d \<in> f \<longrightarrow> f = rowmap (rho r) ` e"
    using assms im unfolding sm_def by blast
  obtain c where c: "c \<in> e" "d = rowmap (rho r) c" using d(1) by blast
  have "\<forall>f\<in>E2d r E2. c \<in> f \<longrightarrow> f = e"
  proof (intro ballI impI)
    fix f assume f: "f \<in> E2d r E2" and cf: "c \<in> f"
    have "rowmap (rho r) ` f \<in> E2" using f unfolding E2d_def by simp
    moreover have "d \<in> rowmap (rho r) ` f" using cf c(2) by blast
    ultimately have "rowmap (rho r) ` f = rowmap (rho r) ` e" using d(2) by blast
    then show "f = e" using inj_rowmap[OF inj_rho] by (simp add: inj_image_eq_iff)
  qed
  then show "\<exists>c\<in>e. \<forall>f\<in>E2d r E2. c \<in> f \<longrightarrow> f = e" using c(1) by blast
qed

lemma disp_d:
  assumes "disp 6 E1 E2"
  shows "disp 5 (E1d r E1) (E2d r E2)"
  unfolding disp_def
proof (rule conjI)
  show "E1d r E1 \<subseteq> cells 5" unfolding E1d_def by auto
next
  show "\<forall>e\<in>E2d r E2. card e = 2 \<and> e \<subseteq> cells 5 \<and> e \<inter> E1d r E1 = {}"
  proof (rule ballI)
  fix e assume e: "e \<in> E2d r E2"
  show "card e = 2 \<and> e \<subseteq> cells 5 \<and> e \<inter> E1d r E1 = {}"
  proof (intro conjI)
    show "card e = 2" and "e \<subseteq> cells 5" using e unfolding E2d_def by auto
    have im: "rowmap (rho r) ` e \<in> E2" using e unfolding E2d_def by simp
    show "e \<inter> E1d r E1 = {}"
    proof (rule ccontr)
      assume "e \<inter> E1d r E1 \<noteq> {}"
      then obtain c where "c \<in> e" "c \<in> E1d r E1" by blast
      then have a1: "rowmap (rho r) c \<in> rowmap (rho r) ` e" and a2: "rowmap (rho r) c \<in> E1"
        unfolding E1d_def by auto
      have all: "\<forall>e\<in>E2. card e = 2 \<and> e \<subseteq> cells 6 \<and> e \<inter> E1 = {}"
        using assms unfolding disp_def by (rule conjunct2)
      have "rowmap (rho r) ` e \<inter> E1 = {}" using bspec[OF all im] by (elim conjE)
      then show False using a1 a2 by blast
    qed
  qed
  qed
qed

lemma untouched_in_image:
  assumes dsp: "disp 6 E1 E2" and r: "r < 6"
  shows "E2 - touch E2 r \<subseteq> (\<lambda>s. rowmap (rho r) ` s) ` E2d r E2"
proof
  fix e assume e: "e \<in> E2 - touch E2 r"
  then have eE: "e \<in> E2" and nr: "\<forall>c\<in>e. fst c \<noteq> r" unfolding touch_def by auto
  have e6: "card e = 2" "e \<subseteq> cells 6" using dsp eE unfolding disp_def by auto
  have bk: "rowmap (rho r) (rowmap (psi r) c) = c" if "c \<in> e" for c
  proof -
    obtain i j where "c = (i, j)" by (cases c)
    then show ?thesis using nr that rho_psi unfolding rowmap_def by auto
  qed
  have inj: "inj_on (rowmap (psi r)) e" by (rule inj_on_inverseI[of e "rowmap (rho r)"]) (use bk in auto)
  have e5: "rowmap (psi r) ` e \<subseteq> cells 5"
  proof
    fix d assume "d \<in> rowmap (psi r) ` e"
    then obtain c where c: "c \<in> e" "d = rowmap (psi r) c" by blast
    obtain i j where cij: "c = (i, j)" by (cases c)
    have "i < 6" "j < 4" using c(1) e6(2) cij unfolding cells_def by auto
    moreover have "i \<noteq> r" using nr c(1) cij by auto
    ultimately show "d \<in> cells 5" using c(2) cij r psi_lt unfolding cells_def rowmap_def by auto
  qed
  have im: "rowmap (rho r) ` rowmap (psi r) ` e = e" using bk by (auto simp: image_image)
  have "rowmap (psi r) ` e \<in> E2d r E2"
    unfolding E2d_def using e5 im eE card_image[OF inj] e6(1) by simp
  then show "e \<in> (\<lambda>s. rowmap (rho r) ` s) ` E2d r E2" using im by blast
qed

lemma card_E2d:
  assumes dsp: "disp 6 E1 E2" and r: "r < 6" and tc: "card (touch E2 r) \<le> 1" and c5: "card E2 = 5"
  shows "4 \<le> card (E2d r E2)"
proof -
  have finE2: "finite E2" by (rule disp_finite[OF dsp])
  have finD: "finite (E2d r E2)"
  proof (rule finite_subset[of _ "Pow (cells 5)"])
    show "E2d r E2 \<subseteq> Pow (cells 5)" unfolding E2d_def by auto
  qed (simp add: finite_cells)
  have "card E2 - card (touch E2 r) \<le> card (E2 - touch E2 r)"
    by (rule diff_card_le_card_Diff) (unfold touch_def, use finE2 in \<open>auto simp: finite_subset\<close>)
  also have "\<dots> \<le> card ((\<lambda>s. rowmap (rho r) ` s) ` E2d r E2)"
    by (rule card_mono) (use untouched_in_image[OF dsp r] finD in auto)
  also have "\<dots> \<le> card (E2d r E2)" by (rule card_image_le[OF finD])
  finally show ?thesis using c5 tc by simp
qed

section \<open>The corollary\<close>

theorem corollary_6x4:
  assumes h5: "claim_5x4"
  shows "claim_6x4"
  unfolding claim_6x4_def
proof (intro allI impI)
  fix E1 E2
  assume dsp: "disp 6 E1 E2" and c12: "card E1 = 12" and c4: "c4free E1" and s: "sm E2"
    and c5: "card E2 = 5"
  have finE1: "finite E1" and finE2: "finite E2" by (rule disp_finite[OF dsp])+
  have sub: "E1 \<subseteq> cells 6" using dsp unfolding disp_def by simp
  have two: "\<And>e. e \<in> E2 \<Longrightarrow> card e = 2" using dsp unfolding disp_def by blast
  obtain r where r: "r < 6" and tr: "card (touch E2 r) \<le> 1"
    using some_row_touches_at_most_one[OF two c5] by blast
  define E1' where "E1' = E1d r E1"
  define E2' where "E2' = E2d r E2"
  have d5: "disp 5 E1' E2'" unfolding E1'_def E2'_def by (rule disp_d[OF dsp])
  have c10: "card E1' = 10" unfolding E1'_def by (rule card_E1d[OF sub r c4 c12])
  have c4': "c4free E1'" unfolding E1'_def by (rule c4free_E1d[OF c4])
  have s': "sm E2'" unfolding E2'_def by (rule sm_E2d[OF s])
  have c4e: "4 \<le> card E2'" unfolding E2'_def by (rule card_E2d[OF dsp r tr c5])
  have red': "reducible 5 E1' E2'" using h5 d5 c10 c4' s' c4e unfolding claim_5x4_def by blast
  have fin1: "finite E1'" and fin2: "finite E2'" by (rule disp_finite[OF d5])+
  define F where "F = items E1' E2'"
  have finF: "finite F" unfolding F_def items_def using fin1 fin2 by simp
  have rF: "red 5 F" using red' unfolding F_def reducible_def .
  have "red 6 ((\<lambda>s. rowmap (rho r) ` s) ` F)" by (rule red_relabel[OF finF r rF])
  then have rS: "red 6 (items (rowmap (rho r) ` E1') ((\<lambda>s. rowmap (rho r) ` s) ` E2'))"
    unfolding F_def by (simp add: items_rowmap)
  have s1: "rowmap (rho r) ` E1' \<subseteq> E1" using image_E1d[OF sub r] unfolding E1'_def by auto
  have s2: "(\<lambda>s. rowmap (rho r) ` s) ` E2' \<subseteq> E2" unfolding E2'_def E2d_def by auto
  have "reducible 6 E1 E2" unfolding reducible_def
  proof (rule red_hered[OF _ _ _ rS])
    show "finite (items E1 E2)" unfolding items_def using finE1 finE2 by simp
    show "items (rowmap (rho r) ` E1') ((\<lambda>s. rowmap (rho r) ` s) ` E2') \<subseteq> items E1 E2"
      unfolding items_def using s1 s2 by auto
    show "\<And>s. s \<in> items E1 E2 \<Longrightarrow> s \<subseteq> cells 6" by (rule items_sub[OF dsp])
  qed
  then show "reducible 6 E1 E2" .
qed

end
