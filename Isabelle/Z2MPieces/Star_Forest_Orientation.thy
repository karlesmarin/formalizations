(*  Title:      Star_Forest_Orientation.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    A finite set of edges has a main-endpoint choice (distinct mains, no main is a secondary elsewhere)
    iff every edge has an endpoint of degree 1.
*)

theory Star_Forest_Orientation
  imports "HOL-Analysis.Analysis"
begin

definition deg :: "'a set set \<Rightarrow> 'a \<Rightarrow> nat"
  where "deg F v = card {e \<in> F. v \<in> e}"

text \<open>A main function chooses an endpoint of each edge; the other endpoint is the secondary one.
  Condition (c): if the main endpoint of e lies on a different edge e', it is also the main endpoint
  of e' (it would otherwise be secondary there). Together with injectivity (b) this is impossible.\<close>

definition good_main :: "'a set set \<Rightarrow> ('a set \<Rightarrow> 'a) \<Rightarrow> bool"
  where "good_main F main \<longleftrightarrow>
    (\<forall>e\<in>F. main e \<in> e) \<and> inj_on main F
    \<and> (\<forall>e\<in>F. \<forall>e'\<in>F. e \<noteq> e' \<longrightarrow> main e \<in> e' \<longrightarrow> main e = main e')"

lemma deg_one_unique:
  assumes "deg F v = 1" "v \<in> e1" "v \<in> e2" "e1 \<in> F" "e2 \<in> F"
  shows "e1 = e2"
proof -
  from assms(1) have "card {e \<in> F. v \<in> e} = 1" unfolding deg_def by simp
  then obtain x where x: "{e \<in> F. v \<in> e} = {x}" by (rule card_1_singletonE)
  have "e1 \<in> {e \<in> F. v \<in> e}" "e2 \<in> {e \<in> F. v \<in> e}" using assms by simp_all
  with x show ?thesis by simp
qed

theorem star_forest_orientation:
  assumes fin: "finite F" and two: "\<forall>e\<in>F. card e = 2"
  shows "(\<exists>main. good_main F main) \<longleftrightarrow> (\<forall>e\<in>F. \<exists>v\<in>e. deg F v = 1)"
proof
  assume "\<exists>main. good_main F main"
  then obtain main where g: "good_main F main" by blast
  show "\<forall>e\<in>F. \<exists>v\<in>e. deg F v = 1"
  proof
    fix e assume e: "e \<in> F"
    show "\<exists>v\<in>e. deg F v = 1"
    proof (rule ccontr)
      assume no: "\<not> (\<exists>v\<in>e. deg F v = 1)"
      let ?p = "main e"
      have p: "?p \<in> e" using g e unfolding good_main_def by blast
      have "\<exists>e'\<in>F. e' \<noteq> e \<and> ?p \<in> e'"
      proof (rule ccontr)
        assume "\<not> ?thesis"
        then have sub: "{e'\<in>F. ?p \<in> e'} \<subseteq> {e}" by auto
        have "e \<in> {e'\<in>F. ?p \<in> e'}" using e p by simp
        then have "{e'\<in>F. ?p \<in> e'} = {e}" using sub by auto
        then have "deg F ?p = 1" unfolding deg_def by simp
        then show False using no p by blast
      qed
      then obtain e' where e': "e' \<in> F" "e' \<noteq> e" "?p \<in> e'" by blast
      from g e e' have "main e = main e'" unfolding good_main_def by blast
      with g e e'(1,2) show False unfolding good_main_def inj_on_def by blast
    qed
  qed
next
  assume h: "\<forall>e\<in>F. \<exists>v\<in>e. deg F v = 1"
  define main where "main e = (SOME v. v \<in> e \<and> deg F v = 1)" for e
  have m: "main e \<in> e \<and> deg F (main e) = 1" if "e \<in> F" for e
  proof -
    from h that obtain v where "v \<in> e \<and> deg F v = 1" by blast
    then have "\<exists>v. v \<in> e \<and> deg F v = 1" by blast
    then have "(SOME v. v \<in> e \<and> deg F v = 1) \<in> e \<and> deg F (SOME v. v \<in> e \<and> deg F v = 1) = 1"
      by (rule someI_ex)
    then show ?thesis unfolding main_def .
  qed
  have "good_main F main"
    unfolding good_main_def
  proof (intro conjI ballI)
    fix e assume "e \<in> F" then show "main e \<in> e" using m by blast
  next
    show "inj_on main F"
    proof (rule inj_onI)
      fix e1 e2 assume e: "e1 \<in> F" "e2 \<in> F" "main e1 = main e2"
      have a: "main e1 \<in> e1" and b: "deg F (main e1) = 1" using m e(1) by simp_all
      have "main e2 \<in> e2" using m e(2) by simp
      then have c: "main e1 \<in> e2" using e(3) by simp
      show "e1 = e2" by (rule deg_one_unique[OF b a c e(1) e(2)])
    qed
  next
    fix e e' assume e: "e \<in> F" "e' \<in> F"
    show "e \<noteq> e' \<longrightarrow> main e \<in> e' \<longrightarrow> main e = main e'"
      using deg_one_unique[of F "main e" e e'] m e by blast
  qed
  then show "\<exists>main. good_main F main" by blast
qed

end
