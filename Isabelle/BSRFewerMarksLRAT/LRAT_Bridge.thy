(*  Title:      LRAT_Bridge.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    A checker of LRAT proofs written in HOL, with its soundness theorem.
*)

theory LRAT_Bridge
  imports Main "HOL-Library.Mapping" "HOL-Library.RBT_Mapping"
begin

section \<open>Clauses, formulas and their semantics\<close>

text \<open>Literals are nonzero integers in DIMACS style: \<open>v\<close> is the variable \<open>v\<close>, \<open>-v\<close> its negation.
  An assignment is a predicate on variables.\<close>

type_synonym lit = int
type_synonym clause = "int list"
type_synonym cnf = "clause list"

definition lit_sem :: "(nat \<Rightarrow> bool) \<Rightarrow> lit \<Rightarrow> bool" where
  "lit_sem \<sigma> l = (if 0 < l then \<sigma> (nat l) else \<not> \<sigma> (nat (- l)))"

definition clause_sem :: "(nat \<Rightarrow> bool) \<Rightarrow> clause \<Rightarrow> bool" where
  "clause_sem \<sigma> C = (\<exists>l\<in>set C. lit_sem \<sigma> l)"

definition cnf_sem :: "(nat \<Rightarrow> bool) \<Rightarrow> cnf \<Rightarrow> bool" where
  "cnf_sem \<sigma> F = (\<forall>C\<in>set F. clause_sem \<sigma> C)"

definition satisfiable :: "cnf \<Rightarrow> bool" where
  "satisfiable F = (\<exists>\<sigma>. cnf_sem \<sigma> F)"

definition wf_clause :: "clause \<Rightarrow> bool" where
  "wf_clause C = (0 \<notin> set C)"

lemma lit_sem_neg: "l \<noteq> 0 \<Longrightarrow> lit_sem \<sigma> (- l) = (\<not> lit_sem \<sigma> l)"
  unfolding lit_sem_def by auto

section \<open>Reverse unit propagation along the hints of an LRAT step\<close>

text \<open>\<open>A\<close> is the list of literals currently assumed true. A hint clause is reduced by removing the
  literals whose negation is in \<open>A\<close>; if nothing is left we have a conflict, if exactly one literal is
  left it becomes a new unit, otherwise the step is rejected.\<close>

fun rup :: "(nat, clause) mapping \<Rightarrow> lit list \<Rightarrow> nat list \<Rightarrow> bool" where
  "rup db A [] = False"
| "rup db A (h # hs) =
     (case Mapping.lookup db h of
        None \<Rightarrow> False
      | Some D \<Rightarrow>
          (case filter (\<lambda>l. - l \<notin> set A) D of
             [] \<Rightarrow> True
           | [l] \<Rightarrow> rup db (l # A) hs
           | _ \<Rightarrow> False))"

definition db_sem :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat, clause) mapping \<Rightarrow> bool" where
  "db_sem \<sigma> db = (\<forall>i D. Mapping.lookup db i = Some D \<longrightarrow> clause_sem \<sigma> D)"

lemma rup_sound:
  assumes "rup db A hs" "db_sem \<sigma> db" "\<forall>l\<in>set A. lit_sem \<sigma> l" "\<forall>l\<in>set A. l \<noteq> 0"
    "\<forall>i D. Mapping.lookup db i = Some D \<longrightarrow> wf_clause D"
  shows False
  using assms
proof (induction db A hs rule: rup.induct)
  case (1 db A)
  then show ?case by simp
next
  case (2 db A h hs)
  note r0 = "2.prems"(1) and dbs = "2.prems"(2) and litA = "2.prems"(3) and nzA = "2.prems"(4)
    and wfdb = "2.prems"(5)
  obtain D where D: "Mapping.lookup db h = Some D"
    using r0 by (cases "Mapping.lookup db h") auto
  have satD: "clause_sem \<sigma> D" using dbs D unfolding db_sem_def by blast
  have wfD: "0 \<notin> set D" using wfdb D unfolding wf_clause_def by blast
  have falsified: "\<not> lit_sem \<sigma> l" if "l \<in> set D" "- l \<in> set A" for l
  proof -
    have "lit_sem \<sigma> (- l)" using litA that(2) by blast
    moreover have "l \<noteq> 0" using wfD that(1) by auto
    ultimately show ?thesis using lit_sem_neg by blast
  qed
  obtain l where l: "l \<in> set D" "lit_sem \<sigma> l"
    using satD unfolding clause_sem_def by blast
  then have lin: "l \<in> set (filter (\<lambda>l. - l \<notin> set A) D)"
    using falsified by auto
  show ?case
  proof (cases "filter (\<lambda>l. - l \<notin> set A) D")
    case Nil
    then show ?thesis using lin by simp
  next
    case (Cons m ms)
    note fm = Cons
    show ?thesis
    proof (cases ms)
      case Nil
      have "m = l" using lin fm Nil by simp
      have r: "rup db (m # A) hs" using r0 D fm Nil by simp
      have a1: "\<forall>x\<in>set (m # A). lit_sem \<sigma> x" using litA l(2) \<open>m = l\<close> by simp
      have "m \<in> set (filter (\<lambda>l. - l \<notin> set A) D)" using fm by simp
      then have "m \<noteq> 0" using wfD by auto
      then have a2: "\<forall>x\<in>set (m # A). x \<noteq> 0" using nzA by simp
      show ?thesis using 2(1) D fm Nil r dbs a1 a2 wfdb by blast
    next
      case (Cons m' ms')
      then show ?thesis using r0 D fm by simp
    qed
  qed
qed

section \<open>LRAT proofs (RUP steps only) and the checker\<close>

datatype step = Add nat clause "nat list" | Del "nat list"
  | RatAdd nat clause "nat list" "(nat \<times> nat list) list"
    \<comment> \<open>improvement 5: a RAT step on the pivot \<open>hd C\<close>; for every clause \<open>D\<close> of the database that
       contains the negated pivot, a group (id of \<open>D\<close>, RUP hints for the resolvent)\<close>

definition rup_clause :: "(nat, clause) mapping \<Rightarrow> clause \<Rightarrow> nat list \<Rightarrow> bool" where
  "rup_clause db C hs = (wf_clause C \<and> rup db (map uminus C) hs)"

definition tautology :: "clause \<Rightarrow> bool" where
  "tautology R = (\<exists>x\<in>set R. - x \<in> set R)"

definition rat_clause :: "(nat, clause) mapping \<Rightarrow> clause \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> bool" where
  "rat_clause db C hs gs =
     (wf_clause C \<and> C \<noteq> [] \<and>
      (rup db (map uminus C) hs \<or>
       list_all (\<lambda>j. case Mapping.lookup db j of None \<Rightarrow> True | Some D \<Rightarrow>
          (- hd C \<in> set D \<longrightarrow>
             (let R = C @ filter (\<lambda>x. x \<noteq> - hd C) D in
              tautology R \<or> (case map_of gs j of None \<Rightarrow> False | Some hj \<Rightarrow> rup db (map uminus R) hj))))
         (Mapping.ordered_keys db)))"

text \<open>The checker returns \<open>True\<close> as soon as the empty clause has been derived.\<close>

fun check :: "(nat, clause) mapping \<Rightarrow> step list \<Rightarrow> bool" where
  "check db [] = False"
| "check db (Add i C hs # ps) =
     (rup_clause db C hs \<and> (C = [] \<or> check (Mapping.update i C db) ps))"
| "check db (Del is # ps) = check (fold Mapping.delete is db) ps"
| "check db (RatAdd i C hs gs # ps) = (rat_clause db C hs gs \<and> check (Mapping.update i C db) ps)"

definition load :: "cnf \<Rightarrow> (nat, clause) mapping" where
  "load F = fold (\<lambda>(i, C) m. Mapping.update i C m) (zip [1..<Suc (length F)] F) Mapping.empty"

definition lrat_check :: "cnf \<Rightarrow> step list \<Rightarrow> bool" where
  "lrat_check F P = (list_all wf_clause F \<and> check (load F) P)"

section \<open>Soundness\<close>

definition db_wf :: "(nat, clause) mapping \<Rightarrow> bool" where
  "db_wf db = (\<forall>i D. Mapping.lookup db i = Some D \<longrightarrow> wf_clause D)"

lemma rup_clause_sound:
  assumes "rup_clause db C hs" "db_sem \<sigma> db" "db_wf db"
  shows "clause_sem \<sigma> C"
proof (rule ccontr)
  assume nC: "\<not> clause_sem \<sigma> C"
  have wf: "0 \<notin> set C" using assms(1) unfolding rup_clause_def wf_clause_def by simp
  have neg: "\<forall>l\<in>set (map uminus C). lit_sem \<sigma> l"
  proof
    fix l assume "l \<in> set (map uminus C)"
    then obtain m where m: "m \<in> set C" "l = - m" by auto
    have "m \<noteq> 0" using wf m(1) by auto
    moreover have "\<not> lit_sem \<sigma> m" using nC m(1) unfolding clause_sem_def by blast
    ultimately show "lit_sem \<sigma> l" using m(2) lit_sem_neg[where l = m and \<sigma> = \<sigma>] by simp
  qed
  have nz: "\<forall>l\<in>set (map uminus C). l \<noteq> 0" using wf by auto
  have r: "rup db (map uminus C) hs" using assms(1) unfolding rup_clause_def by simp
  have w: "\<forall>i D. Mapping.lookup db i = Some D \<longrightarrow> wf_clause D" using assms(3) unfolding db_wf_def .
  show False using rup_sound[OF r assms(2) neg nz w] .
qed

lemma db_sem_update: "db_sem \<sigma> db \<Longrightarrow> clause_sem \<sigma> C \<Longrightarrow> db_sem \<sigma> (Mapping.update i C db)"
  unfolding db_sem_def by (auto simp: lookup_update' split: if_splits)

lemma db_wf_update: "db_wf db \<Longrightarrow> wf_clause C \<Longrightarrow> db_wf (Mapping.update i C db)"
  unfolding db_wf_def by (auto simp: lookup_update' split: if_splits)

lemma db_sem_delete1: "db_sem \<sigma> db \<Longrightarrow> db_sem \<sigma> (Mapping.delete x db)"
  unfolding db_sem_def by (metis lookup_delete lookup_delete_neq option.distinct(1))

lemma db_wf_delete1: "db_wf db \<Longrightarrow> db_wf (Mapping.delete x db)"
  unfolding db_wf_def by (metis lookup_delete lookup_delete_neq option.distinct(1))

lemma db_sem_delete: "db_sem \<sigma> db \<Longrightarrow> db_sem \<sigma> (fold Mapping.delete is db)"
  by (induction "is" arbitrary: db) (simp_all add: db_sem_delete1)

lemma db_wf_delete: "db_wf db \<Longrightarrow> db_wf (fold Mapping.delete is db)"
  by (induction "is" arbitrary: db) (simp_all add: db_wf_delete1)

subsection \<open>RAT steps (improvement 5)\<close>

definition db_fin :: "(nat, clause) mapping \<Rightarrow> bool" where
  "db_fin db = finite (Mapping.keys db)"

lemma lit_sem_upd: "m \<noteq> 0 \<Longrightarrow> nat \<bar>m\<bar> \<noteq> v \<Longrightarrow> lit_sem (\<sigma>(v := b)) m = lit_sem \<sigma> m"
  unfolding lit_sem_def by (auto simp: abs_if split: if_splits)

lemma same_var: "m \<noteq> 0 \<Longrightarrow> l \<noteq> 0 \<Longrightarrow> nat \<bar>m\<bar> = nat \<bar>l\<bar> \<Longrightarrow> m = l \<or> m = - l"
  by (auto simp: abs_if split: if_splits)

lemma lit_sem_pivot: "l \<noteq> 0 \<Longrightarrow> lit_sem (\<sigma>(nat \<bar>l\<bar> := (0 < l))) l"
  unfolding lit_sem_def by (auto simp: abs_if)

lemma taut_sem: "tautology R \<Longrightarrow> 0 \<notin> set R \<Longrightarrow> clause_sem \<sigma> R"
  unfolding tautology_def clause_sem_def by (metis lit_sem_neg)

lemma rup_imp_clause:
  "rup db (map uminus R) h \<Longrightarrow> wf_clause R \<Longrightarrow> db_sem \<sigma> db \<Longrightarrow> db_wf db \<Longrightarrow> clause_sem \<sigma> R"
  using rup_clause_sound unfolding rup_clause_def by blast

text \<open>If \<open>\<sigma>\<close> satisfies the database and the RAT condition holds, then \<open>\<sigma>\<close> or \<open>\<sigma>\<close> with the pivot made true
  satisfies the database and the new clause: satisfiability is preserved (not implication).\<close>

lemma rat_sound:
  assumes rat: "rat_clause db C hs gs" and s: "db_sem \<sigma> db" and w: "db_wf db" and fin: "db_fin db"
  shows "\<exists>\<sigma>'. db_sem \<sigma>' db \<and> clause_sem \<sigma>' C"
proof (cases "clause_sem \<sigma> C")
  case True
  then show ?thesis using s by blast
next
  case nC: False
  have wfC: "wf_clause C" and ne: "C \<noteq> []" using rat unfolding rat_clause_def by auto
  have not_rup: "\<not> rup db (map uminus C) hs"
    using nC rup_imp_clause[OF _ wfC s w] by blast
  define l where "l = hd C"
  have lC: "l \<in> set C" using ne unfolding l_def by simp
  have l0: "l \<noteq> 0" using lC wfC unfolding wf_clause_def by auto
  define \<sigma>' where "\<sigma>' = \<sigma>(nat \<bar>l\<bar> := (0 < l))"
  have all: "list_all (\<lambda>j. case Mapping.lookup db j of None \<Rightarrow> True | Some D \<Rightarrow>
          (- l \<in> set D \<longrightarrow>
             (let R = C @ filter (\<lambda>x. x \<noteq> - l) D in
              tautology R \<or> (case map_of gs j of None \<Rightarrow> False | Some hj \<Rightarrow> rup db (map uminus R) hj))))
         (Mapping.ordered_keys db)"
    using rat not_rup unfolding rat_clause_def l_def by auto
  have sC': "clause_sem \<sigma>' C"
    using lC lit_sem_pivot[OF l0] unfolding clause_sem_def \<sigma>'_def by blast
  have "db_sem \<sigma>' db"
    unfolding db_sem_def
  proof (intro allI impI)
    fix j D assume look: "Mapping.lookup db j = Some D"
    have wfD: "0 \<notin> set D" using w look unfolding db_wf_def wf_clause_def by blast
    have sD: "clause_sem \<sigma> D" using s look unfolding db_sem_def by blast
    have jk: "j \<in> set (Mapping.ordered_keys db)"
      using look fin unfolding db_fin_def by (auto simp: Mapping.keys_dom_lookup)
    show "clause_sem \<sigma>' D"
    proof (cases "- l \<in> set D")
      case True
      define R where "R = C @ filter (\<lambda>x. x \<noteq> - l) D"
      have wfR: "wf_clause R" using wfC wfD unfolding R_def wf_clause_def by auto
      have cond: "tautology R \<or> (case map_of gs j of None \<Rightarrow> False | Some hj \<Rightarrow> rup db (map uminus R) hj)"
        using all jk look True unfolding list_all_iff R_def by (auto simp: Let_def)
      have sR: "clause_sem \<sigma> R"
      proof (cases "tautology R")
        case True
        then show ?thesis using taut_sem wfR unfolding wf_clause_def by blast
      next
        case False
        then obtain hj where "rup db (map uminus R) hj" using cond by (auto split: option.splits)
        then show ?thesis using rup_imp_clause wfR s w by blast
      qed
      then obtain m where m: "m \<in> set D" "m \<noteq> - l" "lit_sem \<sigma> m"
        using nC unfolding R_def clause_sem_def by auto
      have "m \<noteq> l" using m(3) lC nC unfolding clause_sem_def by blast
      moreover have "m \<noteq> 0" using m(1) wfD by auto
      ultimately have "nat \<bar>m\<bar> \<noteq> nat \<bar>l\<bar>" using same_var l0 m(2) by blast
      then have "lit_sem \<sigma>' m" using m(3) lit_sem_upd \<open>m \<noteq> 0\<close> unfolding \<sigma>'_def by blast
      then show ?thesis using m(1) unfolding clause_sem_def by blast
    next
      case False
      obtain m where m: "m \<in> set D" "lit_sem \<sigma> m" using sD unfolding clause_sem_def by blast
      have m0: "m \<noteq> 0" using m(1) wfD by auto
      show ?thesis
      proof (cases "nat \<bar>m\<bar> = nat \<bar>l\<bar>")
        case True
        then have "m = l" using same_var[OF m0 l0] False m(1) by blast
        then show ?thesis using m(1) lit_sem_pivot[OF l0] unfolding clause_sem_def \<sigma>'_def by blast
      next
        case False
        then have "lit_sem \<sigma>' m" using m(2) lit_sem_upd[OF m0] unfolding \<sigma>'_def by blast
        then show ?thesis using m(1) unfolding clause_sem_def by blast
      qed
    qed
  qed
  then show ?thesis using sC' by blast
qed

lemma db_fin_update: "db_fin db \<Longrightarrow> db_fin (Mapping.update i C db)"
  unfolding db_fin_def by simp

lemma db_fin_delete: "db_fin db \<Longrightarrow> db_fin (fold Mapping.delete is db)"
  by (induction "is" arbitrary: db) (simp_all add: db_fin_def)

lemma check_sound:
  assumes "check db P" "db_sem \<sigma> db" "db_wf db" "db_fin db"
  shows False
  using assms
proof (induction db P arbitrary: \<sigma> rule: check.induct)
  case (1 db)
  then show ?case by simp
next
  case (2 db i C hs ps)
  have r: "rup_clause db C hs" using 2(2) by simp
  have sC: "clause_sem \<sigma> C" using rup_clause_sound[OF r 2(3,4)] .
  show ?case
  proof (cases "C = []")
    case True
    then show ?thesis using sC unfolding clause_sem_def by simp
  next
    case False
    have "check (Mapping.update i C db) ps" using 2(2) False by simp
    moreover have "wf_clause C" using r unfolding rup_clause_def by simp
    ultimately show ?thesis
      using 2(1) r False db_sem_update[OF 2(3) sC] db_wf_update[OF 2(4)] db_fin_update[OF 2(5)] by blast
  qed
next
  case (3 db "is" ps)
  have "check (fold Mapping.delete is db) ps" using 3(2) by simp
  then show ?case using 3(1) db_sem_delete[OF 3(3)] db_wf_delete[OF 3(4)] db_fin_delete[OF 3(5)] by blast
next
  case (4 db i C hs gs ps)
  have rat: "rat_clause db C hs gs" and rest: "check (Mapping.update i C db) ps" using 4(2) by simp_all
  obtain \<sigma>' where s': "db_sem \<sigma>' db" "clause_sem \<sigma>' C" using rat_sound[OF rat 4(3,4,5)] by blast
  have "wf_clause C" using rat unfolding rat_clause_def by simp
  then show ?case
    using 4(1)[OF rest] db_sem_update[OF s'] db_wf_update[OF 4(4)] db_fin_update[OF 4(5)] by blast
qed

lemma fold_update_lookup:
  "Mapping.lookup (fold (\<lambda>(i, C) m. Mapping.update i C m) xs m) i = Some D \<Longrightarrow>
     Mapping.lookup m i = Some D \<or> D \<in> snd ` set xs"
proof (induction xs arbitrary: m)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  obtain a b where x: "x = (a, b)" by (cases x)
  have "Mapping.lookup (Mapping.update a b m) i = Some D \<or> D \<in> snd ` set xs"
    using Cons.IH Cons.prems x by simp
  then show ?case using x by (auto simp: lookup_update' split: if_splits)
qed

lemma load_lookup: "Mapping.lookup (load F) i = Some D \<Longrightarrow> D \<in> set F"
proof -
  assume a: "Mapping.lookup (load F) i = Some D"
  have "D \<in> snd ` set (zip [1..<Suc (length F)] F)"
    using fold_update_lookup[OF a[unfolded load_def]] by simp
  then show ?thesis by (metis imageE prod.collapse set_zip_rightD)
qed

theorem lrat_check_sound:
  assumes "lrat_check F P"
  shows "\<not> satisfiable F"
proof
  assume "satisfiable F"
  then obtain \<sigma> where s: "cnf_sem \<sigma> F" unfolding satisfiable_def by blast
  have wf: "list_all wf_clause F" "check (load F) P" using assms unfolding lrat_check_def by auto
  have "db_sem \<sigma> (load F)" using s load_lookup unfolding db_sem_def cnf_sem_def by blast
  moreover have "db_wf (load F)" using wf(1) load_lookup unfolding db_wf_def list_all_iff by blast
  moreover have "db_fin (load F)"
  proof -
    have "finite (Mapping.keys m) \<Longrightarrow> finite (Mapping.keys (fold (\<lambda>(i, C) m. Mapping.update i C m) xs m))"
      for xs and m :: "(nat, clause) mapping"
      by (induction xs arbitrary: m) auto
    then show ?thesis unfolding db_fin_def load_def by simp
  qed
  ultimately show False using check_sound[OF wf(2)] by blast
qed

end
