(*  Title:      Fast_Run.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A faster way to check the steps of an elimination certificate.
*)

section \<open>A faster run of the certificate\<close>

theory Fast_Run
  imports "Bilinear_Squares_21k.Cross_Certificate"
begin

paragraph \<open>Idea.\<close>

text \<open>The simplifier is slow when a rule copies a long list, or keeps the table of all equations
under an abstraction, or chooses between two long results with \<open>if\<close>. So each step carries its own
equations, an unknown is coded by one number, equal unknowns are collected by merging, and every
choice is made by pattern matching. A successful fast run implies a successful run in the sense of
the certificate.\<close>

paragraph \<open>Scope.\<close>

text \<open>Only speed is gained. The certificate and what it proves are those of the imported theory.\<close>

paragraph \<open>Open.\<close>

text \<open>Nothing here is open.\<close>

subsection \<open>Coefficients and merging\<close>

text \<open>The coefficient of a key in a list. Reason: this is a definition.\<close>

definition co :: "'u \<Rightarrow> 'u linform \<Rightarrow> int" where
  "co v L = sum_list (map snd (filter (\<lambda>t. fst t = v) L))"

text \<open>The coefficient is the sum over the entries. Reason: definition, one entry at a time.\<close>

lemma co_Nil [simp]: "co v [] = 0"
  and co_Cons [simp]: "co v (t # L) = (if fst t = v then snd t else 0) + co v L"
  and co_append [simp]: "co v (K @ L) = co v K + co v L"
  by (simp_all add: co_def)

text \<open>Two lists are merged by their keys and equal keys are added. Reason: this is a definition;
the two comparisons are passed as arguments so that no \<open>if\<close> is needed.\<close>

function mrg :: "nat linform \<Rightarrow> nat linform \<Rightarrow> nat linform"
  and mrg_if :: "bool \<Rightarrow> bool \<Rightarrow> nat \<times> int \<Rightarrow> nat linform \<Rightarrow> nat \<times> int \<Rightarrow> nat linform \<Rightarrow> nat linform"
where
  "mrg [] ys = ys"
| "mrg (x # xs) [] = x # xs"
| "mrg (x # xs) (y # ys) = mrg_if (fst x < fst y) (fst y < fst x) x xs y ys"
| "mrg_if True q x xs y ys = x # mrg xs (y # ys)"
| "mrg_if False True x xs y ys = y # mrg (x # xs) ys"
| "mrg_if False False x xs y ys = (fst x, snd x + snd y) # mrg xs ys"
  by pat_completeness auto

termination
  by (relation "Wellfounded.measure (\<lambda>a. case a of Inl (xs, ys) \<Rightarrow> 2 * (length xs + length ys)
      | Inr (p, q, x, xs, y, ys) \<Rightarrow> 2 * (length xs + length ys) + 3)") auto

text \<open>Merging adds the coefficients. Reason: every entry is kept or added to the entry with the same
key.\<close>

lemma co_mrg_aux:
  "co k (mrg a b) = co k a + co k b"
  "p = (fst x < fst y) \<Longrightarrow> q = (fst y < fst x) \<Longrightarrow>
     co k (mrg_if p q x xs y ys) = co k (x # xs) + co k (y # ys)"
  by (induction a b and p q x xs y ys rule: mrg_mrg_if.induct) auto

text \<open>Neighbouring lists are merged. Reason: this is a definition.\<close>

fun pairs :: "nat linform list \<Rightarrow> nat linform list" where
  "pairs (a # b # r) = mrg a b # pairs r"
| "pairs [a] = [a]"
| "pairs [] = []"

text \<open>Merging in pairs does not make the list longer. Reason: induction.\<close>

lemma length_pairs: "length (pairs r) \<le> length r"
  by (induction r rule: pairs.induct) auto

text \<open>All lists are merged into one. Reason: this is a definition; it stops because each call has one list less.\<close>

function merge_all :: "nat linform list \<Rightarrow> nat linform" where
  "merge_all [] = []"
| "merge_all [a] = a"
| "merge_all (a # b # r) = merge_all (mrg a b # pairs r)"
  by pat_completeness auto

termination
  by (relation "Wellfounded.measure length") (auto intro: le_imp_less_Suc length_pairs)

text \<open>Merging in pairs keeps the total coefficient. Reason: merging adds coefficients.\<close>

lemma co_pairs: "(\<Sum>l\<leftarrow>pairs r. co k l) = (\<Sum>l\<leftarrow>r. co k l)"
  by (induction r rule: pairs.induct) (simp_all add: co_mrg_aux(1))

text \<open>Merging all lists keeps the total coefficient. Reason: induction along the merging.\<close>

lemma co_merge_all: "co k (merge_all ls) = (\<Sum>l\<leftarrow>ls. co k l)"
  by (induction ls rule: merge_all.induct) (simp_all add: co_mrg_aux(1) co_pairs)

subsection \<open>The check of one step\<close>

text \<open>The collected list is compared with the known zeros: each entry must be zero, belong to the unknown, or have a known key. Reason: this is a definition.\<close>

function walk :: "nat linform \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool"
  and walk_entry :: "bool \<Rightarrow> nat \<Rightarrow> nat linform \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool"
  and walk_find :: "nat \<Rightarrow> nat linform \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool"
  and walk_at :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat linform \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool"
where
  "walk [] u K = True"
| "walk (t # r) u K = walk_entry (snd t = 0 \<or> fst t = u) (fst t) r u K"
| "walk_entry True k r u K = walk r u K"
| "walk_entry False k r u K = walk_find k r u K"
| "walk_find k r u [] = False"
| "walk_find k r u (z # K) = walk_at (z < k) (z = k) k r u z K"
| "walk_at True e k r u z K = walk_find k r u K"
| "walk_at False True k r u z K = walk r u (z # K)"
| "walk_at False False k r u z K = False"
  by pat_completeness auto

termination
  by (relation "Wellfounded.measure (\<lambda>x. case x of
        Inl (Inl (R, u, K)) \<Rightarrow> 4 * (length R + length K)
      | Inl (Inr (p, k, R, u, K)) \<Rightarrow> 4 * (length R + length K) + 3
      | Inr (Inl (k, R, u, K)) \<Rightarrow> 4 * (length R + length K) + 2
      | Inr (Inr (p, q, k, R, u, z, K)) \<Rightarrow> 4 * (length R + length K + 1) + 1)") auto

text \<open>If the walk succeeds, every entry is zero, or has the key of the unknown, or has a key of the
list of known zeros. Reason: the walk only drops keys from that list.\<close>

lemma walk_sound_aux:
  "walk R u K \<Longrightarrow> \<forall>t \<in> set R. snd t = 0 \<or> fst t = u \<or> fst t \<in> set K"
  "walk_entry p k R u K \<Longrightarrow> (\<forall>t \<in> set R. snd t = 0 \<or> fst t = u \<or> fst t \<in> set K) \<and> (p \<or> k \<in> set K)"
  "walk_find k R u K \<Longrightarrow> (\<forall>t \<in> set R. snd t = 0 \<or> fst t = u \<or> fst t \<in> set K) \<and> k \<in> set K"
  "walk_at p q k R u z K \<Longrightarrow> (q \<longrightarrow> z = k) \<Longrightarrow>
     (\<forall>t \<in> set R. snd t = 0 \<or> fst t = u \<or> fst t \<in> set (z # K)) \<and> k \<in> set (z # K)"
  by (induction R u K and p k R u K and k R u K and p q k R u z K
      rule: walk_walk_entry_walk_find_walk_at.induct) auto

text \<open>The entries with one key are added up. Reason: this is a definition.\<close>

fun total :: "nat linform \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int"
  and total_if :: "bool \<Rightarrow> int \<Rightarrow> nat linform \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int"
where
  "total [] u a = a"
| "total (t # r) u a = total_if (fst t = u) (snd t) r u a"
| "total_if True c r u a = total r u (a + c)"
| "total_if False c r u a = total r u a"

text \<open>The accumulated number is the coefficient. Reason: induction on the list.\<close>

lemma total_aux:
  "total R u a = a + co u R"
  "total_if p c R u a = a + (if p then c else 0) + co u R"
  by (induction R u a and p c R u a rule: total_total_if.induct) auto

text \<open>A key is inserted into the sorted list of keys. Reason: this is a definition.\<close>

function ins :: "nat \<Rightarrow> nat list \<Rightarrow> nat list"
  and ins_if :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list"
where
  "ins k [] = [k]"
| "ins k (z # K) = ins_if (k < z) k z K"
| "ins_if True k z K = k # z # K"
| "ins_if False k z K = z # ins k K"
  by pat_completeness auto

termination
  by (relation "Wellfounded.measure (\<lambda>a. case a of Inl (k, K) \<Rightarrow> 2 * length K
      | Inr (p, k, z, K) \<Rightarrow> 2 * length K + 1)") auto

text \<open>Inserting a key adds it to the set. Reason: induction on the list.\<close>

lemma set_ins_aux:
  "set (ins k K) = insert k (set K)"
  "set (ins_if p k z K) = insert k (insert z (set K))"
  by (induction k K and p k z K rule: ins_ins_if.induct) auto

text \<open>Every term of an equation, multiplied by its coefficient, becomes a list of one entry. Reason: this is a definition.\<close>

definition scaled :: "int \<times> nat linform \<Rightarrow> nat linform list \<Rightarrow> nat linform list" where
  "scaled r acc = map (\<lambda>t. [(fst t, fst r * snd t)]) (snd r) @ acc"

text \<open>All these lists for one step. Reason: this is a definition.\<close>

definition spread :: "(int \<times> nat linform) list \<Rightarrow> nat linform list" where
  "spread rs = foldr scaled rs []"

text \<open>An unknown, a pair, is coded by one number. Reason: this is a definition.\<close>

definition encode :: "nat \<Rightarrow> (nat \<times> nat) linform \<Rightarrow> nat linform" where
  "encode n L = map (\<lambda>t. (fst (fst t) * n + snd (fst t), snd t)) L"

text \<open>A resolved step carries the equations themselves, with coded unknowns, instead of their
positions.\<close>

type_synonym rstep = "(nat \<times> nat) \<times> (int \<times> nat linform) list"

text \<open>Each position is replaced by the equation found there. Reason: this is a definition.\<close>

definition resolve :: "nat \<Rightarrow> (nat \<times> nat) linform list list \<Rightarrow> elim_step list \<Rightarrow> rstep list" where
  "resolve n E ps =
     map (\<lambda>p. (fst p, map (\<lambda>c. (fst c, encode n (E ! fst (snd c) ! snd (snd c)))) (snd p))) ps"

text \<open>The test of one step. Reason: this is a definition.\<close>

definition check :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat list \<Rightarrow> nat linform \<Rightarrow> bool" where
  "check n k u K R \<longleftrightarrow> fst u < n \<and> snd u < n \<and> walk R k K \<and> total R k 0 \<noteq> 0"

text \<open>The run of the steps, keeping the marked unknowns and their codes. Reason: this is a definition.\<close>

fun fast_run :: "nat \<Rightarrow> rstep list \<Rightarrow> nat list list \<Rightarrow> nat list
    \<Rightarrow> (nat list list \<times> nat list) option"
  and fast_next :: "bool \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat \<Rightarrow> rstep list \<Rightarrow> nat list list \<Rightarrow> nat list
    \<Rightarrow> (nat list list \<times> nat list) option"
where
  "fast_run n [] Z K = Some (Z, K)"
| "fast_run n (p # ps) Z K =
     fast_next (check n (fst (fst p) * n + snd (fst p)) (fst p) K (merge_all (spread (snd p))))
       n (fst p) (fst (fst p) * n + snd (fst p)) ps Z K"
| "fast_next True n u k ps Z K = fast_run n ps (mark u Z) (ins k K)"
| "fast_next False n u k ps Z K = None"

subsection \<open>Soundness\<close>

text \<open>Every key of the list stands for an unknown that is marked. Reason: this is a definition.\<close>

definition zeros_ok :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list \<Rightarrow> bool" where
  "zeros_ok n Z K \<longleftrightarrow> length Z = n \<and> list_all (\<lambda>k. marked Z (k div n, k mod n)) K"

text \<open>Marking an unknown and inserting its key keeps the property. Reason: the new key decodes to
the new unknown, and marking removes no unknown.\<close>

lemma zeros_ok_step:
  assumes "zeros_ok n Z K" "fst u < n" "snd u < n"
  shows "zeros_ok n (mark u Z) (ins (fst u * n + snd u) K)"
proof -
  have Z: "length Z = n" and K: "\<forall>k \<in> set K. marked Z (k div n, k mod n)"
    using assms(1) by (auto simp: zeros_ok_def list_all_iff)
  have "marked (mark u Z) v" if "marked Z v" for v
    using that assms(2) Z unfolding marked_def mark_def
    by (cases "fst v = fst u") auto
  moreover have "marked (mark u Z) u"
    using assms(2) Z by (simp add: marked_def mark_def)
  ultimately show ?thesis
    using Z K assms(3) by (auto simp: zeros_ok_def list_all_iff set_ins_aux(1) mark_def)
qed

text \<open>The coefficient of a coded unknown is the coefficient of the unknown. Reason: the code is
injective when the second component is below \<open>n\<close>.\<close>

lemma co_encode:
  assumes "columns_below n L" "snd v < n"
  shows "co (fst v * n + snd v) (encode n L) = co v L"
  using assms(1)
proof (induction L)
  case Nil
  then show ?case
    by (simp add: encode_def)
next
  case (Cons t L)
  have t: "snd (fst t) < n" and L: "columns_below n L"
    using Cons.prems by (simp_all add: columns_below_def)
  have "fst (fst t) * n + snd (fst t) = fst v * n + snd v \<longleftrightarrow> fst t = v"
  proof
    assume eq: "fst (fst t) * n + snd (fst t) = fst v * n + snd v"
    from arg_cong[OF eq, of "\<lambda>x. x div n"] arg_cong[OF eq, of "\<lambda>x. x mod n"]
    show "fst t = v"
      using t assms(2) by (simp add: prod_eq_iff)
  qed simp
  then show ?case
    using Cons.IH[OF L] by (simp add: encode_def)
qed

text \<open>The merged list has the coefficients of the combination. Reason: merging adds them.\<close>

lemma co_spread:
  "co k (merge_all (spread rs))
     = co k (concat (map (\<lambda>r. map (\<lambda>t. (fst t, fst r * snd t)) (snd r)) rs))"
proof -
  have single: "(\<Sum>t\<leftarrow>L. co k [(fst t, a * snd t)])
      = co k (map (\<lambda>t. (fst t, a * snd t)) L)" for a and L :: "nat linform"
    by (induction L) simp_all
  have "(\<Sum>l\<leftarrow>spread rs. co k l)
      = co k (concat (map (\<lambda>r. map (\<lambda>t. (fst t, fst r * snd t)) (snd r)) rs))"
    by (induction rs) (simp_all add: spread_def scaled_def single o_def del: co_Cons)
  then show ?thesis
    by (simp add: co_merge_all)
qed

text \<open>Without repeated keys an entry carries the whole coefficient. Reason: the collected list of
the imported theory has distinct keys, and it has the coefficients of the terms.\<close>

lemma co_lf_add: "co v (lf_add u c L) = (if u = v then c else 0) + co v L"
  by (induction u c L rule: lf_add.induct) auto

lemma lf_comb_entry:
  assumes "t \<in> set (foldr (\<lambda>t. lf_add (fst t) (snd t)) L [])"
  shows "snd t = co (fst t) L"
proof -
  have keys: "fst ` set (lf_add u c M) = insert u (fst ` set M)" for u c and M :: "'a linform"
    by (induction u c M rule: lf_add.induct) auto
  have distinct: "distinct (map fst M) \<Longrightarrow> distinct (map fst (lf_add u c M))"
    for u c and M :: "'a linform"
    by (induction u c M rule: lf_add.induct) (auto simp: keys)
  have d: "distinct (map fst (foldr (\<lambda>t. lf_add (fst t) (snd t)) L []))"
    by (induction L) (simp_all add: distinct)
  have entry: "co (fst t) M = snd t" if "distinct (map fst M)" "t \<in> set M" for M :: "'a linform"
    using that
  proof (induction M)
    case Nil
    then show ?case
      by simp
  next
    case (Cons a M)
    show ?case
    proof (cases "t = a")
      case True
      have "filter (\<lambda>s. fst s = fst a) M = []"
        using Cons.prems(1) by (auto simp: filter_empty_conv image_iff)
      then show ?thesis
        using True by (simp add: co_def)
    next
      case False
      then have t: "t \<in> set M"
        using Cons.prems(2) by simp
      then have "fst a \<noteq> fst t"
        using Cons.prems(1) by (auto simp: image_iff)
      then show ?thesis
        using Cons t by simp
    qed
  qed
  have "co v (foldr (\<lambda>t. lf_add (fst t) (snd t)) L []) = co v L" for v
    by (induction L) (simp_all add: co_lf_add)
  then show ?thesis
    using entry[OF d assms] by simp
qed

text \<open>A successful check proves that the combination of the imported theory isolates the unknown.
Reason: every other unknown that is not yet known to vanish has coefficient zero, and that of the
unknown is not zero.\<close>

lemma check_isolates:
  assumes ok: "check n (fst u * n + snd u) u K (merge_all (spread rs))"
    and Z: "zeros_ok n Z K"
    and rs: "rs = map (\<lambda>c. (fst c, encode n (E ! fst (snd c) ! snd (snd c)))) cs"
    and cols: "\<forall>c \<in> set cs. columns_below n (E ! fst (snd c) ! snd (snd c))"
  shows "isolates Z u (lf_comb (map (\<lambda>c. (fst c, E ! fst (snd c) ! snd (snd c))) cs))"
proof -
  define M where "M = concat (map (\<lambda>p. map (\<lambda>t. (fst t, fst p * snd t)) (snd p))
      (map (\<lambda>c. (fst c, E ! fst (snd c) ! snd (snd c))) cs))"
  define R where "R = merge_all (spread rs)"
  have comb: "lf_comb (map (\<lambda>c. (fst c, E ! fst (snd c) ! snd (snd c))) cs)
      = foldr (\<lambda>t. lf_add (fst t) (snd t)) M []"
    by (simp add: lf_comb_def M_def)
  have "concat (map (\<lambda>r. map (\<lambda>t. (fst t, fst r * snd t)) (snd r)) rs) = encode n M"
    unfolding rs M_def by (induction cs) (simp_all add: encode_def o_def)
  then have R: "co k R = co k (encode n M)" for k
    unfolding R_def co_spread by simp
  have M: "columns_below n M"
    using cols unfolding M_def columns_below_def by fastforce
  have code: "co (fst v * n + snd v) R = co v M" if "snd v < n" for v
    unfolding R by (rule co_encode[OF M that])
  have u: "snd u < n" and walk: "walk R (fst u * n + snd u) K"
    and nz: "total R (fst u * n + snd u) 0 \<noteq> 0"
    using ok by (auto simp: check_def R_def)
  have len: "length Z = n" and K: "\<forall>k \<in> set K. marked Z (k div n, k mod n)"
    using Z by (auto simp: zeros_ok_def list_all_iff)
  have other: "co v M = 0" if v: "v \<noteq> u" "\<not> marked Z v" for v
  proof (cases "snd v < n")
    case True
    define k where "k = fst v * n + snd v"
    have dec: "(k div n, k mod n) = v"
      using True by (simp add: k_def prod_eq_iff)
    have "k \<notin> set K"
      using K v(2) dec by metis
    moreover have "k \<noteq> fst u * n + snd u"
    proof
      assume "k = fst u * n + snd u"
      then have "(k div n, k mod n) = u"
        using u by (simp add: prod_eq_iff)
      then show False
        using dec v(1) by simp
    qed
    ultimately have "\<forall>t \<in> set R. fst t = k \<longrightarrow> snd t = 0"
      using walk_sound_aux(1)[OF walk] by blast
    then have "co k R = 0"
      unfolding co_def by (intro sum_list_neutral) auto
    then show ?thesis
      using code[OF True] by (simp add: k_def)
  next
    case False
    have "filter (\<lambda>t. fst t = v) M = []"
      using M False unfolding columns_below_def filter_empty_conv by blast
    then show ?thesis
      by (simp add: co_def)
  qed
  have nonzero: "co u M \<noteq> 0"
    using nz code[OF u] by (simp add: total_aux(1))
  have entries: "\<forall>t \<in> set (foldr (\<lambda>t. lf_add (fst t) (snd t)) M []).
      snd t = 0 \<or> fst t = u \<or> marked Z (fst t)"
  proof
    fix t assume t: "t \<in> set (foldr (\<lambda>t. lf_add (fst t) (snd t)) M [])"
    show "snd t = 0 \<or> fst t = u \<or> marked Z (fst t)"
      using lf_comb_entry[OF t] other[of "fst t"] by auto
  qed
  have "co u (foldr (\<lambda>t. lf_add (fst t) (snd t)) M []) = co u M"
    by (induction M) (simp_all add: co_lf_add)
  then have "co u (foldr (\<lambda>t. lf_add (fst t) (snd t)) M []) \<noteq> 0"
    using nonzero by simp
  then show ?thesis
    using entries unfolding isolates_def comb co_def by (rule_tac conjI) assumption+
qed

text \<open>A test that every position named by the steps lies in the table. Reason: this is a
definition.\<close>

definition in_table :: "nat \<Rightarrow> nat \<Rightarrow> elim_step list \<Rightarrow> bool" where
  "in_table a b ps \<longleftrightarrow>
     list_all (\<lambda>p. list_all (\<lambda>c. fst (snd c) < a \<and> snd (snd c) < b) (snd p)) ps"

text \<open>A successful fast run on the resolved steps is a successful run on the steps. Reason: by
induction on the steps, each fast check implies the check of the certificate, and the codes stay those
of marked unknowns, so that the next piece needs no new test.\<close>

lemma fast_run_sound:
  assumes run: "fast_run n (resolve n E ps) Z K = Some (Z', K')" and table: "in_table a b ps"
    and a: "length E = a" and b: "list_all (\<lambda>r. length r = b) E"
    and cols: "list_all (list_all (columns_below n)) E" and zeros: "zeros_ok n Z K"
  shows "elim_run E ps Z = Some Z' \<and> zeros_ok n Z' K'"
  using run table zeros
proof (induction ps arbitrary: Z K)
  case Nil
  then show ?case
    by (simp add: resolve_def)
next
  case (Cons p ps)
  obtain u cs where p: "p = (u, cs)"
    by (cases p)
  define rs where "rs = map (\<lambda>c. (fst c, encode n (E ! fst (snd c) ! snd (snd c)))) cs"
  define k where "k = fst u * n + snd u"
  have res: "resolve n E (p # ps) = (u, rs) # resolve n E ps"
    by (simp add: resolve_def rs_def p)
  have ok: "check n k u K (merge_all (spread rs))"
    and next_run: "fast_run n (resolve n E ps) (mark u Z) (ins k K) = Some (Z', K')"
    using Cons.prems(1) unfolding res
    by (cases "check n k u K (merge_all (spread rs))"; simp add: k_def)+
  have table: "in_table a b ps" and here: "\<forall>c \<in> set cs. fst (snd c) < a \<and> snd (snd c) < b"
    using Cons.prems(2) by (simp_all add: in_table_def p list_all_iff)
  have range: "\<forall>c \<in> set cs. fst (snd c) < length E \<and> snd (snd c) < length (E ! fst (snd c))"
    using here a b by (auto simp: list_all_length)
  then have "\<forall>c \<in> set cs. columns_below n (E ! fst (snd c) ! snd (snd c))"
    using cols by (auto simp: list_all_length)
  then have iso: "isolates Z u (lf_comb (map (\<lambda>c. (fst c, E ! fst (snd c) ! snd (snd c))) cs))"
    using check_isolates[OF ok[unfolded k_def] Cons.prems(3) rs_def] by blast
  have "zeros_ok n (mark u Z) (ins k K)"
    unfolding k_def using ok by (intro zeros_ok_step[OF Cons.prems(3)]) (auto simp: check_def)
  then show ?case
    using Cons.IH[OF next_run table] range iso by (simp add: p)
qed

text \<open>No unknown is marked in empty lists, so the empty list of codes is right at the start. Reason:
there is nothing to check.\<close>

lemma zeros_ok_start: "zeros_ok n (replicate n []) []"
  by (simp add: zeros_ok_def)

text \<open>If the codes are all numbers below \<open>n * n\<close>, every unknown is marked. Reason: the code of
\<open>(i, j)\<close> is one of them and it decodes to \<open>(i, j)\<close>.\<close>

lemma zeros_ok_all:
  assumes "zeros_ok n Z K" "K = [0..<n * n]" "i < n" "j < n"
  shows "marked Z (i, j)"
proof -
  have "i * n + j < Suc i * n"
    using assms(4) by simp
  also have "\<dots> \<le> n * n"
    using assms(3) by (intro mult_le_mono1) simp
  finally have "i * n + j \<in> set K"
    using assms(2) by simp
  then have "marked Z ((i * n + j) div n, (i * n + j) mod n)"
    using assms(1) by (auto simp: zeros_ok_def list_all_iff)
  then show ?thesis
    using assms(4) by simp
qed

end
