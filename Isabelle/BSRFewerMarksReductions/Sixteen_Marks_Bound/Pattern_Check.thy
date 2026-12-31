(*  Title:      Pattern_Check.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Generated. One check for each piece of the data.
*)

section \<open>Every pattern shortens a display\<close>

theory Pattern_Check
  imports Pattern_Data Star_Count.Star_Count
begin

paragraph \<open>Idea.\<close>

text \<open>The patterns are the images of the 199 identities by the sixteen symmetries of the table. Each has its own certificate,
  so that no argument about the symmetries is needed, and the check \<open>chk_ident\<close> is run on all of them.\<close>

paragraph \<open>Scope.\<close>

text \<open>The conclusion is that a certificate exists for each pattern used in \<open>Star_Count\<close>, and nothing more.\<close>

paragraph \<open>Open.\<close>

text \<open>How many of these patterns are needed? A shorter list would give a shorter refutation.\<close>

definition certifies_pattern :: "nat list \<Rightarrow> (nat \<times> nat) list \<times> cert \<Rightarrow> bool" where
  "certifies_pattern p z \<longleftrightarrow> chk_ident z \<and>
    list_all (\<lambda>a. a \<in> set (map ((!) unions) p)) (fst z) \<and> list_all (\<lambda>a. a \<in> set (fst z)) (map ((!) unions) p)"

lemma list_all2_ex: "list_all2 P xs ys \<Longrightarrow> list_all (\<lambda>x. \<exists>y. P x y) xs"
  by (induction rule: list_all2_induct) auto

subsection \<open>The checks\<close>

text \<open>Each piece of the list of patterns is checked against its piece of the certificates. Reason: the kernel evaluates
  the check.\<close>

lemma ok_list_0: "list_all2 certifies_pattern (pairs (cliques ! 0)) certs_list_0"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_0_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_1: "list_all2 certifies_pattern (pairs (cliques ! 1)) certs_list_1"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_1_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_2: "list_all2 certifies_pattern (pairs (cliques ! 2)) certs_list_2"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_2_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_3: "list_all2 certifies_pattern (pairs (cliques ! 3)) certs_list_3"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_3_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_4: "list_all2 certifies_pattern (pairs (cliques ! 4)) certs_list_4"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_4_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_5: "list_all2 certifies_pattern (pairs (cliques ! 5)) certs_list_5"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_5_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_6: "list_all2 certifies_pattern (pairs (cliques ! 6)) certs_list_6"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_6_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_7: "list_all2 certifies_pattern (pairs (cliques ! 7)) certs_list_7"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_7_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_8: "list_all2 certifies_pattern (pairs (cliques ! 8)) certs_list_8"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_8_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_9: "list_all2 certifies_pattern (pairs (cliques ! 9)) certs_list_9"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_9_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_10: "list_all2 certifies_pattern (pairs (cliques ! 10)) certs_list_10"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_10_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_11: "list_all2 certifies_pattern (pairs (cliques ! 11)) certs_list_11"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_11_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_12: "list_all2 certifies_pattern (pairs (cliques ! 12)) certs_list_12"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_12_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_13: "list_all2 certifies_pattern (pairs (cliques ! 13)) certs_list_13"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_13_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_14: "list_all2 certifies_pattern (pairs (cliques ! 14)) certs_list_14"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_14_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_15: "list_all2 certifies_pattern (pairs (cliques ! 15)) certs_list_15"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_15_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_16: "list_all2 certifies_pattern (pairs (cliques ! 16)) certs_list_16"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_16_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_17: "list_all2 certifies_pattern (pairs (cliques ! 17)) certs_list_17"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_17_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_18: "list_all2 certifies_pattern (pairs (cliques ! 18)) certs_list_18"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_18_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_19: "list_all2 certifies_pattern (pairs (cliques ! 19)) certs_list_19"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_19_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_20: "list_all2 certifies_pattern (pairs (cliques ! 20)) certs_list_20"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_20_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_21: "list_all2 certifies_pattern (pairs (cliques ! 21)) certs_list_21"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_21_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_22: "list_all2 certifies_pattern (pairs (cliques ! 22)) certs_list_22"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_22_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_list_23: "list_all2 certifies_pattern (pairs (cliques ! 23)) certs_list_23"
  unfolding certifies_pattern_def unions_defs cliques_defs certs_list_23_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_0: "list_all2 certifies_pattern (more_pats_0) certs_more_pats_0"
  unfolding certifies_pattern_def unions_defs more_pats_0_def certs_more_pats_0_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_1: "list_all2 certifies_pattern (more_pats_1) certs_more_pats_1"
  unfolding certifies_pattern_def unions_defs more_pats_1_def certs_more_pats_1_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_2: "list_all2 certifies_pattern (more_pats_2) certs_more_pats_2"
  unfolding certifies_pattern_def unions_defs more_pats_2_def certs_more_pats_2_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_3: "list_all2 certifies_pattern (more_pats_3) certs_more_pats_3"
  unfolding certifies_pattern_def unions_defs more_pats_3_def certs_more_pats_3_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_4: "list_all2 certifies_pattern (more_pats_4) certs_more_pats_4"
  unfolding certifies_pattern_def unions_defs more_pats_4_def certs_more_pats_4_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_5: "list_all2 certifies_pattern (more_pats_5) certs_more_pats_5"
  unfolding certifies_pattern_def unions_defs more_pats_5_def certs_more_pats_5_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_6: "list_all2 certifies_pattern (more_pats_6) certs_more_pats_6"
  unfolding certifies_pattern_def unions_defs more_pats_6_def certs_more_pats_6_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_7: "list_all2 certifies_pattern (more_pats_7) certs_more_pats_7"
  unfolding certifies_pattern_def unions_defs more_pats_7_def certs_more_pats_7_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_8: "list_all2 certifies_pattern (more_pats_8) certs_more_pats_8"
  unfolding certifies_pattern_def unions_defs more_pats_8_def certs_more_pats_8_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_9: "list_all2 certifies_pattern (more_pats_9) certs_more_pats_9"
  unfolding certifies_pattern_def unions_defs more_pats_9_def certs_more_pats_9_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_10: "list_all2 certifies_pattern (more_pats_10) certs_more_pats_10"
  unfolding certifies_pattern_def unions_defs more_pats_10_def certs_more_pats_10_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_11: "list_all2 certifies_pattern (more_pats_11) certs_more_pats_11"
  unfolding certifies_pattern_def unions_defs more_pats_11_def certs_more_pats_11_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_12: "list_all2 certifies_pattern (more_pats_12) certs_more_pats_12"
  unfolding certifies_pattern_def unions_defs more_pats_12_def certs_more_pats_12_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_13: "list_all2 certifies_pattern (more_pats_13) certs_more_pats_13"
  unfolding certifies_pattern_def unions_defs more_pats_13_def certs_more_pats_13_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_14: "list_all2 certifies_pattern (more_pats_14) certs_more_pats_14"
  unfolding certifies_pattern_def unions_defs more_pats_14_def certs_more_pats_14_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_15: "list_all2 certifies_pattern (more_pats_15) certs_more_pats_15"
  unfolding certifies_pattern_def unions_defs more_pats_15_def certs_more_pats_15_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_16: "list_all2 certifies_pattern (more_pats_16) certs_more_pats_16"
  unfolding certifies_pattern_def unions_defs more_pats_16_def certs_more_pats_16_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_17: "list_all2 certifies_pattern (more_pats_17) certs_more_pats_17"
  unfolding certifies_pattern_def unions_defs more_pats_17_def certs_more_pats_17_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_18: "list_all2 certifies_pattern (more_pats_18) certs_more_pats_18"
  unfolding certifies_pattern_def unions_defs more_pats_18_def certs_more_pats_18_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_19: "list_all2 certifies_pattern (more_pats_19) certs_more_pats_19"
  unfolding certifies_pattern_def unions_defs more_pats_19_def certs_more_pats_19_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_20: "list_all2 certifies_pattern (more_pats_20) certs_more_pats_20"
  unfolding certifies_pattern_def unions_defs more_pats_20_def certs_more_pats_20_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_21: "list_all2 certifies_pattern (more_pats_21) certs_more_pats_21"
  unfolding certifies_pattern_def unions_defs more_pats_21_def certs_more_pats_21_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_22: "list_all2 certifies_pattern (more_pats_22) certs_more_pats_22"
  unfolding certifies_pattern_def unions_defs more_pats_22_def certs_more_pats_22_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_23: "list_all2 certifies_pattern (more_pats_23) certs_more_pats_23"
  unfolding certifies_pattern_def unions_defs more_pats_23_def certs_more_pats_23_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_24: "list_all2 certifies_pattern (more_pats_24) certs_more_pats_24"
  unfolding certifies_pattern_def unions_defs more_pats_24_def certs_more_pats_24_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_25: "list_all2 certifies_pattern (more_pats_25) certs_more_pats_25"
  unfolding certifies_pattern_def unions_defs more_pats_25_def certs_more_pats_25_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_26: "list_all2 certifies_pattern (more_pats_26) certs_more_pats_26"
  unfolding certifies_pattern_def unions_defs more_pats_26_def certs_more_pats_26_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_27: "list_all2 certifies_pattern (more_pats_27) certs_more_pats_27"
  unfolding certifies_pattern_def unions_defs more_pats_27_def certs_more_pats_27_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_28: "list_all2 certifies_pattern (more_pats_28) certs_more_pats_28"
  unfolding certifies_pattern_def unions_defs more_pats_28_def certs_more_pats_28_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_29: "list_all2 certifies_pattern (more_pats_29) certs_more_pats_29"
  unfolding certifies_pattern_def unions_defs more_pats_29_def certs_more_pats_29_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_30: "list_all2 certifies_pattern (more_pats_30) certs_more_pats_30"
  unfolding certifies_pattern_def unions_defs more_pats_30_def certs_more_pats_30_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_31: "list_all2 certifies_pattern (more_pats_31) certs_more_pats_31"
  unfolding certifies_pattern_def unions_defs more_pats_31_def certs_more_pats_31_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_32: "list_all2 certifies_pattern (more_pats_32) certs_more_pats_32"
  unfolding certifies_pattern_def unions_defs more_pats_32_def certs_more_pats_32_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_33: "list_all2 certifies_pattern (more_pats_33) certs_more_pats_33"
  unfolding certifies_pattern_def unions_defs more_pats_33_def certs_more_pats_33_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_34: "list_all2 certifies_pattern (more_pats_34) certs_more_pats_34"
  unfolding certifies_pattern_def unions_defs more_pats_34_def certs_more_pats_34_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_35: "list_all2 certifies_pattern (more_pats_35) certs_more_pats_35"
  unfolding certifies_pattern_def unions_defs more_pats_35_def certs_more_pats_35_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_36: "list_all2 certifies_pattern (more_pats_36) certs_more_pats_36"
  unfolding certifies_pattern_def unions_defs more_pats_36_def certs_more_pats_36_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_37: "list_all2 certifies_pattern (more_pats_37) certs_more_pats_37"
  unfolding certifies_pattern_def unions_defs more_pats_37_def certs_more_pats_37_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_38: "list_all2 certifies_pattern (more_pats_38) certs_more_pats_38"
  unfolding certifies_pattern_def unions_defs more_pats_38_def certs_more_pats_38_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_39: "list_all2 certifies_pattern (more_pats_39) certs_more_pats_39"
  unfolding certifies_pattern_def unions_defs more_pats_39_def certs_more_pats_39_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_40: "list_all2 certifies_pattern (more_pats_40) certs_more_pats_40"
  unfolding certifies_pattern_def unions_defs more_pats_40_def certs_more_pats_40_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_41: "list_all2 certifies_pattern (more_pats_41) certs_more_pats_41"
  unfolding certifies_pattern_def unions_defs more_pats_41_def certs_more_pats_41_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_42: "list_all2 certifies_pattern (more_pats_42) certs_more_pats_42"
  unfolding certifies_pattern_def unions_defs more_pats_42_def certs_more_pats_42_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_43: "list_all2 certifies_pattern (more_pats_43) certs_more_pats_43"
  unfolding certifies_pattern_def unions_defs more_pats_43_def certs_more_pats_43_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_44: "list_all2 certifies_pattern (more_pats_44) certs_more_pats_44"
  unfolding certifies_pattern_def unions_defs more_pats_44_def certs_more_pats_44_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_45: "list_all2 certifies_pattern (more_pats_45) certs_more_pats_45"
  unfolding certifies_pattern_def unions_defs more_pats_45_def certs_more_pats_45_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_46: "list_all2 certifies_pattern (more_pats_46) certs_more_pats_46"
  unfolding certifies_pattern_def unions_defs more_pats_46_def certs_more_pats_46_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_47: "list_all2 certifies_pattern (more_pats_47) certs_more_pats_47"
  unfolding certifies_pattern_def unions_defs more_pats_47_def certs_more_pats_47_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_48: "list_all2 certifies_pattern (more_pats_48) certs_more_pats_48"
  unfolding certifies_pattern_def unions_defs more_pats_48_def certs_more_pats_48_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_49: "list_all2 certifies_pattern (more_pats_49) certs_more_pats_49"
  unfolding certifies_pattern_def unions_defs more_pats_49_def certs_more_pats_49_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_50: "list_all2 certifies_pattern (more_pats_50) certs_more_pats_50"
  unfolding certifies_pattern_def unions_defs more_pats_50_def certs_more_pats_50_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_51: "list_all2 certifies_pattern (more_pats_51) certs_more_pats_51"
  unfolding certifies_pattern_def unions_defs more_pats_51_def certs_more_pats_51_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_52: "list_all2 certifies_pattern (more_pats_52) certs_more_pats_52"
  unfolding certifies_pattern_def unions_defs more_pats_52_def certs_more_pats_52_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_more_pats_53: "list_all2 certifies_pattern (more_pats_53) certs_more_pats_53"
  unfolding certifies_pattern_def unions_defs more_pats_53_def certs_more_pats_53_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_singles_0: "list_all2 certifies_pattern (map (\<lambda>e. [e]) singles_0) certs_singles_0"
  unfolding certifies_pattern_def unions_defs singles_0_def certs_singles_0_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

lemma ok_singles_1: "list_all2 certifies_pattern (map (\<lambda>e. [e]) singles_1) certs_singles_1"
  unfolding certifies_pattern_def unions_defs singles_1_def certs_singles_1_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

subsection \<open>The conclusion\<close>

text \<open>The pairs of each list have their certificates. Reason: there are 24 lists, and each has its own check.\<close>

lemma pairs_certified:
  assumes "q < 24"
  shows "list_all (\<lambda>p. \<exists>z. certifies_pattern p z) (pairs (cliques ! q))"
proof -
  have "q = 0 \<or> q = 1 \<or> q = 2 \<or> q = 3 \<or> q = 4 \<or> q = 5 \<or> q = 6 \<or> q = 7 \<or> q = 8 \<or> q = 9 \<or> q = 10 \<or> q = 11 \<or> q = 12 \<or> q = 13 \<or> q = 14 \<or> q = 15 \<or> q = 16 \<or> q = 17 \<or> q = 18 \<or> q = 19 \<or> q = 20 \<or> q = 21 \<or> q = 22 \<or> q = 23"
    using assms by presburger
  then show ?thesis
    by (elim disjE) (simp_all only: list_all2_ex[OF ok_list_0] list_all2_ex[OF ok_list_1] list_all2_ex[OF ok_list_2] list_all2_ex[OF ok_list_3] list_all2_ex[OF ok_list_4] list_all2_ex[OF ok_list_5] list_all2_ex[OF ok_list_6] list_all2_ex[OF ok_list_7] list_all2_ex[OF ok_list_8] list_all2_ex[OF ok_list_9] list_all2_ex[OF ok_list_10] list_all2_ex[OF ok_list_11] list_all2_ex[OF ok_list_12] list_all2_ex[OF ok_list_13] list_all2_ex[OF ok_list_14] list_all2_ex[OF ok_list_15] list_all2_ex[OF ok_list_16] list_all2_ex[OF ok_list_17] list_all2_ex[OF ok_list_18] list_all2_ex[OF ok_list_19] list_all2_ex[OF ok_list_20] list_all2_ex[OF ok_list_21] list_all2_ex[OF ok_list_22] list_all2_ex[OF ok_list_23])
qed

text \<open>Every pattern and every single union has a certificate that passes the check, for the same unions. Reason: the pieces
  cover the list.\<close>

theorem pattern_certificate:
  assumes "p \<in> set (pats @ map (\<lambda>e. [e]) singles)"
  shows "\<exists>A ce. chk_ident (A, ce) \<and> set A = (!) unions ` set p"
proof -
  have n: "length cliques = 24"
    unfolding cliques_defs by simp
  have "list_all (\<lambda>p. \<exists>z. certifies_pattern p z) (pairs xs)" if xs: "xs \<in> set cliques" for xs
  proof -
    obtain q where q: "q < length cliques" "cliques ! q = xs"
      using xs unfolding in_set_conv_nth by blast
    show ?thesis
      using pairs_certified[OF q(1)[unfolded n]] unfolding q(2) .
  qed
  then have "list_all (\<lambda>p. \<exists>z. certifies_pattern p z) (concat (map pairs cliques))"
    unfolding list_all_iff by auto
  moreover have "list_all (\<lambda>p. \<exists>z. certifies_pattern p z) more_pats"
    unfolding more_pats_def list_all_append
    by (intro conjI list_all2_ex[OF ok_more_pats_0] list_all2_ex[OF ok_more_pats_1] list_all2_ex[OF ok_more_pats_2] list_all2_ex[OF ok_more_pats_3] list_all2_ex[OF ok_more_pats_4] list_all2_ex[OF ok_more_pats_5] list_all2_ex[OF ok_more_pats_6] list_all2_ex[OF ok_more_pats_7] list_all2_ex[OF ok_more_pats_8] list_all2_ex[OF ok_more_pats_9] list_all2_ex[OF ok_more_pats_10] list_all2_ex[OF ok_more_pats_11] list_all2_ex[OF ok_more_pats_12] list_all2_ex[OF ok_more_pats_13] list_all2_ex[OF ok_more_pats_14] list_all2_ex[OF ok_more_pats_15] list_all2_ex[OF ok_more_pats_16] list_all2_ex[OF ok_more_pats_17] list_all2_ex[OF ok_more_pats_18] list_all2_ex[OF ok_more_pats_19] list_all2_ex[OF ok_more_pats_20] list_all2_ex[OF ok_more_pats_21] list_all2_ex[OF ok_more_pats_22] list_all2_ex[OF ok_more_pats_23] list_all2_ex[OF ok_more_pats_24] list_all2_ex[OF ok_more_pats_25] list_all2_ex[OF ok_more_pats_26] list_all2_ex[OF ok_more_pats_27] list_all2_ex[OF ok_more_pats_28] list_all2_ex[OF ok_more_pats_29] list_all2_ex[OF ok_more_pats_30] list_all2_ex[OF ok_more_pats_31] list_all2_ex[OF ok_more_pats_32] list_all2_ex[OF ok_more_pats_33] list_all2_ex[OF ok_more_pats_34] list_all2_ex[OF ok_more_pats_35] list_all2_ex[OF ok_more_pats_36] list_all2_ex[OF ok_more_pats_37] list_all2_ex[OF ok_more_pats_38] list_all2_ex[OF ok_more_pats_39] list_all2_ex[OF ok_more_pats_40] list_all2_ex[OF ok_more_pats_41] list_all2_ex[OF ok_more_pats_42] list_all2_ex[OF ok_more_pats_43] list_all2_ex[OF ok_more_pats_44] list_all2_ex[OF ok_more_pats_45] list_all2_ex[OF ok_more_pats_46] list_all2_ex[OF ok_more_pats_47] list_all2_ex[OF ok_more_pats_48] list_all2_ex[OF ok_more_pats_49] list_all2_ex[OF ok_more_pats_50] list_all2_ex[OF ok_more_pats_51] list_all2_ex[OF ok_more_pats_52] list_all2_ex[OF ok_more_pats_53])
  moreover have "list_all (\<lambda>p. \<exists>z. certifies_pattern p z) (map (\<lambda>e. [e]) singles)"
    unfolding singles_def map_append list_all_append
    by (intro conjI list_all2_ex[OF ok_singles_0] list_all2_ex[OF ok_singles_1])
  ultimately have "\<exists>z. certifies_pattern p z"
    using assms unfolding pats_def list_all_iff by auto
  then obtain A ce where "certifies_pattern p (A, ce)"
    by auto
  then show ?thesis
    unfolding certifies_pattern_def list_all_iff by fastforce
qed

end
