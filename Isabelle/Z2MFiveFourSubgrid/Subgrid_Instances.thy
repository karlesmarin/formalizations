(*  Title:      Subgrid_Instances.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Note: C. Marín, Exact values of the extended second-order Zarankiewicz number z_2M(m,4) for m = 5, 6, 7, Zenodo, doi:10.5281/zenodo.24853141.
*)

theory Subgrid_Instances
  imports Subgrid_Reducible
begin

text \<open>Each theorem below carries the hypothesis @{term "BSR_2 a"} (BSR(a,2) = a + 1, Blekherman--Plaumann--Sinn--Vinzant, Theorem 1.1), which is NOT proved here. The cell lists, the filter of the forms inside the subgrid and the count are checked by evaluation.\<close>

text \<open>Certificate 73 (line 74 of certificados.jsonl, line 0 = header; class g1 = 0 of E1, pairs [[9, 17], [11, 17]], "via": "subrejilla 3x2"): 12 forms, subgrid rows {2, 3, 4} x columns {1, 3}, 5 forms inside, a + 1 = 4.\<close>
definition forms_073 :: "nat list list" where
  "forms_073 = [[0], [1], [2], [4], [7], [8], [13], [15], [18], [19], [9, 17], [11, 17]]"

lemma inside_073:
  "filter (cell_inside 4 {2, 3, 4} {1, 3}) forms_073 = [[13], [15], [19], [9, 17], [11, 17]]"
  unfolding forms_073_def by eval

theorem subgrid_073:
  assumes "BSR_2 3"
  shows "red 5 4 (map (cellmat 4) forms_073)"
proof -
  have big: "3 + 1 < length (filter (cell_inside 4 {2, 3, 4} {1, 3}) forms_073)"
    by (subst inside_073) simp
  show ?thesis
    by (rule subgrid_reducible[OF assms, where n = 4 and m = 5 and R = "{2, 3, 4}" and C = "{1, 3}"])
       (use big in auto)
qed

text \<open>Certificate 116 (line 117 of certificados.jsonl, line 0 = header; class g1 = 2 of E1, pairs [[5, 7], [5, 15]], "via": "subrejilla 2x3"): 12 forms, subgrid rows {1, 3} x columns {1, 2, 3}, 5 forms inside, a + 1 = 4.\<close>
definition forms_116 :: "nat list list" where
  "forms_116 = [[0], [1], [4], [6], [8], [11], [13], [14], [17], [19], [5, 7], [5, 15]]"

lemma inside_116:
  "filter (cell_inside 4 {1, 3} {1, 2, 3}) forms_116 = [[6], [13], [14], [5, 7], [5, 15]]"
  unfolding forms_116_def by eval

theorem subgrid_116:
  assumes "BSR_2 3"
  shows "red 5 4 (map (cellmat 4) forms_116)"
proof -
  have big: "3 + 1 < length (filter (cell_inside 4 {1, 3} {1, 2, 3}) forms_116)"
    by (subst inside_116) simp
  show ?thesis
    by (rule subgrid_reducible[OF assms, where n = 4 and m = 5 and R = "{1, 3}" and C = "{1, 2, 3}"])
       (use big in auto)
qed

text \<open>Certificate 163 (line 164 of certificados.jsonl, line 0 = header; class g1 = 1 of E1, pairs [[5, 10], [6, 17], [13, 18]], "via": "subrejilla 5x2"): 13 forms, subgrid rows {0, 1, 2, 3, 4} x columns {1, 2}, 7 forms inside, a + 1 = 6.\<close>
definition forms_163 :: "nat list list" where
  "forms_163 = [[0], [1], [2], [4], [7], [9], [11], [14], [15], [19], [5, 10], [6, 17], [13, 18]]"

lemma inside_163:
  "filter (cell_inside 4 {0, 1, 2, 3, 4} {1, 2}) forms_163 = [[1], [2], [9], [14], [5, 10], [6, 17], [13, 18]]"
  unfolding forms_163_def by eval

theorem subgrid_163:
  assumes "BSR_2 5"
  shows "red 5 4 (map (cellmat 4) forms_163)"
proof -
  have big: "5 + 1 < length (filter (cell_inside 4 {0, 1, 2, 3, 4} {1, 2}) forms_163)"
    by (subst inside_163) simp
  show ?thesis
    by (rule subgrid_reducible[OF assms, where n = 4 and m = 5 and R = "{0, 1, 2, 3, 4}" and C = "{1, 2}"])
       (use big in auto)
qed

text \<open>Certificate 177 (line 178 of certificados.jsonl, line 0 = header; class g1 = 1 of E1, pairs [[5, 16], [5, 18], [6, 17]], "via": "subrejilla 2x4"): 13 forms, subgrid rows {1, 4} x columns {0, 1, 2, 3}, 6 forms inside, a + 1 = 5.\<close>
definition forms_177 :: "nat list list" where
  "forms_177 = [[0], [1], [2], [4], [7], [9], [11], [14], [15], [19], [5, 16], [5, 18], [6, 17]]"

lemma inside_177:
  "filter (cell_inside 4 {1, 4} {0, 1, 2, 3}) forms_177 = [[4], [7], [19], [5, 16], [5, 18], [6, 17]]"
  unfolding forms_177_def by eval

theorem subgrid_177:
  assumes "BSR_2 4"
  shows "red 5 4 (map (cellmat 4) forms_177)"
proof -
  have big: "4 + 1 < length (filter (cell_inside 4 {1, 4} {0, 1, 2, 3}) forms_177)"
    by (subst inside_177) simp
  show ?thesis
    by (rule subgrid_reducible[OF assms, where n = 4 and m = 5 and R = "{1, 4}" and C = "{0, 1, 2, 3}"])
       (use big in auto)
qed

text \<open>Certificate 181 (line 182 of certificados.jsonl, line 0 = header; class g1 = 1 of E1, pairs [[5, 16], [6, 17], [16, 18]], "via": "subrejilla 2x4"): 13 forms, subgrid rows {1, 4} x columns {0, 1, 2, 3}, 6 forms inside, a + 1 = 5.\<close>
definition forms_181 :: "nat list list" where
  "forms_181 = [[0], [1], [2], [4], [7], [9], [11], [14], [15], [19], [5, 16], [6, 17], [16, 18]]"

lemma inside_181:
  "filter (cell_inside 4 {1, 4} {0, 1, 2, 3}) forms_181 = [[4], [7], [19], [5, 16], [6, 17], [16, 18]]"
  unfolding forms_181_def by eval

theorem subgrid_181:
  assumes "BSR_2 4"
  shows "red 5 4 (map (cellmat 4) forms_181)"
proof -
  have big: "4 + 1 < length (filter (cell_inside 4 {1, 4} {0, 1, 2, 3}) forms_181)"
    by (subst inside_181) simp
  show ?thesis
    by (rule subgrid_reducible[OF assms, where n = 4 and m = 5 and R = "{1, 4}" and C = "{0, 1, 2, 3}"])
       (use big in auto)
qed

text \<open>Certificate 185 (line 186 of certificados.jsonl, line 0 = header; class g1 = 1 of E1, pairs [[5, 18], [6, 17], [16, 17]], "via": "subrejilla 2x4"): 13 forms, subgrid rows {1, 4} x columns {0, 1, 2, 3}, 6 forms inside, a + 1 = 5.\<close>
definition forms_185 :: "nat list list" where
  "forms_185 = [[0], [1], [2], [4], [7], [9], [11], [14], [15], [19], [5, 18], [6, 17], [16, 17]]"

lemma inside_185:
  "filter (cell_inside 4 {1, 4} {0, 1, 2, 3}) forms_185 = [[4], [7], [19], [5, 18], [6, 17], [16, 17]]"
  unfolding forms_185_def by eval

theorem subgrid_185:
  assumes "BSR_2 4"
  shows "red 5 4 (map (cellmat 4) forms_185)"
proof -
  have big: "4 + 1 < length (filter (cell_inside 4 {1, 4} {0, 1, 2, 3}) forms_185)"
    by (subst inside_185) simp
  show ?thesis
    by (rule subgrid_reducible[OF assms, where n = 4 and m = 5 and R = "{1, 4}" and C = "{0, 1, 2, 3}"])
       (use big in auto)
qed

end
