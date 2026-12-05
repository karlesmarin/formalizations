(*  Title:      Z2M54_Gram_Certificates.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Note: C. Marín, Exact values of the extended second-order Zarankiewicz number z_2M(m,4) for m = 5, 6, 7, Zenodo, doi:10.5281/zenodo.24853141.
*)

theory Z2M54_Gram_Certificates
  imports Complex_Main
begin

text \<open>Certificate 0 (embudo:clasico, class 0 of E1, pairs [[3, 5]]): 11 forms, 9 squares.\<close>
lemma gram_cert_000:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x1 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (-1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 1 (embudo:clasico, class 0 of E1, pairs [[3, 12]]): 11 forms, 9 squares.\<close>
lemma gram_cert_001:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (-1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 2 (embudo:clasico, class 0 of E1, pairs [[3, 14]]): 11 forms, 9 squares.\<close>
lemma gram_cert_002:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x3 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 3 (embudo:rectangulos, class 0 of E1, pairs [[5, 12]]): 11 forms, 10 squares.\<close>
lemma gram_cert_003:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1 / 2) * (x1 * y1) + (1 / 2) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1 / 2) * (x1 * y0) + (-1 / 2) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (3 / 4) * ((1) * (x1 * y0) + (-1 / 3) * (x3 * y0) + (2 / 3) * (x3 * y1) + (2 / 3) * (x3 * y3))\<^sup>2 + (3 / 4) * ((1) * (x1 * y1) + (2 / 3) * (x3 * y0) + (-1 / 3) * (x3 * y1) + (2 / 3) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1 / 2) * (x3 * y0) + (-1 / 2) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1 / 12) * ((1) * (x3 * y0) + (1) * (x3 * y1) + (-2) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 4 (embudo:clasico, class 0 of E1, pairs [[9, 12]]): 11 forms, 9 squares.\<close>
lemma gram_cert_004:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x2 * y0) + (1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 5 (embudo:clasico, class 0 of E1, pairs [[11, 12]]): 11 forms, 9 squares.\<close>
lemma gram_cert_005:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y3 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0) + (1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 6 (embudo:rectangulos, class 0 of E1, pairs [[14, 17]]): 11 forms, 10 squares.\<close>
lemma gram_cert_006:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x3 * y2 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1 / 2) * (x3 * y2) + (1 / 2) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1 / 2) * (x3 * y1) + (-1 / 2) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (3 / 4) * ((1) * (x3 * y1) + (-1 / 3) * (x4 * y1) + (2 / 3) * (x4 * y2) + (2 / 3) * (x4 * y3))\<^sup>2 + (3 / 4) * ((1) * (x3 * y2) + (2 / 3) * (x4 * y1) + (-1 / 3) * (x4 * y2) + (2 / 3) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y3) + (-1 / 2) * (x4 * y1) + (-1 / 2) * (x4 * y2))\<^sup>2 + (1 / 12) * ((1) * (x4 * y1) + (1) * (x4 * y2) + (-2) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 7 (embudo:clasico, class 1 of E1, pairs [[3, 5]]): 11 forms, 9 squares.\<close>
lemma gram_cert_007:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x1 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 8 (embudo:clasico, class 1 of E1, pairs [[3, 16]]): 11 forms, 9 squares.\<close>
lemma gram_cert_008:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y0))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 9 (embudo:rectangulos, class 1 of E1, pairs [[5, 8]]): 11 forms, 10 squares.\<close>
lemma gram_cert_009:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1 / 2) * (x1 * y1) + (1 / 2) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1 / 2) * (x1 * y0) + (-1 / 2) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (3 / 4) * ((1) * (x1 * y0) + (-1 / 3) * (x2 * y0) + (2 / 3) * (x2 * y1) + (2 / 3) * (x2 * y3))\<^sup>2 + (3 / 4) * ((1) * (x1 * y1) + (2 / 3) * (x2 * y0) + (-1 / 3) * (x2 * y1) + (2 / 3) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1 / 2) * (x2 * y0) + (-1 / 2) * (x2 * y1))\<^sup>2 + (1 / 12) * ((1) * (x2 * y0) + (1) * (x2 * y1) + (-2) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 10 (embudo:rectangulos, class 2 of E1, pairs [[2, 5]]): 11 forms, 10 squares.\<close>
lemma gram_cert_010:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1 / 2) * (x1 * y1) + (1 / 2) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1 / 2) * (x1 * y0) + (1 / 2) * (x1 * y2) + (1 / 2) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1 / 2) * (x1 * y0) + (1 / 2) * (x1 * y1) + (-1 / 2) * (x3 * y1))\<^sup>2 + (1 / 2) * ((1) * (x1 * y0) + (1 / 2) * (x1 * y1) + (1 / 2) * (x1 * y2) + (-1 / 2) * (x3 * y1) + (1 / 2) * (x3 * y2))\<^sup>2 + (3 / 8) * ((1) * (x1 * y1) + (-1) * (x1 * y2) + (1) * (x3 * y1) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1 / 4) * ((1) * (x3 * y1) + (-1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 11 (embudo:rectangulos, class 2 of E1, pairs [[5, 12]]): 11 forms, 10 squares.\<close>
lemma gram_cert_011:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1 / 2) * (x1 * y1) + (1 / 2) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1 / 2) * (x1 * y0) + (-1 / 2) * (x3 * y0))\<^sup>2 + (3 / 4) * ((1) * (x1 * y0) + (-1 / 3) * (x3 * y0) + (2 / 3) * (x3 * y1) + (2 / 3) * (x3 * y2))\<^sup>2 + (3 / 4) * ((1) * (x1 * y1) + (2 / 3) * (x3 * y0) + (-1 / 3) * (x3 * y1) + (2 / 3) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x1 * y2) + (-1 / 2) * (x3 * y0) + (-1 / 2) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1 / 12) * ((1) * (x3 * y0) + (1) * (x3 * y1) + (-2) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 12 (embudo:clasico, class 2 of E1, pairs [[5, 16]]): 11 forms, 7 squares.\<close>
lemma gram_cert_012:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x1 * y2) + (-1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x2 * y3) + (-1) * (x4 * y0))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 13 (embudo:clasico, class 2 of E1, pairs [[5, 18]]): 11 forms, 9 squares.\<close>
lemma gram_cert_013:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 14 (embudo:clasico, class 2 of E1, pairs [[7, 18]]): 11 forms, 7 squares.\<close>
lemma gram_cert_014:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y3 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x1 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x3 * y2) + (-1) * (x4 * y1))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 15 (embudo:clasico, class 0 of E1, pairs [[3, 9], [5, 11]]): 12 forms, 10 squares.\<close>
lemma gram_cert_015:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x1 * y1 + x2 * y3)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 16 (embudo:rectangulos, class 0 of E1, pairs [[3, 9], [9, 14]]): 12 forms, 11 squares.\<close>
lemma gram_cert_016:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x2 * y1 + x3 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x2 * y1) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 17 (embudo:rectangulos, class 0 of E1, pairs [[3, 9], [9, 16]]): 12 forms, 11 squares.\<close>
lemma gram_cert_017:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x2 * y1 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x2 * y1) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 18 (embudo:rectangulos, class 0 of E1, pairs [[3, 9], [9, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_018:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x2 * y1 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x2 * y1) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 19 (embudo:clasico, class 0 of E1, pairs [[3, 9], [10, 11]]): 12 forms, 11 squares.\<close>
lemma gram_cert_019:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x2 * y2 + x2 * y3)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x2 * y2) + (1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x0 * y3))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 20 (embudo:clasico, class 0 of E1, pairs [[3, 9], [10, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_020:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x2 * y2 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x2 * y1) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 21 (embudo:clasico, class 0 of E1, pairs [[3, 9], [11, 14]]): 12 forms, 11 squares.\<close>
lemma gram_cert_021:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x2 * y3 + x3 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x2 * y3) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x0 * y3))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 22 (embudo:clasico, class 0 of E1, pairs [[3, 9], [11, 17]]): 12 forms, 10 squares.\<close>
lemma gram_cert_022:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x2 * y3 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 23 (embudo:rectangulos, class 0 of E1, pairs [[5, 11], [5, 16]]): 12 forms, 9 squares.\<close>
lemma gram_cert_023:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y3)\<^sup>2 + (x1 * y1 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (2) * ((1) * (x1 * y1) + (1 / 2) * (x2 * y3) + (1 / 2) * (x3 * y3) + (1 / 2) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0) + (-1) * (x4 * y3))\<^sup>2 + (1 / 2) * ((1) * (x2 * y3) + (-1) * (x3 * y3) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 24 (embudo:clasico, class 0 of E1, pairs [[5, 11], [9, 16]]): 12 forms, 11 squares.\<close>
lemma gram_cert_024:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y3)\<^sup>2 + (x2 * y1 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1) * (x2 * y1) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 25 (embudo:clasico, class 0 of E1, pairs [[5, 11], [9, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_025:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y3)\<^sup>2 + (x2 * y1 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1) * (x2 * y1) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 26 (embudo:clasico, class 0 of E1, pairs [[5, 16], [9, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_026:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x4 * y0)\<^sup>2 + (x2 * y1 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x2 * y1) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1) + (-1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 27 (embudo:clasico, class 0 of E1, pairs [[5, 16], [11, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_027:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x4 * y0)\<^sup>2 + (x2 * y3 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x2 * y3) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 28 (embudo:rectangulos, class 0 of E1, pairs [[9, 11], [9, 16]]): 12 forms, 11 squares.\<close>
lemma gram_cert_028:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x2 * y3)\<^sup>2 + (x2 * y1 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0) + (-1) * (x4 * y3))\<^sup>2 + (2) * ((1) * (x2 * y1) + (1 / 2) * (x2 * y3) + (1 / 2) * (x4 * y0))\<^sup>2 + (1 / 2) * ((1) * (x2 * y3) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 29 (embudo:rectangulos, class 0 of E1, pairs [[9, 11], [9, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_029:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x2 * y3)\<^sup>2 + (x2 * y1 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (2) * ((1) * (x2 * y1) + (1 / 2) * (x2 * y3) + (1 / 2) * (x4 * y1) + (-1 / 2) * (x4 * y3))\<^sup>2 + (1 / 2) * ((1) * (x2 * y3) + (1) * (x4 * y1) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 30 (embudo:clasico, class 0 of E1, pairs [[9, 11], [10, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_030:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x2 * y3)\<^sup>2 + (x2 * y2 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1) + (1) * (x2 * y3) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x2 * y2) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 31 (embudo:rectangulos, class 0 of E1, pairs [[9, 14], [9, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_031:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x3 * y2)\<^sup>2 + (x2 * y1 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (2) * ((1) * (x2 * y1) + (1 / 2) * (x3 * y2) + (1 / 2) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x3 * y1) + (-1) * (x4 * y2))\<^sup>2 + (1 / 2) * ((1) * (x3 * y2) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 32 (embudo:clasico, class 0 of E1, pairs [[9, 14], [10, 12]]): 12 forms, 10 squares.\<close>
lemma gram_cert_032:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x3 * y2)\<^sup>2 + (x2 * y2 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x2 * y0) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x2 * y2) + (1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 33 (embudo:rectangulos, class 0 of E1, pairs [[9, 14], [10, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_033:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x3 * y2)\<^sup>2 + (x2 * y2 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-2 / 3) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1 / 3) * (x3 * y2) + (2 / 3) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x0 * y2) + (2 / 3) * (x2 * y0) + (1 / 3) * (x3 * y1) + (-2 / 3) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (5 / 9) * ((1) * (x2 * y0) + (-2 / 5) * (x3 * y1) + (4 / 5) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y1) + (1 / 3) * (x3 * y2) + (2 / 3) * (x4 * y2))\<^sup>2 + (5 / 9) * ((1) * (x2 * y2) + (6 / 5) * (x3 * y1) + (3 / 5) * (x4 * y1))\<^sup>2 + (7 / 9) * ((1) * (x3 * y2) + (3 / 7) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y3) + (-1 / 3) * (x4 * y2))\<^sup>2 + (6 / 7) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 34 (embudo:clasico, class 0 of E1, pairs [[9, 14], [11, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_034:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x3 * y2)\<^sup>2 + (x2 * y3 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1) + (1) * (x3 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3) + (-1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 35 (embudo:clasico, class 0 of E1, pairs [[9, 16], [11, 17]]): 12 forms, 10 squares.\<close>
lemma gram_cert_035:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x4 * y0)\<^sup>2 + (x2 * y3 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y1) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 36 (embudo:clasico, class 0 of E1, pairs [[9, 16], [12, 17]]): 12 forms, 10 squares.\<close>
lemma gram_cert_036:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x4 * y0)\<^sup>2 + (x3 * y0 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x2 * y0) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x3 * y1) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 37 (embudo:rectangulos, class 0 of E1, pairs [[9, 17], [12, 17]]): 12 forms, 11 squares.\<close>
lemma gram_cert_037:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y1 + x4 * y1)\<^sup>2 + (x3 * y0 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0) + (-1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x2 * y1) + (1) * (x3 * y0) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 38 (embudo:rectangulos, class 0 of E1, pairs [[11, 14], [11, 17]]): 12 forms, 9 squares.\<close>
lemma gram_cert_038:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y3 + x3 * y2)\<^sup>2 + (x2 * y3 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3) + (1) * (x3 * y2) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x3 * y1) + (-1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 39 (embudo:rectangulos, class 0 of E1, pairs [[11, 14], [14, 16]]): 12 forms, 11 squares.\<close>
lemma gram_cert_039:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x2 * y3 + x3 * y2)\<^sup>2 + (x3 * y2 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x2 * y3) + (1) * (x3 * y2) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 40 (embudo:rectangulos, class 1 of E1, pairs [[5, 18], [8, 18]]): 12 forms, 9 squares.\<close>
lemma gram_cert_040:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x4 * y2)\<^sup>2 + (x2 * y0 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x2 * y0) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y3) + (-1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 41 (embudo:rectangulos, class 2 of E1, pairs [[2, 3], [2, 9]]): 12 forms, 11 squares.\<close>
lemma gram_cert_041:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x0 * y3)\<^sup>2 + (x0 * y2 + x2 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1) * (x2 * y3))\<^sup>2 + (2) * ((1) * (x0 * y2) + (1 / 2) * (x0 * y3) + (1 / 2) * (x2 * y1))\<^sup>2 + (1 / 2) * ((1) * (x0 * y3) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 42 (embudo:rectangulos, class 2 of E1, pairs [[2, 7], [2, 16]]): 12 forms, 11 squares.\<close>
lemma gram_cert_042:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y3)\<^sup>2 + (x0 * y2 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (2) * ((1) * (x0 * y2) + (1 / 2) * (x1 * y3) + (1 / 2) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1 / 2) * ((1) * (x1 * y3) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 43 (embudo:rectangulos, class 2 of E1, pairs [[2, 7], [3, 5]]): 12 forms, 11 squares.\<close>
lemma gram_cert_043:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y3)\<^sup>2 + (x0 * y3 + x1 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-2 / 3) * (x1 * y1) + (1 / 3) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x0 * y1) + (2 / 3) * (x1 * y0) + (1 / 3) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1 / 3) * (x1 * y0) + (2 / 3) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (2 / 3) * (x1 * y1) + (1 / 3) * (x1 * y2))\<^sup>2 + (4 / 9) * ((1) * (x1 * y0) + (3 / 2) * (x2 * y3))\<^sup>2 + (1 / 9) * ((1) * (x1 * y1) + (3) * (x3 * y2))\<^sup>2 + (7 / 9) * ((1) * (x1 * y2) + (-3 / 7) * (x3 * y1))\<^sup>2 + (4 / 9) * ((1) * (x1 * y3) + (-3 / 2) * (x2 * y0))\<^sup>2 + (6 / 7) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 44 (embudo:clasico, class 2 of E1, pairs [[2, 7], [3, 12]]): 12 forms, 11 squares.\<close>
lemma gram_cert_044:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y3)\<^sup>2 + (x0 * y3 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x1 * y2) + (1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 45 (embudo:clasico, class 2 of E1, pairs [[2, 7], [3, 18]]): 12 forms, 10 squares.\<close>
lemma gram_cert_045:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y3)\<^sup>2 + (x0 * y3 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x3 * y2) + (-1) * (x4 * y1))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 46 (embudo:rectangulos, class 2 of E1, pairs [[2, 7], [5, 7]]): 12 forms, 11 squares.\<close>
lemma gram_cert_046:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y3)\<^sup>2 + (x1 * y1 + x1 * y3)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x1 * y1) + (1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 47 (embudo:clasico, class 2 of E1, pairs [[2, 7], [5, 15]]): 12 forms, 11 squares.\<close>
lemma gram_cert_047:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y3)\<^sup>2 + (x1 * y1 + x3 * y3)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x1 * y3) + (1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 48 (embudo:rectangulos, class 2 of E1, pairs [[2, 7], [7, 12]]): 12 forms, 9 squares.\<close>
lemma gram_cert_048:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y3)\<^sup>2 + (x1 * y3 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x1 * y3) + (1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 49 (embudo:rectangulos, class 2 of E1, pairs [[2, 9], [2, 16]]): 12 forms, 11 squares.\<close>
lemma gram_cert_049:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x2 * y1)\<^sup>2 + (x0 * y2 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (2) * ((1) * (x0 * y2) + (1 / 2) * (x2 * y1) + (1 / 2) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0) + (-1) * (x4 * y1))\<^sup>2 + (1 / 2) * ((1) * (x2 * y1) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 50 (embudo:clasico, class 2 of E1, pairs [[2, 9], [10, 16]]): 12 forms, 11 squares.\<close>
lemma gram_cert_050:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x2 * y1)\<^sup>2 + (x2 * y2 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x2 * y2) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 51 (embudo:clasico, class 2 of E1, pairs [[2, 9], [10, 18]]): 12 forms, 11 squares.\<close>
lemma gram_cert_051:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x2 * y1)\<^sup>2 + (x2 * y2 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x2 * y2) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 52 (embudo:rectangulos, class 2 of E1, pairs [[5, 7], [5, 10]]): 12 forms, 11 squares.\<close>
lemma gram_cert_052:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x1 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (2) * ((1) * (x1 * y1) + (1 / 2) * (x1 * y3) + (1 / 2) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x1 * y2) + (-1) * (x2 * y3))\<^sup>2 + (1 / 2) * ((1) * (x1 * y3) + (1) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 53 (embudo:rectangulos, class 2 of E1, pairs [[5, 7], [7, 12]]): 12 forms, 11 squares.\<close>
lemma gram_cert_053:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x1 * y3)\<^sup>2 + (x1 * y3 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x1 * y3) + (1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 54 (embudo:rectangulos, class 2 of E1, pairs [[5, 7], [7, 15]]): 12 forms, 11 squares.\<close>
lemma gram_cert_054:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x1 * y3)\<^sup>2 + (x1 * y3 + x3 * y3)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x1 * y3) + (1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 55 (embudo:rectangulos, class 2 of E1, pairs [[5, 10], [5, 15]]): 12 forms, 9 squares.\<close>
lemma gram_cert_055:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 + (x1 * y1 + x3 * y3)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x2 * y2) + (1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3) + (-1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 56 (embudo:clasico, class 2 of E1, pairs [[5, 10], [9, 18]]): 12 forms, 10 squares.\<close>
lemma gram_cert_056:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 + (x2 * y1 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y2) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 57 (embudo:rectangulos, class 2 of E1, pairs [[5, 10], [10, 16]]): 12 forms, 11 squares.\<close>
lemma gram_cert_057:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 + (x2 * y2 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x2 * y2) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 58 (embudo:rectangulos, class 2 of E1, pairs [[5, 10], [10, 18]]): 12 forms, 11 squares.\<close>
lemma gram_cert_058:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 + (x2 * y2 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x2 * y2) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y2) + (-1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 59 (embudo:clasico, class 0 of E1, pairs [[3, 9], [5, 14], [10, 12]]): 13 forms, 11 squares.\<close>
lemma gram_cert_059:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x1 * y1 + x3 * y2)\<^sup>2 + (x2 * y2 + x3 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x0 * y3) + (-1) * (x1 * y0) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x2 * y0) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 60 (embudo:clasico, class 0 of E1, pairs [[3, 9], [5, 16], [6, 11]]): 13 forms, 11 squares.\<close>
lemma gram_cert_060:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x1 * y1 + x4 * y0)\<^sup>2 + (x1 * y2 + x2 * y3)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x1 * y2) + (1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2) + (-1) * (x1 * y1) + (-1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x0 * y3))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 61 (embudo:rectangulos, class 0 of E1, pairs [[3, 9], [10, 12], [12, 17]]): 13 forms, 11 squares.\<close>
lemma gram_cert_061:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x2 * y1)\<^sup>2 + (x2 * y2 + x3 * y0)\<^sup>2 + (x3 * y0 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1 / 2) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1 / 2) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (1) * (x2 * y1) + (-1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y2) + (1) * (x3 * y0) + (1) * (x4 * y1))\<^sup>2 + (3 / 4) * ((1) * (x3 * y0))\<^sup>2 + (3 / 4) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 62 (embudo:rectangulos, class 0 of E1, pairs [[5, 11], [5, 14], [10, 17]]): 13 forms, 9 squares.\<close>
lemma gram_cert_062:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y3)\<^sup>2 + (x1 * y1 + x3 * y2)\<^sup>2 + (x2 * y2 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0) + (-1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x2 * y3) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y2) + (-1) * (x3 * y3) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x3 * y1) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 63 (embudo:clasico, class 0 of E1, pairs [[5, 11], [6, 17], [9, 14]]): 13 forms, 12 squares.\<close>
lemma gram_cert_063:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y3)\<^sup>2 + (x1 * y2 + x4 * y1)\<^sup>2 + (x2 * y1 + x3 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y2) + (-1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1) * (x2 * y1) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 64 (embudo:rectangulos, class 0 of E1, pairs [[5, 11], [9, 14], [14, 16]]): 13 forms, 12 squares.\<close>
lemma gram_cert_064:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y3)\<^sup>2 + (x2 * y1 + x3 * y2)\<^sup>2 + (x3 * y2 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1 / 2) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1 / 2) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (3 / 4) * ((1) * (x1 * y0) + (-2 / 3) * (x2 * y3) + (2 / 3) * (x4 * y3))\<^sup>2 + (3 / 4) * ((1) * (x1 * y1) + (2 / 3) * (x2 * y3) + (2 / 3) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1 / 2) * (x2 * y0) + (1 / 2) * (x2 * y1) + (-1 / 2) * (x3 * y1) + (-1 / 2) * (x4 * y0))\<^sup>2 + (3 / 4) * ((1) * (x2 * y0) + (-1 / 3) * (x2 * y1) + (1 / 3) * (x3 * y1) + (1 / 3) * (x4 * y0))\<^sup>2 + (2 / 3) * ((1) * (x2 * y1) + (1 / 2) * (x3 * y1) + (3 / 2) * (x3 * y2) + (1 / 2) * (x4 * y0))\<^sup>2 + (1 / 3) * ((1) * (x2 * y3) + (-1) * (x3 * y3) + (1) * (x4 * y3))\<^sup>2 + (1 / 2) * ((1) * (x3 * y1) + (-1) * (x3 * y2) + (-1) * (x4 * y0))\<^sup>2 + (1 / 3) * ((1) * (x3 * y3) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 65 (embudo:rectangulos, class 0 of E1, pairs [[5, 14], [9, 16], [11, 14]]): 13 forms, 11 squares.\<close>
lemma gram_cert_065:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x3 * y2)\<^sup>2 + (x2 * y1 + x4 * y0)\<^sup>2 + (x2 * y3 + x3 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x2 * y3) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1) * (x2 * y1) + (-1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 66 (embudo:rectangulos, class 0 of E1, pairs [[5, 14], [9, 17], [11, 14]]): 13 forms, 12 squares.\<close>
lemma gram_cert_066:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x3 * y2)\<^sup>2 + (x2 * y1 + x4 * y1)\<^sup>2 + (x2 * y3 + x3 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1 / 2) * (x2 * y3) + (1) * (x3 * y2) + (1 / 2) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (-1 / 2) * (x2 * y1) + (-1 / 2) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (3 / 4) * ((1) * (x2 * y1) + (1) * (x4 * y1))\<^sup>2 + (3 / 4) * ((1) * (x2 * y3) + (2 / 3) * (x3 * y2) + (-1 / 3) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (2 / 3) * ((1) * (x3 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y3) + (-1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 67 (embudo:rectangulos, class 0 of E1, pairs [[5, 14], [11, 17], [14, 16]]): 13 forms, 11 squares.\<close>
lemma gram_cert_067:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x3 * y2)\<^sup>2 + (x2 * y3 + x4 * y1)\<^sup>2 + (x3 * y2 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x2 * y3) + (-1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x3 * y2) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 68 (embudo:especial+cara_racional, class 0 of E1, pairs [[5, 16], [10, 12], [10, 17]]): 13 forms, 11 squares.\<close>
lemma gram_cert_068:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x4 * y0)\<^sup>2 + (x2 * y2 + x3 * y0)\<^sup>2 + (x2 * y2 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1 / 2) * (x3 * y1) + (-1 / 2) * (x3 * y3) + (1 / 4) * (x4 * y1) + (-1 / 4) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x1 * y1) + (-1 / 2) * (x3 * y0) + (3 / 4) * (x4 * y0) + (1 / 2) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x1 * y3) + (1 / 2) * (x3 * y0) + (1 / 4) * (x4 * y0) + (-1 / 2) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0) + (-1 / 2) * (x4 * y2))\<^sup>2 + (2) * ((1) * (x2 * y2) + (1 / 2) * (x3 * y0) + (1 / 4) * (x4 * y0) + (1 / 2) * (x4 * y1))\<^sup>2 + (3 / 4) * ((1) * (x3 * y1) + (1 / 3) * (x3 * y3) + (-1 / 3) * (x4 * y0) + (-1 / 6) * (x4 * y1) + (5 / 6) * (x4 * y3))\<^sup>2 + (2 / 3) * ((1) * (x3 * y3) + (1 / 2) * (x4 * y0) + (-1 / 2) * (x4 * y1) + (-1 / 2) * (x4 * y3))\<^sup>2 + (3 / 4) * ((1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 69 (embudo:rectangulos, class 1 of E1, pairs [[5, 10], [5, 16], [8, 18]]): 13 forms, 12 squares.\<close>
lemma gram_cert_069:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 + (x1 * y1 + x4 * y0)\<^sup>2 + (x2 * y0 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1 / 2) * (x2 * y1))\<^sup>2 + (2) * ((1) * (x1 * y1) + (-1 / 4) * (x2 * y0) + (1 / 2) * (x2 * y2) + (1 / 2) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (7 / 8) * ((1) * (x2 * y0) + (2 / 7) * (x2 * y2) + (2 / 7) * (x4 * y0))\<^sup>2 + (3 / 4) * ((1) * (x2 * y1))\<^sup>2 + (3 / 7) * ((1) * (x2 * y2) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x3 * y3) + (-1) * (x4 * y2))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 70 (embudo:clasico, class 1 of E1, pairs [[5, 10], [6, 16], [8, 17]]): 13 forms, 12 squares.\<close>
lemma gram_cert_070:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 + (x1 * y2 + x4 * y0)\<^sup>2 + (x2 * y0 + x4 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y2) + (1) * (x2 * y1) + (1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 71 (embudo:clasico, class 1 of E1, pairs [[5, 10], [6, 16], [17, 18]]): 13 forms, 12 squares.\<close>
lemma gram_cert_071:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 + (x1 * y2 + x4 * y0)\<^sup>2 + (x4 * y1 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x4 * y1) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y1) + (-1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 72 (embudo:clasico, class 1 of E1, pairs [[5, 10], [6, 17], [16, 18]]): 13 forms, 12 squares.\<close>
lemma gram_cert_072:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x2 * y2)\<^sup>2 + (x1 * y2 + x4 * y1)\<^sup>2 + (x4 * y0 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (-1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1) + (1) * (x4 * y0) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y2) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y2))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 73 (embudo:rectangulos, class 1 of E1, pairs [[5, 16], [12, 17], [17, 18]]): 13 forms, 12 squares.\<close>
lemma gram_cert_073:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y1)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y2)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y3)\<^sup>2 + (x1 * y1 + x4 * y0)\<^sup>2 + (x3 * y0 + x4 * y1)\<^sup>2 + (x4 * y1 + x4 * y2)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y0) + (1) * (x4 * y1) + (1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x3 * y2) + (-1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 74 (embudo:rectangulos, class 2 of E1, pairs [[2, 7], [7, 9], [10, 16]]): 13 forms, 11 squares.\<close>
lemma gram_cert_074:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x1 * y3)\<^sup>2 + (x1 * y3 + x2 * y1)\<^sup>2 + (x2 * y2 + x4 * y0)\<^sup>2 = (1) * ((1) * (x0 * y0) + (1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x0 * y1) + (-1) * (x2 * y2) + (-1) * (x4 * y0))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x1 * y3) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y2))\<^sup>2 + (1) * ((1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 75 (embudo:rectangulos, class 2 of E1, pairs [[2, 9], [3, 12], [7, 9]]): 13 forms, 11 squares.\<close>
lemma gram_cert_075:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y2)\<^sup>2 + (x2 * y0)\<^sup>2 + (x2 * y3)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y2)\<^sup>2 + (x4 * y1)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y2 + x2 * y1)\<^sup>2 + (x0 * y3 + x3 * y0)\<^sup>2 + (x1 * y3 + x2 * y1)\<^sup>2 = (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x1 * y3) + (1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x0 * y3) + (-1) * (x1 * y2) + (1) * (x3 * y0))\<^sup>2 + (1) * ((1) * (x1 * y0) + (1) * (x3 * y2))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x2 * y1))\<^sup>2 + (1) * ((1) * (x2 * y3))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x4 * y1))\<^sup>2 + (1) * ((1) * (x4 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

end
