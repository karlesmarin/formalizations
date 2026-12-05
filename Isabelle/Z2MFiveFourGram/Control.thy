(*  Title:      Control.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Note: C. Marín, Exact values of the extended second-order Zarankiewicz number z_2M(m,4) for m = 5, 6, 7, Zenodo, doi:10.5281/zenodo.24853141.
*)

theory Control
  imports Complex_Main
begin

text \<open>Certificate 0 (embudo:clasico, class 0 of E1, pairs [[3, 5]]): 11 forms, 9 squares.\<close>
lemma gram_cert_000:
  fixes x0 x1 x2 x3 x4 y0 y1 y2 y3 :: real
  shows "(x0 * y0)\<^sup>2 + (x0 * y1)\<^sup>2 + (x0 * y2)\<^sup>2 + (x1 * y0)\<^sup>2 + (x1 * y3)\<^sup>2 + (x2 * y0)\<^sup>2 + (x3 * y1)\<^sup>2 + (x3 * y3)\<^sup>2 + (x4 * y2)\<^sup>2 + (x4 * y3)\<^sup>2 + (x0 * y3 + x1 * y1)\<^sup>2 = (2) * (x0 * y0)\<^sup>2 + (1) * ((1) * (x0 * y0))\<^sup>2 + (1) * ((1) * (x0 * y1) + (1) * (x1 * y3))\<^sup>2 + (1) * ((1) * (x0 * y2) + (1) * (x4 * y3))\<^sup>2 + (1) * ((1) * (x0 * y3) + (-1) * (x4 * y2))\<^sup>2 + (1) * ((1) * (x1 * y0))\<^sup>2 + (1) * ((1) * (x1 * y1))\<^sup>2 + (1) * ((1) * (x2 * y0))\<^sup>2 + (1) * ((1) * (x3 * y1))\<^sup>2 + (1) * ((1) * (x3 * y3))\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

text \<open>Certificate 1 (embudo:clasico, class 0 of E1, pairs [[3, 12]]): 11 forms, 9 squares.\<close>

end
