(*  Title:      Extreme_Not_Minimal.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    A representation with three independent squares whose Gram matrix is extreme can still be shortened.
*)

theory Extreme_Not_Minimal
  imports "HOL-Analysis.Analysis"
begin

lemma extreme_not_minimal_identity:
  fixes x0 x1 y0 y1 :: real
  shows "(x0*y0 + x1*y1)^2 + 2*(x0*y1)^2 + 2*(x1*y0)^2
       = (x0*y0 - x1*y1)^2 + 2*(x0*y1 + x1*y0)^2"
  by (simp add: power2_eq_square algebra_simps)

lemma extreme_form_not_a_square:
  "\<not> (\<exists>p q r s :: real. \<forall>x0 x1 y0 y1 :: real.
      (x0*y0 + x1*y1)^2 + 2*(x0*y1)^2 + 2*(x1*y0)^2
      = (p*(x0*y0) + q*(x0*y1) + r*(x1*y0) + s*(x1*y1))^2)"
proof
  assume "\<exists>p q r s :: real. \<forall>x0 x1 y0 y1 :: real.
      (x0*y0 + x1*y1)^2 + 2*(x0*y1)^2 + 2*(x1*y0)^2
      = (p*(x0*y0) + q*(x0*y1) + r*(x1*y0) + s*(x1*y1))^2"
  then obtain p q r s :: real where h: "\<forall>x0 x1 y0 y1 :: real.
      (x0*y0 + x1*y1)^2 + 2*(x0*y1)^2 + 2*(x1*y0)^2
      = (p*(x0*y0) + q*(x0*y1) + r*(x1*y0) + s*(x1*y1))^2" by blast
  have h10: "1 = p^2" using h[THEN spec[of _ 1], THEN spec[of _ 0], THEN spec[of _ 1], THEN spec[of _ 0]] by (simp; linarith)
  have h01: "2 = q^2" using h[THEN spec[of _ 1], THEN spec[of _ 0], THEN spec[of _ 0], THEN spec[of _ 1]] by (simp; linarith)
  have h11: "3 = (p + q)^2" using h[THEN spec[of _ 1], THEN spec[of _ 0], THEN spec[of _ 1], THEN spec[of _ 1]] by (simp; linarith)
  have "p*q = 0" using h10 h01 h11 by (simp add: power2_eq_square algebra_simps)
  then have "p^2 * q^2 = 0" by (simp add: power2_eq_square algebra_simps)
  then show False using h10 h01 by simp
qed

end
