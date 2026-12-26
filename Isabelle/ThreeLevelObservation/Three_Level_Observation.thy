(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* Codex GPT-6, versión y esfuerzo no expuestos, hilo principal.
   Three-level moment observation on the saturation plane. We prove
   injectivity for unequal weights and parameterize the whole kernel
   for equal weights. The 15 directly reconstructed real coordinates
   are retained unchanged. The reduction from measured Fourier data,
   existence of a positive measure and the threshold are not assumed
   to follow from this algebraic statement. *)
theory Three_Level_Observation
  imports Complex_Main
begin

datatype omitted = Ozero | Oone | Otwo
type_synonym basic = "omitted \<Rightarrow> bool \<Rightarrow> real \<times> real"
type_synonym direct = "(real \<times> real \<times> real) \<times> (omitted \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> real)"

locale three_level =
  fixes p q r x u v :: real
  assumes pos: "0 < p" "0 < q" "0 < r" "0 < x" "0 < u" "0 < v"
    and sq: "u^2 = 1 + x * (p^2-q^2)" "v^2 = 1 + x * (p^2-r^2)"
begin

definition row where
  "row k a b = ((case k of Ozero \<Rightarrow> u*a + v*b | Oone \<Rightarrow> a | Otwo \<Rightarrow> b),
                 p*(u*a + v*b) + q*a + r*b)"

definition obs :: "direct \<times> basic \<Rightarrow> direct \<times> basic" where
  "obs z = (fst z, \<lambda>k c. row k (fst (snd z k c)) (snd (snd z k c)))"

lemma factor:
  "(u*r-v*q)*(u*r+v*q) = (r-q)*(r+q)*(1+x*p^2)"
proof -
  have "(u*r-v*q)*(u*r+v*q) = u^2*r^2-v^2*q^2"
    by (simp add: power2_eq_square algebra_simps)
  also have "... = (r-q)*(r+q)*(1+x*p^2)"
    by (simp only: sq; simp add: power2_eq_square algebra_simps)
  finally show ?thesis .
qed

lemma singular: "u*r-v*q = 0 \<longleftrightarrow> q=r"
proof -
  have h: "0 < u*r+v*q" using pos by (intro add_pos_pos mult_pos_pos)
  have k: "0 < 1+x*p^2" unfolding power2_eq_square
    by (rule add_pos_pos[OF zero_less_one mult_pos_pos[OF pos(4) mult_pos_pos[OF pos(1) pos(1)]]])
  have j: "0 < r+q" using pos by linarith
  have eq: "(u*r-v*q)*(u*r+v*q) = 0 \<longleftrightarrow> (r-q)*(r+q)*(1+x*p^2) = 0"
    by (simp only: factor)
  show ?thesis using eq by (auto simp: less_imp_neq[OF h, symmetric] less_imp_neq[OF k, symmetric] less_imp_neq[OF j, symmetric])
qed

lemma equal_scale: "q=r \<Longrightarrow> u=v"
  proof -
  assume h: "q=r"
  have k: "u^2=v^2" by (simp only: sq h)
  have "(u-v)*(u+v)=0" using k unfolding power2_eq_square by (simp add: algebra_simps)
  moreover have "0 < u+v" using pos by linarith
  ultimately show "u=v" by auto
qed

lemma row_zero:
  "row k a b = (0,0) \<longleftrightarrow>
    (if k=Ozero \<and> q=r then b = -a else a=0 \<and> b=0)"
proof (cases k)
  case Ozero
  show ?thesis
  proof (cases "q=r")
    case True
    have uv: "u=v" by (rule equal_scale[OF True])
    have iff: "v*a+v*b=0 \<longleftrightarrow> b= -a"
      using pos(6) by (simp flip: distrib_left; linarith)
    show ?thesis unfolding row_def by (auto simp: Ozero True uv iff)
  next
    case False
    have d: "u*r-v*q \<noteq> 0" using singular False by blast
    show ?thesis
    proof
      assume "row k a b=(0,0)"
      then have h: "u*a+v*b=0" "q*a+r*b=0" by (auto simp: Ozero row_def)
      have "(u*r-v*q)*a = r*(u*a+v*b)-v*(q*a+r*b)"
        by (simp add: algebra_simps)
      then have ha: "a=0" using h d by simp
      have "b=0" using h(1) ha pos(6) by auto
      with ha show "if k=Ozero \<and> q=r then b= -a else a=0 \<and> b=0" by simp
    next
      show "(if k=Ozero \<and> q=r then b= -a else a=0 \<and> b=0) \<Longrightarrow> row k a b=(0,0)"
        by (simp add: False row_def Ozero)
    qed
  qed
next
  case Oone
  have h: "0 < p*v+r" using pos by (intro add_pos_pos mult_pos_pos)
  show ?thesis by (auto simp: Oone row_def mult.assoc[symmetric] distrib_right[symmetric] less_imp_neq[OF h, symmetric])
next
  case Otwo
  have h: "0 < p*u+q" using pos by (intro add_pos_pos mult_pos_pos)
  show ?thesis by (auto simp: Otwo row_def mult.assoc[symmetric] distrib_right[symmetric] less_imp_neq[OF h, symmetric])
qed

lemma row_same:
  "row k a b = row k c d \<longleftrightarrow> row k (a-c) (b-d) = (0,0)"
  by (cases k; simp add: row_def algebra_simps; (intro iffI conjI; (elim conjE)?; linarith))

theorem observation_fibres:
  "obs (D,A) = obs (E,B) \<longleftrightarrow>
   D=E \<and> (\<forall>k c. if k=Ozero \<and> q=r then
      snd (A k c)-snd (B k c) = -(fst (A k c)-fst (B k c))
    else A k c = B k c)"
  by (simp only: obs_def prod.inject fst_conv snd_conv fun_eq_iff row_same row_zero;
      simp add: prod_eq_iff)

theorem observation_injective: "inj obs \<longleftrightarrow> q \<noteq> r"
proof
  assume h: "inj obs"
  let ?A = "(\<lambda>k c. if k=Ozero then (1,-1) else (0,0)) :: basic"
  let ?B = "(\<lambda>k c. (0,0)) :: basic"
  let ?D = "undefined :: direct"
  show "q \<noteq> r"
  proof
    assume "q=r"
    then have same: "obs (?D,?A) = obs (?D,?B)" unfolding observation_fibres by simp
    have e: "?A = ?B" using injD[OF h same] by simp
    have "?A Ozero True = ?B Ozero True" using e unfolding fun_eq_iff by blast
    then show False by simp
  qed
next
  assume h: "q \<noteq> r"
  show "inj obs" by (auto simp: inj_def observation_fibres h fun_eq_iff)
qed

end
end
