(*  Title:      Ducci_Zeno.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    The quantum Ducci walk with memory proposed by J. M. Rodríguez Caballero (Mathstodon, 14 Dec 2026):
    the first-click probability at the second cycle is zero.  Built on the AFP entries Registers,
    Complex_Bounded_Operators and Hilbert_Space_Tensor_Product.
*)
section \<open>Quantum Ducci walk with memory: P(T=2) = 0\<close>

theory Ducci_Zeno
  imports Registers.Quantum
begin

unbundle cblinfun_syntax

text \<open>
  Model (J. M. Rodriguez Caballero, 14 Dec 2026).  Signal x in (Z/5)^6, controls eps in {-1,+1}^6 (bit 0 = -1,
  bit 1 = +1), memory S a subset of Omega = (Z/5)^6 / rotations.  One cycle is U = U_shift o U_BS followed by the
  instrument K1 = Pi o U, K0 = W o (1 - Pi) o U.  We prove  norm (K1 K0 Psi0) = 0, i.e. P(T=2) = 0, for this
  instance: modulus 5, length 6, x0 the unit impulse at site 0, all controls at -1, S0 = {q x0}.  The stopping
  probability P(T=1) = 1/4 is not proved here (it is checked numerically in simular.py).
\<close>

subsection \<open>Z/5 and six-tuples\<close>

typedef z5 = "{0..<5::nat}" by (rule exI[of _ 0]) simp

definition z :: "nat \<Rightarrow> z5" where "z n = Abs_z5 (n mod 5)"

lemma Rep_z: "Rep_z5 (z n) = n mod 5"
  by (simp add: z_def Abs_z5_inverse)

lemma z_eq_iff[simp]: "z a = z b \<longleftrightarrow> a mod 5 = b mod 5"
proof
  assume "z a = z b"
  then have "Rep_z5 (z a) = Rep_z5 (z b)" by simp
  then show "a mod 5 = b mod 5" by (simp add: Rep_z)
next
  assume "a mod 5 = b mod 5"
  then show "z a = z b" by (simp add: z_def)
qed

lemma z_surj: "\<exists>n. a = z n"
  by (metis Rep_z5 Rep_z5_inverse Rep_z atLeastLessThan_iff mod_less)

instance z5 :: finite
proof
  have "UNIV = z ` {0..<5}"
  proof (auto)
    fix a :: z5
    obtain n where "a = z n" using z_surj by blast
    then show "a \<in> z ` {0..<5}"
      by (metis atLeast0LessThan image_eqI lessThan_iff mod_less_divisor z_eq_iff zero_less_numeral mod_mod_trivial)
  qed
  then show "finite (UNIV :: z5 set)" by (metis finite_atLeastLessThan finite_imageI)
qed

definition add5 :: "z5 \<Rightarrow> z5 \<Rightarrow> z5" where "add5 a b = z (Rep_z5 a + Rep_z5 b)"

lemma add5_z[simp]: "add5 (z a) (z b) = z (a + b)"
  by (simp add: add5_def Rep_z mod_add_eq)

type_synonym 'a v6 = "'a \<times> 'a \<times> 'a \<times> 'a \<times> 'a \<times> 'a"
type_synonym sig = "z5 v6"
type_synonym ctrl = "bit v6"

lemma bit_cases2 [case_names zero one]: "(b = 0 \<Longrightarrow> P) \<Longrightarrow> (b = 1 \<Longrightarrow> P) \<Longrightarrow> P" for b :: bit
  by (metis bit_not_zero_iff)

lemma UNIV_bit: "(UNIV :: bit set) = {0, 1}"
  by (auto intro: bit_cases2)

lemma sum_bit: "(\<Sum>b\<in>(UNIV::bit set). f b) = f 0 + f 1"
  by (simp add: UNIV_bit)

lemma sum_prod_univ: "(\<Sum>p\<in>(UNIV::('a::finite \<times> 'b::finite) set). f p) = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. f (a,b))"
proof -
  have "(\<Sum>p\<in>(UNIV::('a \<times> 'b) set). f p) = (\<Sum>p\<in>UNIV \<times> UNIV. f p)" by simp
  also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. f (a,b))"
    by (simp add: sum.cartesian_product)
  finally show ?thesis .
qed

lemma sum_ctrl: "(\<Sum>e\<in>(UNIV::ctrl set). f e) =
  (\<Sum>a0\<in>UNIV. \<Sum>a1\<in>UNIV. \<Sum>a2\<in>UNIV. \<Sum>a3\<in>UNIV. \<Sum>a4\<in>UNIV. \<Sum>a5\<in>UNIV. f (a0,a1,a2,a3,a4,a5))"
  by (simp add: sum_prod_univ)

subsection \<open>The ring step (shift)\<close>

definition sel6 :: "'a v6 \<Rightarrow> nat \<Rightarrow> 'a" where
  "sel6 v i = (case v of (a0,a1,a2,a3,a4,a5) \<Rightarrow>
      if i mod 6 = 0 then a0 else if i mod 6 = 1 then a1 else if i mod 6 = 2 then a2
      else if i mod 6 = 3 then a3 else if i mod 6 = 4 then a4 else a5)"

text \<open>neighbour index: eps = +1 (bit 1) goes to i+1, eps = -1 (bit 0) to i-1 (mod 6).\<close>
definition nb :: "bit \<Rightarrow> nat \<Rightarrow> nat" where "nb b i = (if b = 1 then i + 1 else i + 5)"

text \<open>even sites: y_i = x_i + x_{i+eps_i}; odd sites unchanged.\<close>
definition ystep :: "sig \<Rightarrow> ctrl \<Rightarrow> sig" where
  "ystep x e = (case e of (e0,e1,e2,e3,e4,e5) \<Rightarrow>
     (add5 (sel6 x 0) (sel6 x (nb e0 0)), sel6 x 1,
      add5 (sel6 x 2) (sel6 x (nb e2 2)), sel6 x 3,
      add5 (sel6 x 4) (sel6 x (nb e4 4)), sel6 x 5))"

text \<open>odd sites: x'_j = y_j + y_{j+eps_j}; even sites keep y.\<close>
definition shift :: "sig \<Rightarrow> ctrl \<Rightarrow> sig" where
  "shift x e = (case e of (e0,e1,e2,e3,e4,e5) \<Rightarrow>
     (let y = ystep x e in
     (sel6 y 0, add5 (sel6 y 1) (sel6 y (nb e1 1)),
      sel6 y 2, add5 (sel6 y 3) (sel6 y (nb e3 3)),
      sel6 y 4, add5 (sel6 y 5) (sel6 y (nb e5 5)))))"

subsection \<open>Rotation orbits: Omega = (Z/5)^6 / (Z/6)\<close>

definition rot :: "nat \<Rightarrow> sig \<Rightarrow> sig" where
  "rot k x = (sel6 x k, sel6 x (k+1), sel6 x (k+2), sel6 x (k+3), sel6 x (k+4), sel6 x (k+5))"

lemma sel6_cong: "n mod 6 = m mod 6 \<Longrightarrow> sel6 v n = sel6 v m"
  by (simp add: sel6_def split: prod.split)

lemma sel6_rot: "sel6 (rot k x) i = sel6 x (k + i)"
proof -
  have a: "sel6 (rot k x) i = sel6 (rot k x) (i mod 6)" by (rule sel6_cong) simp
  have b: "sel6 x (k + i mod 6) = sel6 x (k + i)" by (rule sel6_cong) (metis mod_add_right_eq)
  have c: "sel6 (rot k x) j = sel6 x (k + j)" if "j < 6" for j
  proof -
    have "j = 0 \<or> j = 1 \<or> j = 2 \<or> j = 3 \<or> j = 4 \<or> j = 5" using that by arith
    then show ?thesis by (elim disjE) (simp_all add: rot_def sel6_def)
  qed
  have "i mod 6 < 6" by simp
  then show ?thesis using a b c[of "i mod 6"] by simp
qed

lemma mod6_shift: fixes k m j :: nat assumes "k mod 6 = m mod 6" shows "(k + j) mod 6 = (m + j) mod 6"
  by (metis assms mod_add_left_eq)

lemma rot_cong: fixes k m :: nat assumes "k mod 6 = m mod 6" shows "rot k x = rot m x"
  unfolding rot_def prod.inject
  by (intro conjI sel6_cong) ((rule assms | rule mod6_shift[OF assms])+)

lemma rot_zero[simp]: "rot 0 x = x"
  by (cases x) (simp add: rot_def sel6_def)

lemma rot_rot: "rot l (rot k x) = rot (l + k) x"
proof -
  define y where "y = rot k x"
  have sy: "\<And>i. sel6 y i = sel6 x (k + i)" by (simp add: y_def sel6_rot)
  show ?thesis
    unfolding y_def[symmetric] rot_def[of l y] rot_def[of "l+k" x] prod.inject sy
    by (intro conjI sel6_cong) (simp add: algebra_simps)+
qed

definition eqv :: "sig \<Rightarrow> sig \<Rightarrow> bool" where "eqv x y \<longleftrightarrow> (\<exists>k. y = rot k x)"

lemma equivp_eqv: "equivp eqv"
proof (rule equivpI)
  show "reflp eqv" by (auto simp: reflp_def eqv_def intro: exI[of _ 0])
  show "symp eqv"
  proof (rule sympI)
    fix x y assume "eqv x y"
    then obtain k where y: "y = rot k x" by (auto simp: eqv_def)
    have "rot (6 * k + (6 - k mod 6)) y = x"
    proof -
      have "rot (6 * k + (6 - k mod 6)) y = rot (6 * k + (6 - k mod 6) + k) x" by (simp add: y rot_rot)
      also have "\<dots> = rot 0 x" by (rule rot_cong) presburger
      finally show ?thesis by simp
    qed
    then show "eqv y x" by (auto simp: eqv_def)
  qed
  show "transp eqv"
    by (auto simp: transp_def eqv_def rot_rot intro: exI[of _ "_ + _"])
qed

quotient_type orb = sig / eqv by (rule equivp_eqv)

definition q :: "sig \<Rightarrow> orb" where "q = abs_orb"

lemma q_eq_iff: "q x = q y \<longleftrightarrow> eqv x y"
  using equivp_eqv by (simp add: q_def orb.abs_eq_iff equivp_reflp)

lemma eqv_iff6: "eqv x y \<longleftrightarrow> y = rot 0 x \<or> y = rot 1 x \<or> y = rot 2 x \<or> y = rot 3 x \<or> y = rot 4 x \<or> y = rot 5 x"
proof
  assume "eqv x y"
  then obtain k where y: "y = rot k x" by (auto simp: eqv_def)
  have "y = rot (k mod 6) x" using rot_cong[of k "k mod 6" x] y by simp
  moreover have "k mod 6 < 6" by simp
  ultimately show "y = rot 0 x \<or> y = rot 1 x \<or> y = rot 2 x \<or> y = rot 3 x \<or> y = rot 4 x \<or> y = rot 5 x"
    by (cases "k mod 6 = 0 \<or> k mod 6 = 1 \<or> k mod 6 = 2 \<or> k mod 6 = 3 \<or> k mod 6 = 4 \<or> k mod 6 = 5") (auto simp: y)
next
  assume "y = rot 0 x \<or> y = rot 1 x \<or> y = rot 2 x \<or> y = rot 3 x \<or> y = rot 4 x \<or> y = rot 5 x"
  then show "eqv x y" unfolding eqv_def by (elim disjE) (blast+)
qed

instance orb :: finite
proof
  have "UNIV = range abs_orb"
    by (metis Quotient3_abs_rep Quotient3_orb UNIV_eq_I rangeI)
  moreover have "finite (range (abs_orb :: sig \<Rightarrow> orb))" by (rule finite_imageI) simp
  ultimately show "finite (UNIV :: orb set)" by metis
qed

subsection \<open>The Hilbert space and the operators\<close>

type_synonym mem = "orb set"
type_synonym st = "sig \<times> ctrl \<times> mem"

definition symd :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" where "symd A B = (A - B) \<union> (B - A)"

definition fshift :: "st \<Rightarrow> st" where "fshift = (\<lambda>(x,e,S). (shift x e, e, S))"
definition fwrite :: "st \<Rightarrow> st" where "fwrite = (\<lambda>(x,e,S). (x, e, symd S {q x}))"
definition clk :: "st \<Rightarrow> bool" where "clk = (\<lambda>(x,e,S). q x \<in> S)"

definition Ushift :: "st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where "Ushift = classical_operator (Some \<circ> fshift)"
definition Wwrite :: "st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where "Wwrite = classical_operator (Some \<circ> fwrite)"
definition Pclk :: "st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where
  "Pclk = classical_operator (\<lambda>s. if clk s then Some s else None)"
definition Pnc :: "st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where "Pnc = id_cblinfun - Pclk"

text \<open>Six Hadamard couplers, one per control photon (Hadamard gate from the AFP entry Registers).\<close>
definition Hc :: "ctrl ell2 \<Rightarrow>\<^sub>C\<^sub>L ctrl ell2" where
  "Hc = tensor_op hadamard (tensor_op hadamard (tensor_op hadamard (tensor_op hadamard (tensor_op hadamard hadamard))))"

definition Ubs :: "st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where
  "Ubs = tensor_op id_cblinfun (tensor_op Hc id_cblinfun)"

definition U :: "st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where "U = Ushift o\<^sub>C\<^sub>L Ubs"
definition K1 :: "st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where "K1 = Pclk o\<^sub>C\<^sub>L U"
definition K0 :: "st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where "K0 = Wwrite o\<^sub>C\<^sub>L Pnc o\<^sub>C\<^sub>L U"

definition x0 :: sig where "x0 = (z 1, z 0, z 0, z 0, z 0, z 0)"
definition c0 :: ctrl where "c0 = (0,0,0,0,0,0)"
definition S0 :: "orb set" where "S0 = {q x0}"
definition Psi0 :: "st ell2" where "Psi0 = ket (x0, c0, S0)"

fun K0pow :: "nat \<Rightarrow> st ell2 \<Rightarrow>\<^sub>C\<^sub>L st ell2" where
  "K0pow 0 = id_cblinfun" | "K0pow (Suc n) = K0 o\<^sub>C\<^sub>L K0pow n"

definition Pstop :: "nat \<Rightarrow> real" where "Pstop t = (norm ((K1 o\<^sub>C\<^sub>L K0pow (t - 1)) *\<^sub>V Psi0))\<^sup>2"

subsection \<open>Ket-level formulas\<close>

lemma Ushift_ket: "Ushift *\<^sub>V ket s = ket (fshift s)"
  by (simp add: Ushift_def classical_operator_ket_finite)

lemma Wwrite_ket: "Wwrite *\<^sub>V ket s = ket (fwrite s)"
  by (simp add: Wwrite_def classical_operator_ket_finite)

lemma Pclk_ket: "Pclk *\<^sub>V ket s = (if clk s then ket s else 0)"
  by (simp add: Pclk_def classical_operator_ket_finite)

lemma Pnc_ket: "Pnc *\<^sub>V ket s = (if clk s then 0 else ket s)"
  by (simp add: Pnc_def Pclk_ket cblinfun.diff_left)

definition hb :: "bit \<Rightarrow> bit \<Rightarrow> complex" where
  "hb a b = (if a = 1 \<and> b = 1 then - (1 / sqrt 2) else 1 / sqrt 2)"

lemma hadamard_coeff: "ket b \<bullet>\<^sub>C (hadamard *\<^sub>V ket a) = hb a b"
proof -
  have enum: "(Enum.enum :: bit list) = [0, 1]" by (simp add: enum_bit_def)
  have card: "CARD(bit) = 2" by (simp add: card_UNIV_length_enum enum)
  have M: "\<And>i j. i < 2 \<Longrightarrow> j < 2 \<Longrightarrow> mat_of_cblinfun hadamard $$ (i,j)
        = Rep_ell2 (hadamard *\<^sub>V ket (Enum.enum ! j)) (Enum.enum ! i)"
    using mat_of_cblinfun_ell2_component[of _ _ hadamard] card by simp
  have 00: "mat_of_cblinfun hadamard $$ (0,0) = 1 / sqrt 2" by (simp add: matrix_hadamard_def mat_of_rows_list_def numeral_2_eq_2)
  have 01: "mat_of_cblinfun hadamard $$ (0,1) = 1 / sqrt 2" by (simp add: matrix_hadamard_def mat_of_rows_list_def numeral_2_eq_2)
  have 10: "mat_of_cblinfun hadamard $$ (1,0) = 1 / sqrt 2" by (simp add: matrix_hadamard_def mat_of_rows_list_def numeral_2_eq_2)
  have 11: "mat_of_cblinfun hadamard $$ (1,1) = - (1 / sqrt 2)" by (simp add: matrix_hadamard_def mat_of_rows_list_def numeral_2_eq_2)
  show ?thesis
    by (cases a rule: bit_cases2; cases b rule: bit_cases2)
       (use M[of 0 0] M[of 0 1] M[of 1 0] M[of 1 1] 00 01 10 11 in \<open>simp_all add: enum hb_def cinner_ket_left\<close>)
qed

definition hh :: "ctrl \<Rightarrow> ctrl \<Rightarrow> complex" where
  "hh e f = (case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow> case f of (b0,b1,b2,b3,b4,b5) \<Rightarrow>
     hb a0 b0 * hb a1 b1 * hb a2 b2 * hb a3 b3 * hb a4 b4 * hb a5 b5)"

lemma tensor_coeff:
  "ket (b,c) \<bullet>\<^sub>C (tensor_op A B *\<^sub>V ket (a,d)) = (ket b \<bullet>\<^sub>C (A *\<^sub>V ket a)) * (ket c \<bullet>\<^sub>C (B *\<^sub>V ket d))"
  by (subst tensor_op_ket, subst tensor_ell2_ket[symmetric], simp)

lemma Hc_coeff: "ket f \<bullet>\<^sub>C (Hc *\<^sub>V ket e) = hh e f"
  by (cases e, cases f) (simp add: Hc_def tensor_coeff hadamard_coeff hh_def)

lemma Ubs_coeff:
  "ket (y,f,S') \<bullet>\<^sub>C (Ubs *\<^sub>V ket (x,e,S)) = of_bool (y = x) * hh e f * of_bool (S' = S)"
  by (simp add: Ubs_def tensor_coeff Hc_coeff cinner_ket)

lemma Ubs_ket: "Ubs *\<^sub>V ket (x,e,S) = (\<Sum>f\<in>UNIV. hh e f *\<^sub>C ket (x,f,S))"
proof (rule cinner_ket_eqI)
  fix i :: st
  obtain y f S' where i: "i = (y,f,S')" by (cases i) auto
  have "(\<Sum>f'\<in>UNIV. hh e f' * of_bool ((y,f,S') = (x,f',S))) =
        (\<Sum>f'\<in>UNIV. if f' = f then hh e f * of_bool (y = x \<and> S' = S) else 0)"
    by (rule sum.cong) (auto simp: of_bool_def)
  also have "\<dots> = hh e f * of_bool (y = x \<and> S' = S)" by simp
  finally have *: "(\<Sum>f'\<in>UNIV. hh e f' * of_bool ((y,f,S') = (x,f',S))) = hh e f * of_bool (y = x \<and> S' = S)" .
  show "ket i \<bullet>\<^sub>C (Ubs *\<^sub>V ket (x,e,S)) = ket i \<bullet>\<^sub>C (\<Sum>f\<in>UNIV. hh e f *\<^sub>C ket (x,f,S))"
  proof -
    have lhs: "ket i \<bullet>\<^sub>C (Ubs *\<^sub>V ket (x,e,S)) = hh e f * of_bool (y = x \<and> S' = S)"
      by (cases "y = x"; cases "S' = S") (simp_all add: i Ubs_coeff)
    have rhs: "ket i \<bullet>\<^sub>C (\<Sum>f\<in>UNIV. hh e f *\<^sub>C ket (x,f,S))
               = (\<Sum>f'\<in>UNIV. hh e f' * of_bool ((y,f,S') = (x,f',S)))"
      by (simp add: i cinner_sum_right cinner_ket)
    show ?thesis by (simp only: lhs rhs *)
  qed
qed

subsection \<open>The first two cycles from Psi0\<close>

definition k8 :: complex where "k8 = 1 / sqrt 2 * (1 / sqrt 2) * (1 / sqrt 2) * (1 / sqrt 2) * (1 / sqrt 2) * (1 / sqrt 2)"

lemma hb0: "hb 0 b = 1 / sqrt 2"
  by (simp add: hb_def)

lemma hh_c0: "hh c0 f = k8"
  by (cases f) (simp only: hh_def c0_def hb0 k8_def prod.case of_real_mult)

lemma Ubs_Psi0: "Ubs *\<^sub>V Psi0 = k8 *\<^sub>C (\<Sum>f\<in>UNIV. ket (x0,f,S0))"
  by (simp add: Psi0_def Ubs_ket hh_c0 scaleC_sum_right)

definition x1 :: "bit \<Rightarrow> bit \<Rightarrow> sig" where
  "x1 a b = (z 1, (if a = 0 then z 1 else z 0), z 0, z 0, z 0, (if b = 1 then z 1 else z 0))"

lemma shift_x0: "shift x0 (e0,e1,e2,e3,e4,e5) = x1 e1 e5"
  by (cases e0 rule: bit_cases2; cases e1 rule: bit_cases2; cases e2 rule: bit_cases2;
      cases e3 rule: bit_cases2; cases e4 rule: bit_cases2; cases e5 rule: bit_cases2;
      simp add: shift_def ystep_def sel6_def nb_def x0_def x1_def)

definition S1 :: "bit \<Rightarrow> bit \<Rightarrow> orb set" where "S1 a b = symd S0 {q (x1 a b)}"

lemma K0_Psi0:
  "K0 *\<^sub>V Psi0 = k8 *\<^sub>C (\<Sum>e\<in>UNIV. case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow>
      (if q (x1 a1 a5) \<in> S0 then 0 else ket (x1 a1 a5, e, S1 a1 a5)))"
proof -
  have "K0 *\<^sub>V Psi0 = Wwrite *\<^sub>V (Pnc *\<^sub>V (Ushift *\<^sub>V (Ubs *\<^sub>V Psi0)))"
    by (simp add: K0_def U_def)
  also have "\<dots> = k8 *\<^sub>C (\<Sum>e\<in>UNIV. Wwrite *\<^sub>V (Pnc *\<^sub>V (Ushift *\<^sub>V ket (x0,e,S0))))"
    by (simp add: Ubs_Psi0 cblinfun.scaleC_right cblinfun.sum_right)
  also have "\<dots> = k8 *\<^sub>C (\<Sum>e\<in>UNIV. case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow>
      (if q (x1 a1 a5) \<in> S0 then 0 else ket (x1 a1 a5, e, S1 a1 a5)))"
    by (intro arg_cong2[where f=scaleC] refl sum.cong)
       (auto simp: Ushift_ket Pnc_ket Wwrite_ket fshift_def fwrite_def clk_def shift_x0 S1_def split: prod.split)
  finally show ?thesis .
qed

subsection \<open>The key finite check: no click at the second cycle on the interference-surviving controls\<close>

lemma no_second_click:
  assumes "q (x1 a b) \<notin> S0"
  shows "q (shift (x1 a b) (0,f1,0,0,0,f5)) \<notin> S1 a b"
  by (cases a rule: bit_cases2; cases b rule: bit_cases2; cases f1 rule: bit_cases2; cases f5 rule: bit_cases2;
      use assms in \<open>simp_all add: S1_def S0_def symd_def q_eq_iff eqv_iff6 rot_def sel6_def x0_def x1_def
         shift_def ystep_def nb_def\<close>)

lemma cancel_passive:
  fixes G :: "bit \<Rightarrow> bit \<Rightarrow> complex"
  assumes "\<not> (f0 = 0 \<and> f2 = 0 \<and> f3 = 0 \<and> f4 = 0)"
  shows "(\<Sum>a\<in>(UNIV::ctrl set). hh a (f0,f1,f2,f3,f4,f5) * (case a of (a0,a1,a2,a3,a4,a5) \<Rightarrow> G a1 a5)) = 0"
proof -
  have "f0 = 1 \<or> f2 = 1 \<or> f3 = 1 \<or> f4 = 1" using assms bit_not_zero_iff by auto
  then show ?thesis
    by (cases f0 rule: bit_cases2; cases f1 rule: bit_cases2; cases f2 rule: bit_cases2;
        cases f3 rule: bit_cases2; cases f4 rule: bit_cases2; cases f5 rule: bit_cases2;
        simp_all add: sum_ctrl sum_bit hh_def hb_def algebra_simps)
qed

lemma cinner_ket_if: "ket i \<bullet>\<^sub>C (if c then ket j else 0) = (if c then of_bool (j = i) else 0)"
  by (auto simp: cinner_ket)

subsection \<open>P(T=2) = 0\<close>

theorem K1_K0_Psi0_zero: "K1 *\<^sub>V (K0 *\<^sub>V Psi0) = 0"
proof (rule cinner_ket_eqI)
  fix i :: st
  obtain y f S' where i: "i = (y,f,S')" by (cases i) auto
  obtain f0 f1 f2 f3 f4 f5 where f: "f = (f0,f1,f2,f3,f4,f5)" by (cases f) auto
  define G :: "bit \<Rightarrow> bit \<Rightarrow> complex" where
    "G a b = (if q (x1 a b) \<in> S0 then 0 else
              if q (shift (x1 a b) f) \<in> S1 a b then of_bool (shift (x1 a b) f = y \<and> S1 a b = S') else 0)" for a b
  have step: "ket i \<bullet>\<^sub>C (K1 *\<^sub>V (K0 *\<^sub>V Psi0)) =
      k8 * (\<Sum>a\<in>(UNIV::ctrl set). hh a f * (case a of (a0,a1,a2,a3,a4,a5) \<Rightarrow> G a1 a5))"
  proof -
    have trm: "\<And>e. Pclk *\<^sub>V (Ushift *\<^sub>V (Ubs *\<^sub>V (case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow>
          (if q (x1 a1 a5) \<in> S0 then 0 else ket (x1 a1 a5, e, S1 a1 a5)))))
        = (case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow>
          (if q (x1 a1 a5) \<in> S0 then 0 else
            (\<Sum>g\<in>UNIV. hh e g *\<^sub>C (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
                 then ket (fshift (x1 a1 a5, g, S1 a1 a5)) else 0))))"
      by (case_tac e) (simp add: Ubs_ket cblinfun.sum_right cblinfun.scaleC_right Ushift_ket Pclk_ket)
    have "K1 *\<^sub>V (K0 *\<^sub>V Psi0) = Pclk *\<^sub>V (Ushift *\<^sub>V (Ubs *\<^sub>V (K0 *\<^sub>V Psi0)))"
      by (simp add: K1_def U_def)
    also have "\<dots> = k8 *\<^sub>C (\<Sum>e\<in>UNIV. case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow>
         (if q (x1 a1 a5) \<in> S0 then 0 else
            (\<Sum>g\<in>UNIV. hh e g *\<^sub>C (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
                 then ket (fshift (x1 a1 a5, g, S1 a1 a5)) else 0))))"
      by (simp add: K0_Psi0 cblinfun.scaleC_right cblinfun.sum_right trm)
    finally have R: "K1 *\<^sub>V (K0 *\<^sub>V Psi0) = \<dots>" .
    have inner: "\<And>a0 a1 a2 a3 a4 a5. ket i \<bullet>\<^sub>C
        (if q (x1 a1 a5) \<in> S0 then 0 else
            (\<Sum>g\<in>UNIV. hh (a0,a1,a2,a3,a4,a5) g *\<^sub>C (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
                 then ket (fshift (x1 a1 a5, g, S1 a1 a5)) else 0)))
        = hh (a0,a1,a2,a3,a4,a5) f * G a1 a5"
    proof -
      fix a0 a1 a2 a3 a4 a5
      have "(\<Sum>g\<in>UNIV. hh (a0,a1,a2,a3,a4,a5) g * (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
              then of_bool (fshift (x1 a1 a5, g, S1 a1 a5) = i) else 0))
          = (\<Sum>g\<in>UNIV. if g = f then hh (a0,a1,a2,a3,a4,a5) f *
              (if q (shift (x1 a1 a5) f) \<in> S1 a1 a5 then of_bool (shift (x1 a1 a5) f = y \<and> S1 a1 a5 = S') else 0)
             else 0)"
        by (rule sum.cong) (auto simp: i fshift_def clk_def of_bool_def)
      also have "\<dots> = hh (a0,a1,a2,a3,a4,a5) f *
              (if q (shift (x1 a1 a5) f) \<in> S1 a1 a5 then of_bool (shift (x1 a1 a5) f = y \<and> S1 a1 a5 = S') else 0)"
        by simp
      finally have C: "(\<Sum>g\<in>UNIV. hh (a0,a1,a2,a3,a4,a5) g * (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
              then of_bool (fshift (x1 a1 a5, g, S1 a1 a5) = i) else 0))
          = hh (a0,a1,a2,a3,a4,a5) f *
              (if q (shift (x1 a1 a5) f) \<in> S1 a1 a5 then of_bool (shift (x1 a1 a5) f = y \<and> S1 a1 a5 = S') else 0)" .
      show "ket i \<bullet>\<^sub>C (if q (x1 a1 a5) \<in> S0 then 0 else
            (\<Sum>g\<in>UNIV. hh (a0,a1,a2,a3,a4,a5) g *\<^sub>C (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
                 then ket (fshift (x1 a1 a5, g, S1 a1 a5)) else 0)))
        = hh (a0,a1,a2,a3,a4,a5) f * G a1 a5"
      proof (cases "q (x1 a1 a5) \<in> S0")
        case True
        then show ?thesis by (simp add: G_def)
      next
        case False
        have D: "ket i \<bullet>\<^sub>C (\<Sum>g\<in>UNIV. hh (a0,a1,a2,a3,a4,a5) g *\<^sub>C (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
                 then ket (fshift (x1 a1 a5, g, S1 a1 a5)) else 0))
          = (\<Sum>g\<in>UNIV. hh (a0,a1,a2,a3,a4,a5) g * (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
              then of_bool (fshift (x1 a1 a5, g, S1 a1 a5) = i) else 0))"
          by (simp only: cinner_sum_right cinner_scaleC_right cinner_ket_if)
        show ?thesis using False by (simp only: if_False D C G_def)
      qed
    qed
    have S: "(\<Sum>e\<in>UNIV. ket i \<bullet>\<^sub>C (case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow>
          (if q (x1 a1 a5) \<in> S0 then 0 else
            (\<Sum>g\<in>UNIV. hh e g *\<^sub>C (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
                 then ket (fshift (x1 a1 a5, g, S1 a1 a5)) else 0)))))
        = (\<Sum>a\<in>(UNIV::ctrl set). hh a f * (case a of (a0,a1,a2,a3,a4,a5) \<Rightarrow> G a1 a5))"
    proof (rule sum.cong[OF refl])
      fix e :: ctrl
      obtain a0 a1 a2 a3 a4 a5 where e: "e = (a0,a1,a2,a3,a4,a5)" by (cases e) auto
      show "ket i \<bullet>\<^sub>C (case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow>
          (if q (x1 a1 a5) \<in> S0 then 0 else
            (\<Sum>g\<in>UNIV. hh e g *\<^sub>C (if clk (fshift (x1 a1 a5, g, S1 a1 a5))
                 then ket (fshift (x1 a1 a5, g, S1 a1 a5)) else 0))))
        = hh e f * (case e of (a0,a1,a2,a3,a4,a5) \<Rightarrow> G a1 a5)"
        by (simp only: e prod.case inner)
    qed
    show ?thesis
      by (simp only: R cinner_scaleC_right cinner_sum_right S)
  qed
  show "ket i \<bullet>\<^sub>C (K1 *\<^sub>V (K0 *\<^sub>V Psi0)) = ket i \<bullet>\<^sub>C 0"
  proof (cases "f0 = 0 \<and> f2 = 0 \<and> f3 = 0 \<and> f4 = 0")
    case True
    have "G a b = 0" for a b
      using True no_second_click[of a b f1 f5] by (simp add: G_def f)
    then show ?thesis by (simp add: step)
  next
    case False
    show ?thesis using cancel_passive[OF False, of f1 f5 G] by (simp add: step f)
  qed
qed

corollary P_stop_2: "Pstop 2 = 0"
proof -
  have "K0pow (2 - 1) = K0" by (simp add: One_nat_def)
  then show ?thesis by (simp add: Pstop_def cblinfun_apply_cblinfun_compose K1_K0_Psi0_zero)
qed

end
