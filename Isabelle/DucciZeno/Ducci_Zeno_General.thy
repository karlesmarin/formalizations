(*  Title:      Ducci_Zeno_General.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    The quantum Ducci walk with set memory proposed by J. M. Rodríguez Caballero (Mathstodon, 14 Dec 2026),
    for every even ring length L = 2K >= 4 and values in a finite abelian group.  The start is an impulse
    "seed" <> 0 at site 0, all controls at -1, and the memory holds the rotation orbit of the start.

    Proved for this walk (locale ducci_seed):
      P_stop_1              P(T=1) = 1/4;
      P_stop_2              P(T=2) = 0, if seed + seed <> 0;
      unitary_U             one cycle U = Ushift o Ubs is unitary;
      coin_second_mass      for a unitary coin C in place of the Hadamard coupler, and seed + seed <> 0, the
                            second mass is p b (p^2 + b^2) h (1 - h), with p = |<0|C|0>|^2, b = 1 - p and
                            h = |<1|C C|0>|^2;
      coin_second_zero_iff  that mass is zero iff C C is diagonal or antidiagonal.
    The locale ducci is the case of a finite commutative ring with 2 <> 0 and seed = 1; six_five is length 6
    over Z/5, the instance of Ducci_Zeno.thy.

    Odd length L = 2K+1 >= 3: with simultaneous updates within each parity class the shift is not surjective
    for some controls (odd_mutual_seam); with sequential updates it is a bijection (odd_seam_bij) and gives a
    unitary operator (unitary_odd_seam).  The stopping law for odd length is not treated here.

    Random signs (random_edge_signs, cycle_sign_average, random_edge_signs_iff): an identity for finite
    families of sets and vectors in a complex inner product space.  It is stated abstractly; its application
    to the histories of the walk is not formalized here.
*)
section \<open>Quantum Ducci walk with memory: every even length and every finite abelian group\<close>

theory Ducci_Zeno_General
  imports Registers.Quantum "HOL-Library.Numeral_Type" "HOL-Library.FuncSet"
begin

unbundle cblinfun_syntax

type_synonym ('k,'m) signal = "'k bit0 \<Rightarrow> 'm"
type_synonym 'k ctrl = "'k bit0 \<Rightarrow> bit"
type_synonym 'k weights = "'k ctrl \<Rightarrow> 'k ctrl \<Rightarrow> complex"
type_synonym ('k,'m) mem = "('k,'m) signal set set"
type_synonym ('k,'m) st = "('k,'m) signal \<times> 'k ctrl \<times> ('k,'m) mem"
type_synonym ('k,'m) walk_op = "('k,'m) st ell2 \<Rightarrow>\<^sub>C\<^sub>L ('k,'m) st ell2"
type_synonym coin_op = "bit ell2 \<Rightarrow>\<^sub>C\<^sub>L bit ell2"

lemma dz_bit [case_names zero one]:
  "(b = 0 \<Longrightarrow> P) \<Longrightarrow> (b = 1 \<Longrightarrow> P) \<Longrightarrow> P" for b :: bit
  by (metis bit_not_zero_iff)

lemma dz_sum_at:
  fixes h :: "'a::finite \<Rightarrow> 'b::comm_monoid_add"
  assumes "\<And>j. j \<noteq> i \<Longrightarrow> h j = 0"
  shows "(\<Sum>j\<in>UNIV. h j) = h i"
proof -
  have "(\<Sum>j\<in>UNIV. h j) = (\<Sum>j\<in>UNIV. if j = i then h i else 0)"
    by (rule sum.cong[OF refl]) (auto simp: assms)
  then show ?thesis by simp
qed

definition hb :: "bit \<Rightarrow> bit \<Rightarrow> complex" where
  "hb a b = (if a = 1 \<and> b = 1 then - complex_of_real (1 / sqrt 2)
             else complex_of_real (1 / sqrt 2))"

definition symd :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" where
  "symd A B = (A - B) \<union> (B - A)"

locale ducci_seed =
  fixes kT :: "'k::finite itself" and mT :: "'m::{finite,ab_group_add} itself"
    and seed :: "'m"
  assumes large: "2 \<le> CARD('k)" and seed_ne [simp]: "seed \<noteq> 0"
begin

section \<open>The first two cycles\<close>

definition ev :: "'k bit0 \<Rightarrow> bool" where "ev i \<longleftrightarrow> even (Rep_bit0 i)"
definition d :: "bit \<Rightarrow> 'k bit0" where "d b = (if b = 1 then 1 else -1)"

lemma ev_add: "ev (i + j) \<longleftrightarrow> (ev i \<longleftrightarrow> ev j)"
  unfolding ev_def plus_bit0_def Abs_bit0'_code
  by (subst dvd_mod_iff) simp_all

lemma ev_neg: "ev (-i) \<longleftrightarrow> ev i"
  unfolding ev_def uminus_bit0_def Abs_bit0'_code
  by (subst dvd_mod_iff) (simp_all add: even_minus)

lemma ev01 [simp]: "ev 0" "\<not> ev 1"
  by (simp_all add: ev_def bit0.Rep_0 bit0.Rep_1)

lemma ev_m1 [simp]: "\<not> ev (-1)" by (simp add: ev_neg)
lemma ev_two [simp]: "ev 2" using ev_add[of 1 1] by simp
lemma ev_nb [simp]: "ev (i + d b) \<longleftrightarrow> \<not> ev i"
  by (simp add: ev_add d_def split: if_splits)

lemma site_two: "(2::'k bit0) \<noteq> 0"
proof
  have L0: "2 < CARD('k bit0)" using large by (simp only: card_bit0; linarith)
  have "int 2 < int CARD('k bit0)" using L0 by (simp only: of_nat_less_iff)
  then have L: "(2::int) < int CARD('k bit0)" by (simp only: of_nat_numeral)
  have R: "Rep_bit0 (2::'k bit0) = 2"
    unfolding bit0.Rep_numeral by (rule mod_pos_pos_trivial) (simp, rule L)
  assume E: "(2::'k bit0) = 0"
  have "(2::int) = 0" by (metis R E bit0.Rep_0)
  then show False by simp
qed

lemma sites_diff: "(1::'k bit0) \<noteq> -1"
  by (metis eq_neg_iff_add_eq_0 one_add_one site_two)

lemma sites_diff': "(-1::'k bit0) \<noteq> 1" by (metis sites_diff)

lemma zero_ne_seed [simp]: "0 \<noteq> seed" by (metis seed_ne)
lemma double_ne_seed: "seed + seed \<noteq> seed"
  by (metis seed_ne add.right_neutral add_left_cancel)

definition half :: "bool \<Rightarrow> ('k,'m) signal \<Rightarrow> 'k ctrl \<Rightarrow> ('k,'m) signal" where
  "half p x e i = (if ev i = p then x i + x (i + d (e i)) else x i)"
abbreviation ystep where "ystep \<equiv> half True"
definition shift :: "('k,'m) signal \<Rightarrow> 'k ctrl \<Rightarrow> ('k,'m) signal" where
  "shift x e = half False (ystep x e) e"

definition rot :: "'k bit0 \<Rightarrow> ('k,'m) signal \<Rightarrow> ('k,'m) signal" where
  "rot r x i = x (i + r)"
definition q :: "('k,'m) signal \<Rightarrow> ('k,'m) signal set" where
  "q x = {y. \<exists>r. y = rot r x}"

lemma rot_zero [simp]: "rot 0 x = x" by (rule ext) (simp add: rot_def)
lemma in_q: "x \<in> q x" unfolding q_def by (auto intro: exI[of _ 0])
lemma qD: "q y = q x \<Longrightarrow> \<exists>r. y = rot r x"
proof -
  assume "q y = q x"
  then have "y \<in> q x" using in_q[of y] by simp
  then show ?thesis by (simp add: q_def)
qed

definition x0 :: "('k,'m) signal" where "x0 i = (if i = 0 then seed else 0)"
definition c0 :: "'k ctrl" where "c0 i = 0"
definition S0 :: "('k,'m) mem" where "S0 = {q x0}"
definition x1 :: "'k ctrl \<Rightarrow> ('k,'m) signal" where "x1 e = shift x0 e"
definition S1 :: "'k ctrl \<Rightarrow> ('k,'m) mem" where "S1 e = symd S0 {q (x1 e)}"

lemma ystep_x0: "ystep x0 e = x0"
proof (rule ext)
  fix i :: "'k bit0"
  have "ev i \<Longrightarrow> i + d (e i) \<noteq> 0" by (metis ev_nb ev01(1))
  then show "ystep x0 e i = x0 i" by (auto simp: half_def x0_def)
qed

lemma x1_step: "x1 e j = (if ev j then x0 j else x0 (j + d (e j)))"
proof -
  have "\<not> ev j \<Longrightarrow> j \<noteq> 0" by auto
  then show ?thesis unfolding x1_def shift_def ystep_x0
    by (auto simp: half_def x0_def)
qed

lemma x1_at:
  "x1 e j = (if j = 0 \<or> (j = 1 \<and> e 1 = 0) \<or> (j = -1 \<and> e (-1) = 1)
             then seed else 0)"
proof -
  have hit: "j + d b = 0 \<longleftrightarrow> (j = 1 \<and> b = 0) \<or> (j = -1 \<and> b = 1)" for b
    by (cases b rule: dz_bit) (simp_all add: d_def add_eq_0_iff2)
  have H: "j + d (e j) = 0 \<longleftrightarrow> (j = 1 \<and> e 1 = 0) \<or> (j = -1 \<and> e (-1) = 1)"
    using hit[of "e j"] by metis
  show ?thesis
  proof (cases "ev j")
    case True
    have A: "j \<noteq> 1" "j \<noteq> -1" using True by auto
    show ?thesis by (simp add: x1_step True A x0_def)
  next
    case False
    have A: "j \<noteq> 0" using False by auto
    show ?thesis by (simp only: x1_step False if_False x0_def H) (simp add: A)
  qed
qed

lemma x1_vals:
  "x1 e 0 = seed" "x1 e 2 = 0"
  "x1 e 1 = (if e 1 = 0 then seed else 0)"
  "x1 e (-1) = (if e (-1) = 1 then seed else 0)"
proof -
  show "x1 e 0 = seed" by (simp add: x1_step x0_def)
  show "x1 e 2 = 0" by (simp only: x1_step ev_two if_True x0_def site_two if_False)
  show "x1 e 1 = (if e 1 = 0 then seed else 0)"
    by (simp add: x1_at sites_diff)
  show "x1 e (-1) = (if e (-1) = 1 then seed else 0)"
    by (simp add: x1_at sites_diff')
qed

definition good :: "'k ctrl \<Rightarrow> bool" where
  "good e \<longleftrightarrow> e 1 = 1 \<and> e (-1) = 0"

lemma good_x1: "good e \<Longrightarrow> x1 e = x0"
  by (rule ext) (simp add: good_def x1_at x0_def)

lemma first_click: "q (x1 e) \<in> S0 \<longleftrightarrow> good e"
proof
  assume "q (x1 e) \<in> S0"
  then obtain r where r: "x1 e = rot r x0" using qD unfolding S0_def by blast
  have "x0 r = seed" using x1_vals(1)[of e] by (simp add: r rot_def)
  then have "r = 0" by (auto simp: x0_def split: if_splits)
  then have E: "x1 e = x0" by (simp add: r)
  have zeros: "x1 e 1 = 0" "x1 e (-1) = 0" by (simp_all add: E x0_def)
  show "good e"
    by (cases "e 1" rule: dz_bit; cases "e (-1)" rule: dz_bit;
        use zeros in \<open>simp_all add: good_def x1_vals\<close>)
next
  assume "good e"
  then show "q (x1 e) \<in> S0" by (simp add: good_x1 S0_def)
qed

lemma stored_binary:
  assumes hit: "q z \<in> S1 e" and dbl: "seed + seed \<noteq> 0"
  shows "z i \<noteq> seed + seed"
proof -
  have "q z = q x0 \<or> q z = q (x1 e)"
    using hit by (auto simp: S1_def symd_def S0_def)
  then obtain r where "z = rot r x0 \<or> z = rot r (x1 e)" using qD by blast
  then have "z i = 0 \<or> z i = seed"
    by (auto simp: rot_def x0_def x1_at split: if_splits)
  then show ?thesis using dbl double_ne_seed by metis
qed

lemma no_second_click:
  assumes ng: "\<not> good e" and f0: "f 0 = 0" and f2: "f 2 = 0"
    and dbl: "seed + seed \<noteq> 0"
  shows "q (shift (x1 e) f) \<notin> S1 e"
proof
  let ?y = "ystep (x1 e) f"
  let ?z = "shift (x1 e) f"
  assume hit: "q ?z \<in> S1 e"
  have y0: "?y 0 = seed + x1 e (-1)" by (simp add: half_def f0 d_def x1_vals)
  have z0: "?z 0 = ?y 0" unfolding shift_def by (simp add: half_def)
  show False
  proof (cases "e (-1)" rule: dz_bit)
    case one
    have "?z 0 = seed + seed" by (simp add: z0 y0 x1_vals one)
    then show False using stored_binary[OF hit dbl, of 0] by blast
  next
    case zero
    have a: "e 1 = 0" using ng zero by (metis good_def bit_not_zero_iff)
    have A: "?y 0 = seed" by (simp add: y0 x1_vals zero)
    have B: "?y 1 = seed" by (simp add: half_def x1_vals a)
    have C: "?y 2 = seed" by (simp add: half_def f2 d_def x1_vals a)
    have Z: "?z 1 = ?y 1 + ?y (1 + d (f 1))"
      unfolding shift_def by (simp add: half_def)
    have "?z 1 = seed + seed" by (cases "f 1" rule: dz_bit) (simp_all add: Z d_def A B C)
    then show False using stored_binary[OF hit dbl, of 1] by blast
  qed
qed

subsection \<open>The operators\<close>

definition fshift :: "('k,'m) st \<Rightarrow> ('k,'m) st" where
  "fshift = (\<lambda>(x,e,S). (shift x e,e,S))"
definition fwrite :: "('k,'m) st \<Rightarrow> ('k,'m) st" where
  "fwrite = (\<lambda>(x,e,S). (x,e,symd S {q x}))"
definition clk :: "('k,'m) st \<Rightarrow> bool" where
  "clk = (\<lambda>(x,e,S). q x \<in> S)"

definition Ushift :: "('k,'m) walk_op" where
  "Ushift = classical_operator (Some \<circ> fshift)"
definition Wwrite :: "('k,'m) walk_op" where
  "Wwrite = classical_operator (Some \<circ> fwrite)"
definition Pclk :: "('k,'m) walk_op" where
  "Pclk = classical_operator (\<lambda>s. if clk s then Some s else None)"
definition Pnc :: "('k,'m) walk_op" where "Pnc = id_cblinfun - Pclk"

definition hh :: "'k ctrl \<Rightarrow> 'k ctrl \<Rightarrow> complex" where
  "hh e f = (\<Prod>i\<in>UNIV. hb (e i) (f i))"
definition mix :: "('k ctrl \<Rightarrow> 'k ctrl \<Rightarrow> complex) \<Rightarrow>
                    ('k ctrl ell2 \<Rightarrow>\<^sub>C\<^sub>L 'k ctrl ell2)" where
  "mix w = (\<Sum>e\<in>UNIV. \<Sum>f\<in>UNIV. w e f *\<^sub>C butterfly (ket f) (ket e))"
definition Hc :: "'k ctrl ell2 \<Rightarrow>\<^sub>C\<^sub>L 'k ctrl ell2" where "Hc = mix hh"
definition Ubs :: "('k,'m) walk_op" where
  "Ubs = tensor_op id_cblinfun (tensor_op Hc id_cblinfun)"
definition U :: "('k,'m) walk_op" where "U = Ushift o\<^sub>C\<^sub>L Ubs"
definition K1 :: "('k,'m) walk_op" where "K1 = Pclk o\<^sub>C\<^sub>L U"
definition K0 :: "('k,'m) walk_op" where "K0 = Wwrite o\<^sub>C\<^sub>L Pnc o\<^sub>C\<^sub>L U"

definition Psi0 :: "('k,'m) st ell2" where "Psi0 = ket (x0,c0,S0)"
primrec K0pow :: "nat \<Rightarrow> ('k,'m) walk_op" where
  "K0pow 0 = id_cblinfun"
| "K0pow (Suc n) = K0 o\<^sub>C\<^sub>L K0pow n"

definition mass :: "'k itself \<Rightarrow> 'm itself \<Rightarrow> nat \<Rightarrow> real" where
  "mass u v t = norm (K1 *\<^sub>V (K0pow (t - 1) *\<^sub>V Psi0)) ^ 2"
abbreviation Pstop where "Pstop \<equiv> mass kT mT"

lemma Ushift_ket: "Ushift *\<^sub>V ket s = ket (fshift s)"
  by (simp add: Ushift_def classical_operator_ket_finite)
lemma Wwrite_ket: "Wwrite *\<^sub>V ket s = ket (fwrite s)"
  by (simp add: Wwrite_def classical_operator_ket_finite)
lemma Pclk_ket: "Pclk *\<^sub>V ket s = (if clk s then ket s else 0)"
  by (simp add: Pclk_def classical_operator_ket_finite)
lemma Pnc_ket: "Pnc *\<^sub>V ket s = (if clk s then 0 else ket s)"
  by (simp add: Pnc_def Pclk_ket cblinfun.diff_left)

lemma mix_ket: "mix w *\<^sub>V ket e = (\<Sum>f\<in>UNIV. w e f *\<^sub>C ket f)"
  unfolding mix_def
  apply (subst cblinfun.sum_left)
  apply (rule trans[OF dz_sum_at[where i=e]])
   apply (simp add: cblinfun.sum_left cblinfun.scaleC_left cinner_ket of_bool_def)
  by (simp add: cblinfun.sum_left cblinfun.scaleC_left cinner_ket)

lemma Hc_coeff: "ket f \<bullet>\<^sub>C (Hc *\<^sub>V ket e) = hh e f"
  unfolding Hc_def mix_ket cinner_sum_right cinner_scaleC_right
  by (subst dz_sum_at[where i=f]) (auto simp: cinner_ket of_bool_def)

lemma tensor_coeff:
  "ket (b,c) \<bullet>\<^sub>C (tensor_op A B *\<^sub>V ket (a,d')) =
   (ket b \<bullet>\<^sub>C (A *\<^sub>V ket a)) * (ket c \<bullet>\<^sub>C (B *\<^sub>V ket d'))"
  by (subst tensor_op_ket, subst tensor_ell2_ket[symmetric], simp)

lemma Ubs_ket: "Ubs *\<^sub>V ket (x,e,S) = (\<Sum>g\<in>UNIV. hh e g *\<^sub>C ket (x,g,S))"
proof (rule cinner_ket_eqI)
  fix i :: "('k,'m) st"
  obtain y f T where i: "i = (y,f,T)" by (cases i) auto
  show "ket i \<bullet>\<^sub>C (Ubs *\<^sub>V ket (x,e,S)) =
        ket i \<bullet>\<^sub>C (\<Sum>g\<in>UNIV. hh e g *\<^sub>C ket (x,g,S))"
    unfolding i Ubs_def tensor_coeff Hc_coeff cinner_sum_right cinner_scaleC_right
    by (subst dz_sum_at[where i=f]) (auto simp: cinner_ket of_bool_def)
qed

definition amp :: "'k itself \<Rightarrow> complex" where
  "amp u = complex_of_real (1 / sqrt 2) ^ CARD('k bit0)"

lemma hh_c0: "hh c0 f = amp kT"
  by (simp add: hh_def hb_def c0_def amp_def prod_constant)

lemma U_basis: "U *\<^sub>V ket (x0,c,S0) = (\<Sum>e\<in>UNIV. hh c e *\<^sub>C ket (x1 e,e,S0))"
  by (simp add: U_def Ubs_ket cblinfun.sum_right cblinfun.scaleC_right
      Ushift_ket fshift_def x1_def)

definition branch :: "'k ctrl \<Rightarrow> ('k,'m) st ell2" where
  "branch e = (if good e then 0 else ket (x1 e,e,S1 e))"

lemma K0_basis: "K0 *\<^sub>V ket (x0,c,S0) = (\<Sum>e\<in>UNIV. hh c e *\<^sub>C branch e)"
proof -
  have B: "Wwrite *\<^sub>V (Pnc *\<^sub>V ket (x1 e,e,S0)) = branch e" for e
    by (cases "good e") (simp_all add: branch_def Pnc_ket clk_def
        first_click Wwrite_ket fwrite_def S1_def)
  show ?thesis by (simp add: K0_def U_basis cblinfun.scaleC_right cblinfun.sum_right B)
qed

definition clicked :: "('k,'m) signal \<Rightarrow> 'k ctrl \<Rightarrow> ('k,'m) mem \<Rightarrow> ('k,'m) st ell2" where
  "clicked x f S = (if q (shift x f) \<in> S then ket (shift x f,f,S) else 0)"

lemma K1_ket: "K1 *\<^sub>V ket (x,e,S) = (\<Sum>g\<in>UNIV. hh e g *\<^sub>C clicked x g S)"
  by (simp add: K1_def U_def Ubs_ket cblinfun.sum_right cblinfun.scaleC_right
      Ushift_ket Pclk_ket clk_def fshift_def clicked_def)

lemma K1_coeff:
  "ket (y,f,T) \<bullet>\<^sub>C (K1 *\<^sub>V ket (x,e,S)) =
   hh e f * (ket (y,f,T) \<bullet>\<^sub>C clicked x f S)"
  unfolding K1_ket cinner_sum_right cinner_scaleC_right
  by (rule dz_sum_at) (auto simp: clicked_def cinner_ket of_bool_def split: if_splits)

definition G :: "('k,'m) signal \<Rightarrow> 'k ctrl \<Rightarrow> ('k,'m) mem \<Rightarrow> 'k ctrl \<Rightarrow> complex" where
  "G y f T e = (if good e then 0 else ket (y,f,T) \<bullet>\<^sub>C clicked (x1 e) f (S1 e))"

lemma second_coeff:
  "ket (y,f,T) \<bullet>\<^sub>C (K1 *\<^sub>V (K0 *\<^sub>V ket (x0,c,S0))) =
   (\<Sum>e\<in>UNIV. hh c e * (hh e f * G y f T e))"
proof -
  have B: "ket (y,f,T) \<bullet>\<^sub>C (K1 *\<^sub>V branch e) = hh e f * G y f T e" for e
    by (cases "good e") (simp_all add: branch_def G_def K1_coeff)
  show ?thesis by (simp only: K0_basis cblinfun.scaleC_right cblinfun.sum_right
      cinner_scaleC_right cinner_sum_right B)
qed

subsection \<open>Pairing the first controls\<close>

definition flip :: "'k bit0 \<Rightarrow> 'k ctrl \<Rightarrow> 'k ctrl" where
  "flip i e = e(i := 1 - e i)"

lemma flip_twice: "flip i (flip i e) = e"
  by (rule ext; cases "e i" rule: dz_bit; auto simp: flip_def)

lemma hb_flip: "hb (1 - b) 1 = - hb b 1"
  by (cases b rule: dz_bit) (simp_all add: hb_def)

lemma hh_flip:
  assumes fi: "f i = 1"
  shows "hh (flip i e) f = - hh e f"
proof -
  have D: "hh a f = hb (a i) (f i) * (\<Prod>j\<in>UNIV - {i}. hb (a j) (f j))" for a
    unfolding hh_def by (rule prod.remove) simp_all
  have E: "(\<Prod>j\<in>UNIV - {i}. hb (flip i e j) (f j)) =
           (\<Prod>j\<in>UNIV - {i}. hb (e j) (f j))"
    by (rule prod.cong[OF refl]) (simp add: flip_def)
  have sign: "hb (flip i e i) 1 = - hb (e i) 1"
    by (simp only: flip_def fun_upd_same hb_flip)
  show ?thesis by (simp only: D E fi sign mult_minus_left)
qed

lemma hh_flip_out:
  assumes ci: "c i = 0"
  shows "hh c (flip i e) = hh c e"
  unfolding hh_def
proof (rule prod.cong[OF refl])
  fix j :: "'k bit0"
  assume "j \<in> UNIV"
  show "hb (c j) (flip i e j) = hb (c j) (e j)"
    by (cases "j = i") (simp_all add: flip_def hb_def ci)
qed

lemma G_flip:
  assumes "i \<noteq> 1" "i \<noteq> -1"
  shows "G y f T (flip i e) = G y f T e"
proof -
  have X: "x1 (flip i e) = x1 e"
    using assms by (intro ext) (auto simp: x1_at flip_def)
  have Y: "good (flip i e) = good e" using assms by (auto simp: good_def flip_def)
  show ?thesis by (simp only: G_def S1_def X Y)
qed

lemma cancel_passive:
  assumes a: "i \<noteq> 1" "i \<noteq> -1" and b: "f i = 1" and ci: "c i = 0"
  shows "(\<Sum>e\<in>UNIV. hh c e * (hh e f * G y f T e)) = 0"
proof -
  let ?h = "\<lambda>e. hh c e * (hh e f * G y f T e)"
  let ?s = "\<Sum>e\<in>UNIV. ?h e"
  have "?s = (\<Sum>e\<in>UNIV. - (?h e))"
    by (rule sum.reindex_bij_witness[where i="flip i" and j="flip i"])
       (simp_all add: flip_twice hh_flip_out[where c=c and i=i, OF ci]
          hh_flip[where f=f and i=i, OF b] G_flip[where i=i, OF a])
  also have "\<dots> = - ?s" by (rule sum_negf)
  finally have E: "?s = - ?s" .
  have "2 * ?s = ?s + ?s" by (rule mult_2)
  also have "\<dots> = - ?s + ?s" by (rule arg_cong2[OF E refl])
  also have "\<dots> = 0" by simp
  finally show ?thesis by simp
qed

theorem K1_K0_basis_zero:
  assumes dbl: "seed + seed \<noteq> 0" and z: "c 0 = 0" "c 2 = 0"
  shows "K1 *\<^sub>V (K0 *\<^sub>V ket (x0,c,S0)) = 0"
proof (rule cinner_ket_eqI)
  fix t :: "('k,'m) st"
  obtain y f T where t: "t = (y,f,T)" by (cases t) auto
  have Z: "(\<Sum>e\<in>UNIV. hh c e * (hh e f * G y f T e)) = 0"
  proof (cases "f 0 = 0 \<and> f 2 = 0")
    case True
    have f0: "f 0 = 0" and f2: "f 2 = 0" using True by simp_all
    have N: "q (shift (x1 e) f) \<notin> S1 e" if ng: "\<not> good e" for e
      by (rule no_second_click[where e=e and f=f, OF ng f0 f2 dbl])
    have "G y f T e = 0" for e
      by (cases "good e") (simp_all add: G_def clicked_def N)
    then show ?thesis by simp
  next
    case False
    then obtain i where i: "ev i" "f i = 1" "c i = 0"
      using z by (metis bit_not_zero_iff ev01(1) ev_two)
    have A: "i \<noteq> 1" "i \<noteq> -1" using i(1) by auto
    show ?thesis by (rule cancel_passive[where i=i and f=f and c=c, OF A i(2) i(3)])
  qed
  show "ket t \<bullet>\<^sub>C (K1 *\<^sub>V (K0 *\<^sub>V ket (x0,c,S0))) = ket t \<bullet>\<^sub>C 0"
    by (simp only: t second_coeff Z) simp
qed

theorem second_superposition:
  fixes w :: "'k ctrl \<Rightarrow> complex"
  assumes dbl: "seed + seed \<noteq> 0"
  shows "K1 *\<^sub>V (K0 *\<^sub>V (\<Sum>c\<in>{c. c 0 = 0 \<and> c 2 = 0}.
                    w c *\<^sub>C ket (x0,c,S0))) = 0"
  unfolding cblinfun.sum_right cblinfun.scaleC_right
  by (rule sum.neutral) (auto simp: K1_K0_basis_zero[OF dbl])

corollary K1_K0_Psi0_zero:
  assumes dbl: "seed + seed \<noteq> 0"
  shows "K1 *\<^sub>V (K0 *\<^sub>V Psi0) = 0"
  unfolding Psi0_def by (rule K1_K0_basis_zero[OF dbl]) (simp_all add: c0_def)

corollary P_stop_2:
  assumes dbl: "seed + seed \<noteq> 0"
  shows "Pstop 2 = 0"
  by (simp add: mass_def One_nat_def K1_K0_Psi0_zero[OF dbl])

section \<open>The first mass and the inverse permutation\<close>

definition A1 :: "'k ctrl set" where "A1 = {e\<in>UNIV. good e}"

lemma count_first: "2 ^ CARD('k bit0) = 4 * card A1"
proof -
  let ?F = "\<lambda>e::'k ctrl. (e 1, e (-1), e(1 := 1, -1 := 0))"
  let ?B = "\<lambda>(a,b,e). (e::'k ctrl)(1 := a, -1 := b)"
  have bij: "bij_betw ?F UNIV (UNIV \<times> UNIV \<times> A1)"
    by (rule bij_betw_byWitness[where f'="?B"])
       (auto simp: A1_def good_def sites_diff sites_diff' fun_eq_iff)
  have cb: "CARD(bit) = 2" by (simp add: card_UNIV_length_enum enum_bit_def)
  have c: "CARD('k ctrl) = 2 ^ CARD('k bit0)" by (simp add: card_fun cb)
  have "2 ^ CARD('k bit0) = 2 * (2 * card A1)"
    using bij_betw_same_card[OF bij] by (simp only: card_cartesian_product c cb)
  then show ?thesis by (simp add: mult.assoc[symmetric])
qed

lemma K1_basis:
  "K1 *\<^sub>V ket (x0,c,S0) = (\<Sum>e\<in>A1. hh c e *\<^sub>C ket (x0,e,S0))"
proof -
  have B: "hh c e *\<^sub>C (Pclk *\<^sub>V ket (x1 e,e,S0)) =
           (if good e then hh c e *\<^sub>C ket (x0,e,S0) else 0)" for e
    by (simp only: Pclk_ket clk_def prod.case first_click) (auto simp: good_x1)
  have "K1 *\<^sub>V ket (x0,c,S0) =
        (\<Sum>e\<in>UNIV. if good e then hh c e *\<^sub>C ket (x0,e,S0) else 0)"
    by (simp add: K1_def U_basis cblinfun.scaleC_right cblinfun.sum_right B)
  also have "\<dots> = (\<Sum>e\<in>A1. hh c e *\<^sub>C ket (x0,e,S0))"
    unfolding A1_def by (subst sum.inter_filter) simp_all
  finally show ?thesis .
qed

lemma amp_norm: "norm (amp kT) ^ 2 = 1 / 2 ^ CARD('k bit0)"
proof -
  let ?z = "complex_of_real (1 / sqrt 2)"
  have s: "norm ?z ^ 2 = 1 / 2" by (subst norm_of_real) (simp add: power_divide)
  have "norm (amp kT) ^ 2 = (norm ?z ^ 2) ^ CARD('k bit0)"
    unfolding amp_def by (metis norm_power power_mult mult.commute)
  then show ?thesis by (simp only: s power_divide power_one)
qed

lemma hh_norm: "norm (hh c e) ^ 2 = 1 / 2 ^ CARD('k bit0)"
proof -
  have N: "norm (hb a b) = norm (complex_of_real (1 / sqrt 2))" for a b
    by (simp add: hb_def split: if_splits)
  have "norm (hh c e) = norm (amp kT)"
    by (simp only: hh_def prod_norm[symmetric] N prod_constant amp_def norm_power)
  then show ?thesis by (simp only: amp_norm)
qed

theorem first_mass_basis: "norm (K1 *\<^sub>V ket (x0,c,S0)) ^ 2 = 1 / 4"
proof -
  have R: "(2::real) ^ CARD('k bit0) = 4 * real (card A1)"
    using arg_cong[where f=real, OF count_first] by simp
  have Q: "real (card A1) = (1/4) * 2 ^ CARD('k bit0)" using R by linarith
  let ?v = "\<lambda>e. hh c e *\<^sub>C ket (x0,e,S0)"
  have "norm (K1 *\<^sub>V ket (x0,c,S0)) ^ 2 = (\<Sum>e\<in>A1. norm (?v e) ^ 2)"
    unfolding K1_basis
    by (rule pythagorean_theorem_sum) (auto simp: cinner_ket of_bool_def)
  also have "\<dots> = (\<Sum>e\<in>A1. (1::real) / 2 ^ CARD('k bit0))"
    by (rule sum.cong[OF refl]) (simp only: norm_scaleC norm_ket mult_1_right hh_norm)
  also have "\<dots> = real (card A1) / 2 ^ CARD('k bit0)"
    by (simp add: sum_constant)
  also have "\<dots> = 1 / 4" by (rule divide_eq_imp) (simp, rule Q)
  finally show ?thesis .
qed

corollary P_stop_1: "Pstop 1 = 1 / 4"
  by (simp add: mass_def Psi0_def first_mass_basis)

definition unhalf :: "bool \<Rightarrow> ('k,'m) signal \<Rightarrow> 'k ctrl \<Rightarrow> ('k,'m) signal" where
  "unhalf p x e i = (if ev i = p then x i - x (i + d (e i)) else x i)"
definition unshift :: "('k,'m) signal \<Rightarrow> 'k ctrl \<Rightarrow> ('k,'m) signal" where
  "unshift x e = unhalf True (unhalf False x e) e"

lemma half_inv [simp]:
  "unhalf p (half p x e) e = x"
  "half p (unhalf p x e) e = x"
  by (rule ext; cases p; auto simp: half_def unhalf_def split: if_splits)+

lemma shift_inv [simp]:
  "unshift (shift x e) e = x" "shift (unshift x e) e = x"
  by (simp_all add: unshift_def shift_def)

lemma bij_shift: "bij (\<lambda>x. shift x e)"
  by (rule bij_betw_byWitness[where f'="\<lambda>x. unshift x e"]) auto

lemma bij_fshift: "bij fshift"
  by (rule bij_betw_byWitness[where f'="\<lambda>(x,e,S). (unshift x e,e,S)"])
     (auto simp: fshift_def)

theorem unitary_Ushift: "unitary Ushift"
  unfolding Ushift_def by (rule unitary_classical_operator[OF bij_fshift])

subsection \<open>Unitarity of the cycle and the writer\<close>

lemma hb_square: "(\<Sum>b\<in>UNIV. hb a b * hb b c) = (if a = c then 1 else 0)"
proof -
  define z where "z = complex_of_real (1 / sqrt 2)"
  have s: "(1 / sqrt 2 :: real)^2 + (1 / sqrt 2)^2 = 1"
    by (simp add: power_divide; linarith)
  have zz: "z*z + z*z = 1"
    using arg_cong[where f=complex_of_real, OF s]
    by (simp only: z_def of_real_add power2_eq_square of_real_mult of_real_1)
  have H: "hb i j = (if i = 1 \<and> j = 1 then -z else z)" for i j
    by (simp add: hb_def z_def)
  have B: "(UNIV::bit set) = {0,1}" by (auto intro: dz_bit)
  have twice: "2 * (z*z) = 1" by (simp only: mult_2 zz)
  show ?thesis
    by (cases a rule: dz_bit; cases c rule: dz_bit; simp_all add: B H zz twice)
qed

lemma hh_square: "(\<Sum>g\<in>UNIV. hh e g * hh g f) = of_bool (f = e)"
proof -
  let ?F = "\<lambda>i b. hb (e i) b * hb b (f i)"
  have "(\<Sum>g\<in>UNIV. hh e g * hh g f) = (\<Sum>g\<in>UNIV. \<Prod>i\<in>UNIV. ?F i (g i))"
    by (simp only: hh_def prod.distrib)
  also have "\<dots> = (\<Prod>i\<in>UNIV. \<Sum>b\<in>UNIV. ?F i b)"
    by (subst prod_sum_PiE[where A=UNIV and B="\<lambda>_::'k bit0. (UNIV::bit set)"
          and f="?F"]) simp_all
  also have "\<dots> = of_bool (f = e)"
  proof (cases "f = e")
    case True
    then show ?thesis by (simp add: hb_square)
  next
    case False
    then obtain i where I: "e i \<noteq> f i" by (metis ext)
    have "(\<Prod>j\<in>UNIV. \<Sum>b\<in>UNIV. ?F j b) = 0"
      by (rule prod_zero, simp, rule bexI[where x=i]) (simp_all add: hb_square I)
    then show ?thesis using False by simp
  qed
  finally show ?thesis .
qed

lemma Hc_ket: "Hc *\<^sub>V ket e = (\<Sum>f\<in>UNIV. hh e f *\<^sub>C ket f)"
  by (simp only: Hc_def mix_ket)

lemma Hc_square: "Hc o\<^sub>C\<^sub>L Hc = id_cblinfun"
  apply (rule equal_ket, rule cinner_ket_eqI)
  apply (subst cblinfun_apply_cblinfun_compose)
  apply (subst Hc_ket)
  by (simp add: cblinfun.sum_right cblinfun.scaleC_right cinner_sum_right
      Hc_coeff hh_square cinner_ket)

lemma Hc_adj: "adj Hc = Hc"
proof -
  have b: "cnj (hb i j) = hb j i" for i j by (auto simp: hb_def)
  have h: "cnj (hh e f) = hh f e" for e f by (simp only: hh_def cnj_prod b)
  show ?thesis
    by (rule equal_ket, rule cinner_ket_eqI, subst cinner_adj_right,
        subst cinner_commute) (simp only: Hc_coeff h)
qed

theorem unitary_Hc: "unitary Hc"
  by (simp add: unitary_def Hc_adj Hc_square)

theorem unitary_Ubs: "unitary Ubs"
  unfolding Ubs_def by (intro unitary_tensor_op unitary_id unitary_Hc)

theorem unitary_U: "unitary U"
  unfolding U_def by (rule unitary_cblinfun_compose[OF unitary_Ushift unitary_Ubs])

theorem unitary_Wwrite: "unitary Wwrite"
proof -
  have cancel: "symd (symd A B) B = A" for A B :: "('k,'m) mem"
    by (auto simp: symd_def)
  have "bij fwrite"
    by (rule bij_betw_byWitness[where f'=fwrite]) (auto simp: fwrite_def cancel)
  then show ?thesis unfolding Wwrite_def by (rule unitary_classical_operator)
qed

theorem first_two:
  assumes "seed + seed \<noteq> 0" "c 0 = 0" "c 2 = 0"
  shows "norm (K1 *\<^sub>V ket (x0,c,S0)) ^ 2 = 1/4 \<and>
         K1 *\<^sub>V (K0 *\<^sub>V ket (x0,c,S0)) = 0 \<and> unitary U"
  using first_mass_basis[of c] K1_K0_basis_zero[where c=c, OF assms] unitary_U by blast

subsection \<open>A general coin\<close>

definition entry :: "coin_op \<Rightarrow> bit \<Rightarrow> bit \<Rightarrow> complex" where
  "entry C a b = ket b \<bullet>\<^sub>C (C *\<^sub>V ket a)"
definition coin_U :: "coin_op \<Rightarrow> ('k,'m) walk_op" where
  "coin_U C = Ushift o\<^sub>C\<^sub>L tensor_op id_cblinfun
     (tensor_op (mix (\<lambda>e f. \<Prod>i\<in>UNIV. entry C (e i) (f i))) id_cblinfun)"
definition coin_mass :: "'k itself \<Rightarrow> 'm itself \<Rightarrow> coin_op \<Rightarrow> real" where
  "coin_mass u v C = norm (Pclk *\<^sub>V (coin_U C *\<^sub>V
     (Wwrite *\<^sub>V (Pnc *\<^sub>V (coin_U C *\<^sub>V Psi0))))) ^ 2"

definition coin_p :: "coin_op \<Rightarrow> real" where "coin_p C = norm (entry C 0 0) ^ 2"
definition coin_h :: "coin_op \<Rightarrow> real" where "coin_h C = norm (entry (C o\<^sub>C\<^sub>L C) 0 1) ^ 2"

lemma entry_hadamard: "entry hadamard a b = hb a b"
proof -
  have enum: "(Enum.enum :: bit list) = [0,1]" by (simp add: enum_bit_def)
  have card: "CARD(bit) = 2" by (simp add: card_UNIV_length_enum enum)
  have M: "\<And>i j. i < 2 \<Longrightarrow> j < 2 \<Longrightarrow> mat_of_cblinfun hadamard $$ (i,j)
      = Rep_ell2 (hadamard *\<^sub>V ket (Enum.enum ! j)) (Enum.enum ! i)"
    using mat_of_cblinfun_ell2_component[of _ _ hadamard] card by simp
  have H: "mat_of_cblinfun hadamard $$ (0,0) = 1 / sqrt 2"
          "mat_of_cblinfun hadamard $$ (0,1) = 1 / sqrt 2"
          "mat_of_cblinfun hadamard $$ (1,0) = 1 / sqrt 2"
          "mat_of_cblinfun hadamard $$ (1,1) = - (1 / sqrt 2)"
    by (simp_all add: matrix_hadamard_def mat_of_rows_list_def numeral_2_eq_2)
  show ?thesis
    by (cases a rule: dz_bit; cases b rule: dz_bit;
        use M[of 0 0] M[of 0 1] M[of 1 0] M[of 1 1] H in
        \<open>simp_all add: enum entry_def hb_def cinner_ket_left\<close>)
qed

lemma coin_U_hadamard: "coin_U hadamard = U"
  by (simp add: coin_U_def U_def Ubs_def Hc_def hh_def[abs_def] entry_hadamard)

lemma coin_mass_hadamard:
  assumes "seed + seed \<noteq> 0"
  shows "coin_mass kT mT hadamard = 0"
  using K1_K0_Psi0_zero[OF assms]
  by (simp add: coin_mass_def coin_U_hadamard K1_def K0_def)

end

section \<open>The ring specialization\<close>

locale ducci =
  fixes kT :: "'k::finite itself" and mT :: "'m::{finite,comm_ring_1} itself"
  assumes large: "2 \<le> CARD('k)" and two_m: "(2::'m) \<noteq> 0"
begin

sublocale seeded: ducci_seed kT mT "1"
  by unfold_locales (simp_all add: large)

lemma dbl_one: "(1::'m) + 1 \<noteq> 0" by (simp add: two_m)

lemmas K1_K0_Psi0_zero = seeded.K1_K0_Psi0_zero[OF dbl_one]
lemmas P_stop_2 = seeded.P_stop_2[OF dbl_one]
lemmas P_stop_1 = seeded.P_stop_1
lemmas first_two = seeded.first_two[OF dbl_one]
lemmas unitary_Ushift = seeded.unitary_Ushift
lemmas unitary_U = seeded.unitary_U

end

interpretation six_five: ducci "TYPE(3)" "TYPE(5)"
  by unfold_locales simp_all

lemmas P_stop_2_six_five = six_five.P_stop_2
lemmas P_stop_1_six_five = six_five.P_stop_1

section \<open>Odd length with simultaneous updates within each parity class\<close>

lemma odd_last_even: "even (Rep_bit1 (-1::'k::finite bit1))"
proof -
  let ?n = "int CARD('k bit1)"
  have L: "1 < ?n" by (rule one_less_int_card)
  have "(-1::int) mod ?n = (-1 + ?n) mod ?n" by (rule mod_add_self2[symmetric])
  also have "\<dots> = -1 + ?n" by (rule mod_pos_pos_trivial) (use L in \<open>linarith+\<close>)
  finally have R: "(-1::int) mod ?n = -1 + ?n" .
  show ?thesis unfolding uminus_bit1_def Abs_bit1'_code bit1.Rep_1 R
    by (simp add: even_minus)
qed

definition odd_half :: "bool \<Rightarrow> ('k::finite bit1 \<Rightarrow> 'm::ab_group_add) \<Rightarrow>
    ('k bit1 \<Rightarrow> bit) \<Rightarrow> ('k bit1 \<Rightarrow> 'm)" where
  "odd_half p x e i = (if even (Rep_bit1 i) = p
    then x i + x (i + (if e i = 1 then 1 else -1)) else x i)"

definition odd_shift :: "('k::finite bit1 \<Rightarrow> 'm::ab_group_add) \<Rightarrow>
    ('k bit1 \<Rightarrow> bit) \<Rightarrow> ('k bit1 \<Rightarrow> 'm)" where
  "odd_shift x e = odd_half False (odd_half True x e) e"

theorem odd_mutual_seam:
  fixes e :: "'k::finite bit1 \<Rightarrow> bit"
  assumes "e 0 = 0" "e (-1) = 1"
  shows "\<not> surj (\<lambda>x::'k bit1 \<Rightarrow> 'm::comm_ring_1. odd_shift x e)"
proof
  assume s: "surj (\<lambda>x::'k bit1 \<Rightarrow> 'm. odd_shift x e)"
  obtain x where E: "odd_shift x e = (\<lambda>i. if i = 0 then (1::'m) else 0)"
    using s unfolding surj_def by metis
  have "odd_shift x e 0 = odd_shift x e (-1)"
    by (simp add: odd_shift_def odd_half_def bit1.Rep_0 odd_last_even assms add.commute)
  then show False by (simp add: E)
qed

context ducci_seed
begin

section \<open>Classifying all second clicks\<close>

lemma second_hit_fixed:
  assumes dbl: "seed + seed \<noteq> 0" and hit: "q (shift (x1 e) f) \<in> S1 e"
  shows "shift (x1 e) f = x1 e"
proof -
  let ?x = "x1 e"
  let ?y = "ystep ?x f"
  let ?z = "shift ?x f"
  have "q ?z = q x0 \<or> q ?z = q ?x"
    using hit by (auto simp: S1_def symd_def S0_def)
  then obtain r where R: "?z = rot r x0 \<or> ?z = rot r ?x" using qD by blast
  have X: "?x i = 0 \<or> ?x i = seed" for i by (auto simp: x1_at)
  have R': "?z i = x0 (i+r) \<or> ?z i = ?x (i+r)" for i using R by (metis rot_def)
  have Z: "?z i = 0 \<or> ?z i = seed" for i
    using R'[of i] X[of "i+r"] by (auto simp: x0_def split: if_splits)
  have Y: "?y i = 0 \<or> ?y i = seed" for i
    using X[of i] Z[of i] by (cases "ev i") (simp_all add: shift_def half_def)
  have keep: "half p w f i \<noteq> 0"
    if nz: "w i \<noteq> 0" and b: "\<And>j. w j = 0 \<or> w j = seed" for p w i
    using nz b[of i] b[of "i + d (f i)"] dbl by (auto simp: half_def)
  let ?A = "{i. ?x i \<noteq> 0}"
  let ?B = "{i. ?z i \<noteq> 0}"
  have sub: "?A \<subseteq> ?B" unfolding shift_def
    by (rule Collect_mono, rule impI, rule keep, rule keep, assumption, rule X, rule Y)
  have imp: "x0 j \<noteq> 0 \<Longrightarrow> ?x j \<noteq> 0" for j
    by (cases "j = 0") (simp_all add: x0_def x1_vals)
  have step: "?z i \<noteq> 0 \<Longrightarrow> ?x (i+r) \<noteq> 0" for i
    using R'[of i] imp[of "i+r"] by metis
  have im: "(\<lambda>i. i + r) ` ?B \<subseteq> ?A"
    by (rule image_subsetI) (simp only: mem_Collect_eq, rule step, assumption)
  have le: "card ?B \<le> card ?A"
    by (rule card_inj_on_le[where f="\<lambda>i. i + r"])
       (simp add: inj_on_def, rule im, simp)
  have eq: "?A = ?B" by (rule card_seteq[OF _ sub le]) simp
  show ?thesis
  proof (rule ext)
    fix i
    have "i \<in> ?A \<longleftrightarrow> i \<in> ?B" by (rule arg_cong[where f="\<lambda>A. i \<in> A"]) (rule eq)
    then show "?z i = ?x i" using X[of i] Z[of i] by auto
  qed
qed

lemma shift_fixed_iff:
  "shift x f = x \<longleftrightarrow> (\<forall>j. x j \<noteq> 0 \<longrightarrow> f (j+1) = 1 \<and> f (j-1) = 0)"
proof -
  have E: "shift x f = x \<longleftrightarrow> (\<forall>i. x (i + d (f i)) = 0)"
  proof
    assume h: "shift x f = x"
    have a: "ystep x f = x"
    proof (rule ext)
      fix i
      show "ystep x f i = x i" using fun_cong[OF h, of i]
        by (cases "ev i") (simp_all add: shift_def half_def)
    qed
    have b: "half False x f = x" using h unfolding shift_def a .
    show "\<forall>i. x (i + d (f i)) = 0"
    proof
      fix i
      show "x (i + d (f i)) = 0" using fun_cong[OF a, of i] fun_cong[OF b, of i]
        by (cases "ev i") (simp_all add: half_def)
    qed
  next
    assume h: "\<forall>i. x (i + d (f i)) = 0"
    have "half p x f = x" for p by (rule ext) (simp add: half_def h)
    then show "shift x f = x" by (simp add: shift_def)
  qed
  show ?thesis unfolding E
  proof
    assume h: "\<forall>i. x (i + d (f i)) = 0"
    show "\<forall>j. x j \<noteq> 0 \<longrightarrow> f (j+1) = 1 \<and> f (j-1) = 0"
    proof (intro allI impI)
      fix j assume nz: "x j \<noteq> 0"
      show "f (j+1) = 1 \<and> f (j-1) = 0"
        using nz h[rule_format, of "j+1"] h[rule_format, of "j-1"]
        by (cases "f (j+1)" rule: dz_bit; cases "f (j-1)" rule: dz_bit; simp_all add: d_def)
    qed
  next
    assume h: "\<forall>j. x j \<noteq> 0 \<longrightarrow> f (j+1) = 1 \<and> f (j-1) = 0"
    then have a: "x j = 0 \<or> (f (j+1) = 1 \<and> f (j-1) = 0)" for j by blast
    show "\<forall>i. x (i + d (f i)) = 0"
    proof
      fix i
      show "x (i + d (f i)) = 0" using a[of "i+1"] a[of "i-1"]
        by (cases "f i" rule: dz_bit) (auto simp: d_def)
    qed
  qed
qed

definition far :: "bit \<Rightarrow> 'k bit0" where "far a = (if a = 0 then 2 else -2)"
definition accept :: "bit \<Rightarrow> 'k ctrl \<Rightarrow> bool" where
  "accept a f \<longleftrightarrow> good f \<and> f 0 = a \<and> f (far a) = 1 - a"

theorem second_event:
  assumes dbl: "seed + seed \<noteq> 0"
  shows "(\<not> good e \<and> q (shift (x1 e) f) \<in> S1 e) \<longleftrightarrow>
         (e 1 = f 0 \<and> e (-1) = f 0 \<and> accept (f 0) f)"
proof -
  let ?P = "\<lambda>j. f (j+1) = 1 \<and> f (j-1) = 0"
  have N: "q (x1 e) \<in> S1 e \<longleftrightarrow> \<not> good e"
    using first_click[of e] by (auto simp: S1_def symd_def S0_def)
  have H: "q (shift (x1 e) f) \<in> S1 e \<longleftrightarrow> \<not> good e \<and> shift (x1 e) f = x1 e"
    using N second_hit_fixed[where e=e and f=f, OF dbl] by metis
  have X: "x1 e j \<noteq> 0 \<longleftrightarrow> j = 0 \<or> (j = 1 \<and> e 1 = 0) \<or> (j = -1 \<and> e (-1) = 1)"
    for j by (auto simp: x1_at)
  have D: "(\<forall>j. x1 e j \<noteq> 0 \<longrightarrow> ?P j) \<longleftrightarrow>
    ?P 0 \<and> (e 1 = 0 \<longrightarrow> ?P 1) \<and> (e (-1) = 1 \<longrightarrow> ?P (-1))"
    unfolding X by metis
  have M: "(-1::'k bit0) - 1 = -2" by (metis diff_conv_add_uminus minus_add_distrib one_add_one)
  show ?thesis unfolding H shift_fixed_iff D M
    by (cases "e 1" rule: dz_bit; cases "e (-1)" rule: dz_bit;
        cases "f 0" rule: dz_bit; simp_all add: good_def accept_def far_def)
qed

subsection \<open>Second mass for two arbitrary control matrices\<close>

definition run :: "'k weights \<Rightarrow> ('k,'m) walk_op" where
  "run w = Ushift o\<^sub>C\<^sub>L tensor_op id_cblinfun (tensor_op (mix w) id_cblinfun)"

lemma run_ket:
  "run w *\<^sub>V ket (x,e,S) = (\<Sum>f\<in>UNIV. w e f *\<^sub>C ket (shift x f,f,S))"
proof -
  have M: "ket f \<bullet>\<^sub>C (mix w *\<^sub>V ket e) = w e f" for f
    unfolding mix_ket cinner_sum_right cinner_scaleC_right
    by (subst dz_sum_at[where i=f]) (auto simp: cinner_ket of_bool_def)
  let ?B = "tensor_op id_cblinfun (tensor_op (mix w) id_cblinfun) :: ('k,'m) walk_op"
  have B: "?B *\<^sub>V ket (x,e,S) = (\<Sum>g\<in>UNIV. w e g *\<^sub>C ket (x,g,S))"
  proof (rule cinner_ket_eqI)
    fix t :: "('k,'m) st"
    obtain y f T where t: "t = (y,f,T)" by (cases t) auto
    show "ket t \<bullet>\<^sub>C (?B *\<^sub>V ket (x,e,S)) =
          ket t \<bullet>\<^sub>C (\<Sum>g\<in>UNIV. w e g *\<^sub>C ket (x,g,S))"
      unfolding t tensor_coeff M cinner_sum_right cinner_scaleC_right
      by (subst dz_sum_at[where i=f]) (auto simp: cinner_ket of_bool_def)
  qed
  show ?thesis by (simp add: run_def B cblinfun.sum_right cblinfun.scaleC_right
      Ushift_ket fshift_def)
qed

definition second :: "'k weights \<Rightarrow> 'k weights \<Rightarrow> 'k ctrl \<Rightarrow> ('k,'m) st ell2" where
  "second w v c = Pclk *\<^sub>V (run v *\<^sub>V
     (Wwrite *\<^sub>V (Pnc *\<^sub>V (run w *\<^sub>V ket (x0,c,S0)))))"

definition route_amp :: "'k weights \<Rightarrow> 'k weights \<Rightarrow> 'k ctrl \<Rightarrow> bit \<Rightarrow> 'k ctrl \<Rightarrow> complex" where
  "route_amp w v c a f = (\<Sum>e\<in>{e\<in>UNIV. e 1 = a \<and> e (-1) = a}. w c e * v e f)"

lemma route_amp_all:
  "route_amp w v c a f =
   (\<Sum>e\<in>UNIV. if e 1 = a \<and> e (-1) = a then w c e * v e f else 0)"
  unfolding route_amp_def by (subst sum.inter_filter) simp_all

definition tgt :: "'k ctrl \<Rightarrow> ('k,'m) st" where
  "tgt f = (x1 (\<lambda>_. f 0), f, S1 (\<lambda>_. f 0))"

lemma second_vector:
  assumes dbl: "seed + seed \<noteq> 0"
  shows "second w v c = (\<Sum>f\<in>UNIV.
    (if accept (f 0) f then route_amp w v c (f 0) f else 0) *\<^sub>C ket (tgt f))"
proof -
  let ?h = "\<lambda>e f. if good e then 0 else clicked (x1 e) f (S1 e)"
  have B: "Wwrite *\<^sub>V (Pnc *\<^sub>V ket (shift x0 e,e,S0)) = branch e" for e
    unfolding x1_def[symmetric]
    by (cases "good e") (simp_all add: branch_def Pnc_ket clk_def
        first_click Wwrite_ket fwrite_def S1_def)
  have D: "Pclk *\<^sub>V (run v *\<^sub>V branch e) = (\<Sum>f\<in>UNIV. v e f *\<^sub>C ?h e f)" for e
    by (cases "good e") (simp_all add: branch_def run_ket cblinfun.sum_right
        cblinfun.scaleC_right Pclk_ket clk_def fshift_def clicked_def)
  have H: "?h e f = (if e 1 = f 0 \<and> e (-1) = f 0 \<and> accept (f 0) f
                       then ket (tgt f) else 0)" for e f
  proof -
    have E: "x1 e = x1 (\<lambda>_. f 0)" if "e 1 = f 0" "e (-1) = f 0"
      by (rule ext) (simp only: x1_at that)
    have A: "?h e f = (if \<not> good e \<and> q (shift (x1 e) f) \<in> S1 e
        then ket (shift (x1 e) f,f,S1 e) else 0)"
      by (auto simp: clicked_def)
    show ?thesis unfolding A second_event[OF dbl]
    proof (rule if_cong[OF refl])
      assume C: "e 1 = f 0 \<and> e (-1) = f 0 \<and> accept (f 0) f"
      have X: "x1 e = x1 (\<lambda>_. f 0)" by (rule E) (use C in auto)
      have Z: "shift (x1 e) f = x1 e"
        by (rule second_hit_fixed[OF dbl])
           (use C second_event[where e=e and f=f, OF dbl] in blast)
      show "ket (shift (x1 e) f,f,S1 e) = ket (tgt f)"
        by (simp only: Z) (simp only: tgt_def S1_def X)
    qed simp
  qed
  have "second w v c = (\<Sum>e\<in>UNIV. \<Sum>f\<in>UNIV. (w c e * v e f) *\<^sub>C ?h e f)"
    by (simp only: second_def run_ket cblinfun.sum_right cblinfun.scaleC_right
        B D scaleC_sum_right scaleC_scaleC)
  also have "\<dots> = (\<Sum>f\<in>UNIV. \<Sum>e\<in>UNIV. (w c e * v e f) *\<^sub>C ?h e f)"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>f\<in>UNIV.
    (if accept (f 0) f then route_amp w v c (f 0) f else 0) *\<^sub>C ket (tgt f))"
  proof (rule sum.cong[OF refl])
    fix f :: "'k ctrl"
    show "(\<Sum>e\<in>UNIV. (w c e * v e f) *\<^sub>C ?h e f) =
          (if accept (f 0) f then route_amp w v c (f 0) f else 0) *\<^sub>C ket (tgt f)"
    proof (cases "accept (f 0) f")
      case False
      then show ?thesis by (simp add: H)
    next
      case True
      show ?thesis
        unfolding if_P[OF True] route_amp_all scaleC_sum_left
        by (rule sum.cong[OF refl]) (auto simp: H True split: if_splits)
    qed
  qed
  finally show ?thesis .
qed

definition side_mass :: "'k weights \<Rightarrow> 'k weights \<Rightarrow> 'k ctrl \<Rightarrow> bit \<Rightarrow> real" where
  "side_mass w v c a = (\<Sum>f\<in>{f\<in>UNIV. accept a f}. norm (route_amp w v c a f)^2)"

lemma side_mass_all:
  "side_mass w v c a =
   (\<Sum>f\<in>UNIV. if accept a f then norm (route_amp w v c a f)^2 else 0)"
  unfolding side_mass_def by (subst sum.inter_filter) simp_all

theorem two_mix_mass:
  assumes dbl: "seed + seed \<noteq> 0"
  shows "norm (second w v c)^2 = side_mass w v c 0 + side_mass w v c 1"
proof -
  let ?u = "\<lambda>f. if accept (f 0) f then route_amp w v c (f 0) f else 0"
  have "norm (second w v c)^2 = (\<Sum>f\<in>UNIV. norm (?u f *\<^sub>C ket (tgt f))^2)"
    unfolding second_vector[OF dbl]
    by (rule pythagorean_theorem_sum) (auto simp: tgt_def cinner_ket of_bool_def)
  also have "\<dots> = side_mass w v c 0 + side_mass w v c 1"
    unfolding side_mass_all
    apply (subst sum.distrib[symmetric])
    apply (rule sum.cong[OF refl])
    subgoal for f by (cases "f 0" rule: dz_bit)
        (simp_all add: accept_def norm_scaleC norm_ket split: if_splits)
    done
  finally show ?thesis .
qed

lemma entry_ket: "C *\<^sub>V ket a = (\<Sum>b\<in>UNIV. entry C a b *\<^sub>C ket b)"
proof (rule cinner_ket_eqI)
  fix b :: bit
  show "ket b \<bullet>\<^sub>C (C *\<^sub>V ket a) =
        ket b \<bullet>\<^sub>C (\<Sum>j\<in>UNIV. entry C a j *\<^sub>C ket j)"
    unfolding cinner_sum_right cinner_scaleC_right
    by (subst dz_sum_at[where i=b]) (auto simp: entry_def cinner_ket of_bool_def)
qed

lemma entry_comp:
  "entry (B o\<^sub>C\<^sub>L A) a c = (\<Sum>b\<in>UNIV. entry A a b * entry B b c)"
  unfolding entry_def[where C="B o\<^sub>C\<^sub>L A"] cblinfun_apply_cblinfun_compose
  by (subst entry_ket[where C=A])
     (simp only: cblinfun.sum_right cblinfun.scaleC_right cinner_sum_right
        cinner_scaleC_right entry_def)

lemma entry_adj: "entry (adj C) a b = cnj (entry C b a)"
  unfolding entry_def by (subst cinner_adj_right, rule cinner_commute)

lemma col2:
  assumes U: "unitary C"
  shows "norm (entry C a 0)^2 + norm (entry C a 1)^2 = 1"
proof -
  have B: "(UNIV::bit set) = {0,1}" by (auto intro: dz_bit)
  have E: "norm (C *\<^sub>V ket a)^2 = (\<Sum>b\<in>UNIV. norm (entry C a b *\<^sub>C ket b)^2)"
    unfolding entry_ket
    by (rule pythagorean_theorem_sum) (auto simp: cinner_ket of_bool_def)
  show ?thesis using E[symmetric]
    by (simp add: B norm_scaleC norm_ket isometry_preserves_norm[OF unitary_isometry[OF U]])
qed

lemma coin_norms:
  assumes U: "unitary C"
  shows "norm (entry C 0 1)^2 = 1 - coin_p C"
        "norm (entry C 1 0)^2 = 1 - coin_p C"
        "norm (entry C 1 1)^2 = coin_p C"
proof -
  have V: "unitary (adj C)" by (simp add: U)
  have R: "norm (entry C 0 0)^2 + norm (entry C 1 0)^2 = 1"
    using col2[where a=0, OF V] by (simp only: entry_adj complex_mod_cnj)
  show "norm (entry C 0 1)^2 = 1 - coin_p C"
    unfolding coin_p_def using col2[where a=0, OF U] by linarith
  show "norm (entry C 1 0)^2 = 1 - coin_p C"
    unfolding coin_p_def using R by linarith
  show "norm (entry C 1 1)^2 = coin_p C"
    unfolding coin_p_def using R col2[where a=1, OF U] by linarith
qed

subsection \<open>Site-dependent coins\<close>

definition layer :: "('k bit0 \<Rightarrow> coin_op) \<Rightarrow> 'k weights" where
  "layer A e f = (\<Prod>i\<in>UNIV. entry (A i) (e i) (f i))"

definition factor2 :: "('k bit0 \<Rightarrow> coin_op) \<Rightarrow> ('k bit0 \<Rightarrow> coin_op) \<Rightarrow>
    'k ctrl \<Rightarrow> bit \<Rightarrow> 'k bit0 \<Rightarrow> bit \<Rightarrow> complex" where
  "factor2 A B c a i b = (if i = 1 \<or> i = -1
    then entry (A i) (c i) a * entry (B i) a b
    else entry (B i o\<^sub>C\<^sub>L A i) (c i) b)"

lemma route_prod:
  "route_amp (layer A) (layer B) c a f = (\<Prod>i\<in>UNIV. factor2 A B c a i (f i))"
proof -
  let ?S = "\<lambda>i::'k bit0. if i = 1 \<or> i = -1 then {a} else UNIV"
  let ?F = "\<lambda>i b. entry (A i) (c i) b * entry (B i) b (f i)"
  have E: "{e\<in>UNIV. e 1 = a \<and> e (-1) = a} = PiE UNIV ?S"
  proof (subst Set.set_eq_iff, rule allI)
    fix e :: "'k ctrl"
    have H: "e 1 = a \<and> e (-1) = a \<longleftrightarrow> (\<forall>i. e i \<in> ?S i)"
    proof
      assume "e 1 = a \<and> e (-1) = a"
      then show "\<forall>i. e i \<in> ?S i" by (auto split: if_splits)
    next
      assume h: "\<forall>i. e i \<in> ?S i"
      show "e 1 = a \<and> e (-1) = a"
        using h[rule_format, of 1] h[rule_format, of "-1"] by simp
    qed
    show "e \<in> {e\<in>UNIV. e 1 = a \<and> e (-1) = a} \<longleftrightarrow> e \<in> PiE UNIV ?S"
      by (simp add: PiE_iff extensional_def H)
  qed
  have "route_amp (layer A) (layer B) c a f = (\<Sum>e\<in>PiE UNIV ?S. \<Prod>i\<in>UNIV. ?F i (e i))"
    by (simp only: route_amp_def E layer_def prod.distrib)
  also have "\<dots> = (\<Prod>i\<in>UNIV. \<Sum>b\<in>?S i. ?F i b)"
    by (rule prod_sum_PiE[where A=UNIV and B="?S" and f="?F", symmetric]) simp_all
  also have "\<dots> = (\<Prod>i\<in>UNIV. factor2 A B c a i (f i))"
    by (rule prod.cong[OF refl]) (auto simp: factor2_def entry_comp split: if_splits)
  finally show ?thesis .
qed

lemma four_sites:
  fixes W :: "'k bit0 \<Rightarrow> bit \<Rightarrow> real" and i j r s :: "'k bit0"
  assumes neq: "i \<noteq> j" "i \<noteq> r" "i \<noteq> s" "j \<noteq> r" "j \<noteq> s" "r \<noteq> s"
    and rest: "\<And>k. k \<noteq> i \<Longrightarrow> k \<noteq> j \<Longrightarrow> k \<noteq> r \<Longrightarrow> k \<noteq> s \<Longrightarrow> W k 0 + W k 1 = 1"
  shows "(\<Sum>f\<in>{f\<in>UNIV. f i = a \<and> f j = b \<and> f r = u \<and> f s = v}.
           \<Prod>k\<in>UNIV. W k (f k)) = W i a * (W j b * (W r u * W s v))"
proof -
  let ?S = "\<lambda>k. if k=i then {a} else if k=j then {b} else
                 if k=r then {u} else if k=s then {v} else UNIV"
  let ?F = "\<lambda>k. \<Sum>x\<in>?S k. W k x"
  have rev: "j \<noteq> i" "r \<noteq> i" "s \<noteq> i" "r \<noteq> j" "s \<noteq> j" "s \<noteq> r" using neq by auto
  have E: "{f\<in>UNIV. f i = a \<and> f j = b \<and> f r = u \<and> f s = v} = PiE UNIV ?S"
  proof (subst Set.set_eq_iff, rule allI)
    fix f :: "'k ctrl"
    have H: "f i = a \<and> f j = b \<and> f r = u \<and> f s = v \<longleftrightarrow> (\<forall>k. f k \<in> ?S k)"
    proof
      assume "f i = a \<and> f j = b \<and> f r = u \<and> f s = v"
      then show "\<forall>k. f k \<in> ?S k" by (auto split: if_splits)
    next
      assume h: "\<forall>k. f k \<in> ?S k"
      show "f i = a \<and> f j = b \<and> f r = u \<and> f s = v"
        using h[rule_format, of i] h[rule_format, of j]
          h[rule_format, of r] h[rule_format, of s] by (simp add: rev)
    qed
    show "f \<in> {f\<in>UNIV. f i = a \<and> f j = b \<and> f r = u \<and> f s = v} \<longleftrightarrow> f \<in> PiE UNIV ?S"
      by (simp add: PiE_iff extensional_def H)
  qed
  have U: "(UNIV::bit set) = {0,1}" by (auto intro: dz_bit)
  have "(\<Sum>f\<in>PiE UNIV ?S. \<Prod>k\<in>UNIV. W k (f k)) = (\<Prod>k\<in>UNIV. ?F k)"
    by (rule prod_sum_PiE[where A=UNIV and B="?S" and f=W, symmetric]) simp_all
  also have "\<dots> = (\<Prod>k\<in>{i,j,r,s}. ?F k)"
    by (rule prod.mono_neutral_right) (auto simp: U rest split: if_splits)
  also have "\<dots> = W i a * (W j b * (W r u * W s v))" by (simp add: neq rev)
  finally show ?thesis unfolding E .
qed

theorem site_coin_mass:
  assumes U: "\<And>i. unitary (A i)" and V: "\<And>i. unitary (B i)"
  shows "side_mass (layer A) (layer B) c a =
    norm (factor2 A B c a 1 1)^2 * (norm (factor2 A B c a (-1) 0)^2 *
    (norm (factor2 A B c a 0 a)^2 * norm (factor2 A B c a (far a) (1-a))^2))"
proof -
  have evF: "ev (far a)" by (simp add: far_def ev_neg split: if_splits)
  have "far a = 2 \<or> far a = -2"
    by (cases "a = 0") (simp_all add: far_def)
  then have nz: "0 \<noteq> far a" by (metis site_two neg_equal_0_iff_equal)
  have N: "1 \<noteq> far a" "-1 \<noteq> far a" by (metis evF ev01(2) ev_m1)+
  have E: "accept a f \<longleftrightarrow> f 1 = 1 \<and> f (-1) = 0 \<and> f 0 = a \<and> f (far a) = 1-a"
    for f by (simp add: accept_def good_def conj_assoc)
  let ?W = "\<lambda>i b. norm (factor2 A B c a i b)^2"
  have R: "?W i 0 + ?W i 1 = 1" if "i \<noteq> 1" "i \<noteq> -1" for i
  proof -
    have D: "unitary (B i o\<^sub>C\<^sub>L A i)" by (rule unitary_cblinfun_compose[OF V[of i] U[of i]])
    show ?thesis by (simp add: factor2_def that col2[OF D])
  qed
  show ?thesis
    unfolding side_mass_def E route_prod prod_norm[symmetric] prod_power_distrib
    by (rule four_sites[where W="?W"], rule sites_diff, simp, rule N(1),
        simp, rule N(2), rule nz, rule R) assumption+
qed

subsection \<open>The same unitary coin at every site and time\<close>

theorem coin_second_mass:
  assumes dbl: "seed + seed \<noteq> 0" and U: "unitary C"
  shows "coin_mass kT mT C =
    (let p = coin_p C; b = 1 - p; h = coin_h C in p*b*(p^2 + b^2)*h*(1-h))"
proof -
  let ?A = "\<lambda>_::'k bit0. C"
  let ?D = "C o\<^sub>C\<^sub>L C"
  have M: "coin_mass kT mT C = norm (second (layer ?A) (layer ?A) c0)^2"
    by (simp only: coin_mass_def coin_U_def second_def run_def layer_def[abs_def] Psi0_def)
  have L: "factor2 ?A ?A c0 a 1 b = entry C 0 a * entry C a b"
          "factor2 ?A ?A c0 a (-1) b = entry C 0 a * entry C a b"
          "factor2 ?A ?A c0 a 0 b = entry ?D 0 b" for a b
    by (simp_all add: factor2_def c0_def)
  have F: "factor2 ?A ?A c0 a (far a) b = entry ?D 0 b" for a b
  proof -
    have "ev (far a)" by (simp add: far_def ev_neg split: if_splits)
    then have "far a \<noteq> 1" "far a \<noteq> -1" by auto
    then show ?thesis by (simp add: factor2_def c0_def)
  qed
  have P: "norm (entry C 0 0)^2 = coin_p C" by (rule coin_p_def[symmetric])
  have H: "norm (entry ?D 0 1)^2 = coin_h C" by (rule coin_h_def[symmetric])
  have V: "unitary ?D" by (rule unitary_cblinfun_compose[OF U U])
  have J: "norm (entry ?D 0 0)^2 = 1 - coin_h C"
    using H col2[where a=0, OF V] by linarith
  have S: "side_mass (layer ?A) (layer ?A) c0 a =
      norm (factor2 ?A ?A c0 a 1 1)^2 * (norm (factor2 ?A ?A c0 a (-1) 0)^2 *
      (norm (factor2 ?A ?A c0 a 0 a)^2 * norm (factor2 ?A ?A c0 a (far a) (1-a))^2))"
      for a by (rule site_coin_mass) (rule U)+
  show ?thesis
    by (simp only: M two_mix_mass[OF dbl] S
        L F diff_zero diff_self norm_mult power_mult_distrib P H J coin_norms[OF U] Let_def)
       (simp only: power2_eq_square distrib_left distrib_right mult.assoc mult.left_commute mult.commute)
qed

theorem coin_second_zero_iff:
  assumes dbl: "seed + seed \<noteq> 0" and U: "unitary C"
  shows "coin_mass kT mT C = 0 \<longleftrightarrow>
    (let D = C o\<^sub>C\<^sub>L C in
      (entry D 0 1 = 0 \<and> entry D 1 0 = 0) \<or>
      (entry D 0 0 = 0 \<and> entry D 1 1 = 0))"
proof -
  let ?p = "coin_p C"
  let ?h = "coin_h C"
  let ?D = "C o\<^sub>C\<^sub>L C"
  have V: "unitary ?D" by (rule unitary_cblinfun_compose[OF U U])
  have N: "?p^2 + (1 - ?p)^2 \<noteq> 0" by (auto simp: sum_power2_eq_zero_iff)
  have Z0: "norm z ^ 2 = 0 \<longleftrightarrow> z = 0" for z :: complex by simp
  have H: "?h = 0" if "?p = 0 \<or> 1 - ?p = 0"
  proof -
    have B: "(UNIV::bit set) = {0,1}" by (auto intro: dz_bit)
    have "(entry C 0 0 = 0 \<and> entry C 1 1 = 0) \<or> entry C 0 1 = 0"
      using that coin_norms[OF U] by (metis coin_p_def Z0)
    then show ?thesis by (auto simp: coin_h_def entry_comp B)
  qed
  have Z: "coin_mass kT mT C = 0 \<longleftrightarrow> ?h = 0 \<or> 1 - ?h = 0"
    unfolding coin_second_mass[OF dbl U] Let_def mult_eq_0_iff using N H by blast
  have D: "norm (entry ?D 0 1)^2 = ?h" "norm (entry ?D 1 0)^2 = ?h"
          "norm (entry ?D 0 0)^2 = 1 - ?h" "norm (entry ?D 1 1)^2 = 1 - ?h"
    using coin_norms[OF V] unfolding coin_h_def coin_p_def by linarith+
  have zero: "z = 0 \<longleftrightarrow> norm z ^ 2 = 0" for z :: complex by simp
  show ?thesis by (simp only: Z Let_def zero D) blast
qed

end

section \<open>Phase averaging and the cycle space\<close>

lemma dz_phase_sum:
  fixes u :: "'s \<Rightarrow> 'a \<Rightarrow> complex" and w :: "'a \<Rightarrow> 'v::complex_inner"
  assumes FA: "finite A"
    and orth: "\<And>p q. p \<in> A \<Longrightarrow> q \<in> A \<Longrightarrow>
      (\<Sum>s\<in>D. cnj (u s p) * u s q) = (if q = p then complex_of_real n else 0)"
  shows "(\<Sum>s\<in>D. norm (\<Sum>p\<in>A. u s p *\<^sub>C w p)^2) = n * (\<Sum>p\<in>A. norm (w p)^2)"
proof -
  let ?v = "\<lambda>s p. u s p *\<^sub>C w p"
  let ?V = "\<lambda>s. \<Sum>p\<in>A. ?v s p"
  let ?N = "complex_of_real n"
  have pair: "(\<Sum>s\<in>D. ?v s p \<bullet>\<^sub>C ?v s q) =
      (if q = p then ?N * (w p \<bullet>\<^sub>C w p) else 0)"
    if P: "p \<in> A" and Q: "q \<in> A" for p q
  proof -
    have "(\<Sum>s\<in>D. ?v s p \<bullet>\<^sub>C ?v s q) =
        (\<Sum>s\<in>D. cnj (u s p) * u s q) * (w p \<bullet>\<^sub>C w q)"
      by (simp only: cinner_scaleC_left)
         (simp only: cinner_scaleC_right sum_distrib_right mult.assoc)
    also have "\<dots> = (if q = p then ?N * (w p \<bullet>\<^sub>C w p) else 0)"
      by (simp only: orth[OF P Q]) (auto split: if_splits)
    finally show ?thesis .
  qed
  have "(\<Sum>s\<in>D. ?V s \<bullet>\<^sub>C ?V s) = (\<Sum>s\<in>D. \<Sum>p\<in>A. \<Sum>q\<in>A. ?v s p \<bullet>\<^sub>C ?v s q)"
    by (simp only: cinner_sum_left) (simp only: cinner_sum_right)
  also have "\<dots> = (\<Sum>p\<in>A. \<Sum>s\<in>D. \<Sum>q\<in>A. ?v s p \<bullet>\<^sub>C ?v s q)" by (rule sum.swap)
  also have "\<dots> = (\<Sum>p\<in>A. \<Sum>q\<in>A. \<Sum>s\<in>D. ?v s p \<bullet>\<^sub>C ?v s q)"
    by (rule sum.cong[OF refl], rule sum.swap)
  also have "\<dots> = (\<Sum>p\<in>A. \<Sum>q\<in>A. if q = p then ?N * (w p \<bullet>\<^sub>C w p) else 0)"
    by (rule sum.cong[OF refl], rule sum.cong[OF refl], rule pair) assumption+
  also have "\<dots> = ?N * (\<Sum>p\<in>A. w p \<bullet>\<^sub>C w p)" by (simp add: FA sum_distrib_left)
  finally have E: "(\<Sum>s\<in>D. ?V s \<bullet>\<^sub>C ?V s) = ?N * (\<Sum>p\<in>A. w p \<bullet>\<^sub>C w p)" .
  have "complex_of_real (\<Sum>s\<in>D. norm (?V s)^2) =
        complex_of_real (n * (\<Sum>p\<in>A. norm (w p)^2))"
    by (simp only: of_real_sum of_real_mult of_real_power power2_norm_eq_cinner E)
  then show ?thesis by (simp only: of_real_eq_iff)
qed

definition edge_sign :: "'i set \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> bool) \<Rightarrow> complex" where
  "edge_sign S X s = (\<Prod>i\<in>S. if i \<in> X \<and> s i then -1 else 1)"

lemma edge_sign_count:
  assumes FS: "finite S"
  shows "card (PiE S (\<lambda>_. (UNIV::bool set))) = 2 ^ (card S)"
  by (simp only: card_PiE[OF FS] card_UNIV_bool prod_constant)

lemma edge_sign_orth:
  fixes S X Y :: "'i set"
  assumes FS: "finite S"
  shows "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). cnj (edge_sign S X s) * edge_sign S Y s) =
         (if X \<inter> S = Y \<inter> S then complex_of_real (2 ^ (card S)) else 0)"
proof -
  let ?F = "\<lambda>i b. (if i \<in> X \<and> b then -1 else 1::complex) *
                  (if i \<in> Y \<and> b then -1 else 1)"
  have B: "(UNIV::bool set) = {False,True}" by auto
  have D: "(\<Sum>b\<in>UNIV. ?F i b) = (if (i \<in> X) = (i \<in> Y) then 2 else 0)" for i
    by (cases "i \<in> X"; cases "i \<in> Y"; simp_all add: B)
  have R: "cnj (edge_sign S X s) = edge_sign S X s" for s
    unfolding edge_sign_def cnj_prod by (rule prod.cong[OF refl]) (auto split: if_splits)
  have "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). cnj (edge_sign S X s) * edge_sign S Y s) =
        (\<Sum>s\<in>PiE S (\<lambda>_. UNIV). \<Prod>i\<in>S. ?F i (s i))"
    by (simp only: R) (simp only: edge_sign_def prod.distrib)
  also have "\<dots> = (\<Prod>i\<in>S. \<Sum>b\<in>UNIV. ?F i b)"
    by (rule prod_sum_PiE[where A=S and B="\<lambda>_::'i. (UNIV::bool set)"
          and f="?F", symmetric]) (simp_all add: FS)
  also have "\<dots> = (if X \<inter> S = Y \<inter> S then complex_of_real (2 ^ (card S)) else 0)"
  proof (cases "X \<inter> S = Y \<inter> S")
    case True
    have I: "(i \<in> X) = (i \<in> Y)" if "i \<in> S" for i using True that unfolding Set.set_eq_iff by blast
    have "(\<Prod>i\<in>S. \<Sum>b\<in>UNIV. ?F i b) = (\<Prod>i\<in>S. (2::complex))"
      by (rule prod.cong[OF refl]) (simp only: D, simp add: I)
    then show ?thesis by (simp add: True prod_constant of_real_power)
  next
    case False
    then obtain i where I: "i \<in> S" "(i \<in> X) \<noteq> (i \<in> Y)" unfolding Set.set_eq_iff by blast
    have "(\<Prod>j\<in>S. \<Sum>b\<in>UNIV. ?F j b) = 0"
      by (rule prod_zero, rule FS, rule bexI[where x=i])
         (simp_all only: D, simp_all add: I)
    then show ?thesis by (simp add: False)
  qed
  finally show ?thesis .
qed

theorem random_edge_signs:
  fixes h :: "'a \<Rightarrow> 'i set" and w :: "'a \<Rightarrow> 'v::complex_inner"
  assumes FS: "finite S" and FA: "finite A"
    and sep: "inj_on (\<lambda>p. h p \<inter> S) A"
  shows "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p)^2)
         / 2 ^ (card S) = (\<Sum>p\<in>A. norm (w p)^2)"
proof -
  have "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p)^2)
       = 2 ^ (card S) * (\<Sum>p\<in>A. norm (w p)^2)"
  proof (rule dz_phase_sum[where u="\<lambda>s p. edge_sign S (h p) s" and w=w, OF FA])
    fix p q assume P: "p \<in> A" and Q: "q \<in> A"
    have E: "h p \<inter> S = h q \<inter> S \<longleftrightarrow> q = p"
      using sep P Q unfolding inj_on_def by metis
    show "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). cnj (edge_sign S (h p) s) * edge_sign S (h q) s) =
          (if q = p then complex_of_real (2 ^ (card S)) else 0)"
      by (simp only: edge_sign_orth[OF FS] E)
  qed
  then show ?thesis by simp
qed

text \<open>Within one observation class A, h records the edges of odd multiplicity.
  Z can be the binary cycle space. The signs on S suffice if every nonempty
  cycle meets S. Only the two stated properties of Z are needed.\<close>

lemma cycle_restriction_inj:
  fixes h :: "'a \<Rightarrow> 'i set"
  assumes diff: "\<And>p q. p \<in> A \<Longrightarrow> q \<in> A \<Longrightarrow> symd (h p) (h q) \<in> Z"
    and detect: "\<And>z. z \<in> Z \<Longrightarrow> z \<inter> S = {} \<Longrightarrow> z = {}"
  shows "inj_on (\<lambda>X. X \<inter> S) (h ` A)"
proof (rule inj_onI)
  fix X Y
  assume X: "X \<in> h ` A" and Y: "Y \<in> h ` A" and E: "X \<inter> S = Y \<inter> S"
  obtain p where P: "p \<in> A" "X = h p" using X by blast
  obtain q where Q: "q \<in> A" "Y = h q" using Y by blast
  have "symd X Y \<in> Z" by (simp only: P(2) Q(2) diff[OF P(1) Q(1)])
  moreover have "symd X Y \<inter> S = {}" using E unfolding symd_def Set.set_eq_iff by blast
  ultimately have "symd X Y = {}" by (rule detect)
  then show "X = Y" unfolding symd_def by blast
qed

theorem cycle_sign_average:
  fixes h :: "'a \<Rightarrow> 'i set" and w :: "'a \<Rightarrow> 'v::complex_inner"
  assumes FS: "finite S" and FA: "finite A"
    and diff: "\<And>p q. p \<in> A \<Longrightarrow> q \<in> A \<Longrightarrow> symd (h p) (h q) \<in> Z"
    and detect: "\<And>z. z \<in> Z \<Longrightarrow> z \<inter> S = {} \<Longrightarrow> z = {}"
    and unique: "inj_on h A"
  shows "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p)^2)
         / 2 ^ (card S) = (\<Sum>p\<in>A. norm (w p)^2)"
proof -
  have I: "inj_on (\<lambda>X. X \<inter> S) (h ` A)"
    by (rule cycle_restriction_inj[where Z=Z]) (rule diff, assumption, assumption,
        rule detect, assumption, assumption)
  have J: "inj_on (\<lambda>p. h p \<inter> S) A"
    by (rule inj_onI, rule inj_onD[OF unique], rule inj_onD[OF I]) auto
  show ?thesis by (rule random_edge_signs[where h=h and w=w, OF FS FA J])
qed

theorem cycle_sign_blocks:
  fixes h :: "'a \<Rightarrow> 'i set" and w :: "'a \<Rightarrow> 'v::complex_inner"
  assumes FS: "finite S" and FA: "finite A"
    and diff: "\<And>p q. p \<in> A \<Longrightarrow> q \<in> A \<Longrightarrow> symd (h p) (h q) \<in> Z"
    and detect: "\<And>z. z \<in> Z \<Longrightarrow> z \<inter> S = {} \<Longrightarrow> z = {}"
  shows "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p)^2)
         / 2 ^ (card S) = (\<Sum>X\<in>h ` A. norm (\<Sum>p\<in>{p\<in>A. h p = X}. w p)^2)"
proof -
  let ?W = "\<lambda>X. \<Sum>p\<in>{p\<in>A. h p = X}. w p"
  have I: "inj_on (\<lambda>X. X \<inter> S) (h ` A)"
    by (rule cycle_restriction_inj[where Z=Z]) (rule diff, assumption, assumption,
        rule detect, assumption, assumption)
  have G: "(\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p) =
           (\<Sum>X\<in>h ` A. edge_sign S X s *\<^sub>C ?W X)" for s
    apply (subst sum.image_gen[where g=h, OF FA])
    apply (rule sum.cong[OF refl])
    apply (subst scaleC_sum_right)
    by (rule sum.cong[OF refl]) auto
  show ?thesis unfolding G
    by (rule random_edge_signs[where h="\<lambda>X. X" and w="?W" and S=S and A="h ` A"])
       (rule FS, rule finite_imageI[OF FA], rule I)
qed

corollary edge_sign_blocks:
  fixes h :: "'a \<Rightarrow> 'i set" and w :: "'a \<Rightarrow> 'v::complex_inner"
  assumes FS: "finite S" and FA: "finite A"
  shows "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p)^2)
         / 2 ^ (card S) =
         (\<Sum>X\<in>(\<lambda>p. h p \<inter> S) ` A. norm (\<Sum>p\<in>{p\<in>A. h p \<inter> S = X}. w p)^2)"
proof -
  let ?g = "\<lambda>p. h p \<inter> S"
  have R: "edge_sign S (X \<inter> S) s = edge_sign S X s" for X s
    unfolding edge_sign_def by (rule prod.cong[OF refl]) simp
  have "(\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (?g p) s *\<^sub>C w p)^2)
       / 2 ^ (card S) = (\<Sum>X\<in>?g ` A. norm (\<Sum>p\<in>{p\<in>A. ?g p = X}. w p)^2)"
    by (rule cycle_sign_blocks[where h="?g" and w=w and Z="Pow S", OF FS FA])
       (auto simp: symd_def)
  then show ?thesis by (simp only: R)
qed

subsection \<open>When averaging works for every amplitude\<close>

lemma edge_sign_collision:
  fixes h :: "'a \<Rightarrow> 'i set"
  assumes FA: "finite A" and P: "p \<in> A" and Q: "q \<in> A"
    and ne: "p \<noteq> q" and eq: "h p \<inter> S = h q \<inter> S"
  shows "\<exists>w::'a \<Rightarrow> complex.
    (\<forall>s. (\<Sum>r\<in>A. edge_sign S (h r) s *\<^sub>C w r) = 0) \<and>
    (\<Sum>r\<in>A. norm (w r)^2) = 2"
proof -
  let ?w = "\<lambda>r. if r = p then (1::complex) else if r = q then -1 else 0"
  have rev: "q \<noteq> p" using ne by metis
  have same: "edge_sign S (h p) s = edge_sign S (h q) s" for s
  proof -
    have I: "(i \<in> h p) = (i \<in> h q)" if "i \<in> S" for i
      using eq that unfolding Set.set_eq_iff by blast
    show ?thesis unfolding edge_sign_def by (rule prod.cong[OF refl]) (simp add: I)
  qed
  have cancel: "(\<Sum>r\<in>A. edge_sign S (h r) s *\<^sub>C ?w r) = 0" for s
  proof -
    have "(\<Sum>r\<in>A. edge_sign S (h r) s *\<^sub>C ?w r) =
          (\<Sum>r\<in>{p,q}. edge_sign S (h r) s *\<^sub>C ?w r)"
      by (rule sum.mono_neutral_right[OF FA]) (auto simp: P Q)
    also have "\<dots> = 0" by (simp add: ne rev same complex_scaleC_def)
    finally show ?thesis .
  qed
  have mass: "(\<Sum>r\<in>A. norm (?w r)^2) = 2"
  proof -
    have "(\<Sum>r\<in>A. norm (?w r)^2) = (\<Sum>r\<in>{p,q}. norm (?w r)^2)"
      by (rule sum.mono_neutral_right[OF FA]) (auto simp: P Q)
    also have "\<dots> = 2" by (simp add: ne rev)
    finally show ?thesis .
  qed
  show ?thesis by (rule exI[of _ "?w"], rule conjI, rule allI, rule cancel, rule mass)
qed

theorem random_edge_signs_iff:
  fixes h :: "'a \<Rightarrow> 'i set"
  assumes FS: "finite S" and FA: "finite A"
  shows "(\<forall>w::'a \<Rightarrow> complex.
      (\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p)^2)
      / 2 ^ (card S) = (\<Sum>p\<in>A. norm (w p)^2)) \<longleftrightarrow> inj_on (\<lambda>p. h p \<inter> S) A"
proof
  assume E: "\<forall>w::'a \<Rightarrow> complex.
      (\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p)^2)
      / 2 ^ (card S) = (\<Sum>p\<in>A. norm (w p)^2)"
  show "inj_on (\<lambda>p. h p \<inter> S) A"
  proof (rule inj_onI)
    fix p q assume P: "p \<in> A" and Q: "q \<in> A" and eq: "h p \<inter> S = h q \<inter> S"
    show "p = q"
    proof (rule ccontr)
      assume ne: "p \<noteq> q"
      obtain w :: "'a \<Rightarrow> complex" where
        Z: "\<forall>s. (\<Sum>r\<in>A. edge_sign S (h r) s *\<^sub>C w r) = 0"
        and N: "(\<Sum>r\<in>A. norm (w r)^2) = 2"
        using edge_sign_collision[where h=h and S=S, OF FA P Q ne eq] by blast
      from spec[OF E, of w] show False by (simp only: spec[OF Z] N) simp
    qed
  qed
next
  assume I: "inj_on (\<lambda>p. h p \<inter> S) A"
  show "\<forall>w::'a \<Rightarrow> complex.
      (\<Sum>s\<in>PiE S (\<lambda>_. UNIV). norm (\<Sum>p\<in>A. edge_sign S (h p) s *\<^sub>C w p)^2)
      / 2 ^ (card S) = (\<Sum>p\<in>A. norm (w p)^2)"
    by (rule allI, rule random_edge_signs[where h=h and S=S, OF FS FA I])
qed

lemma signed_edge_bound:
  assumes FS: "finite S" and I: "inj_on (\<lambda>p. h p \<inter> S) A"
  shows "card A \<le> 2 ^ (card S)"
proof -
  have "card A \<le> card (Pow S)"
    by (rule card_inj_on_le[OF I]) (auto simp: FS)
  then show ?thesis by (simp only: card_Pow[OF FS])
qed

text \<open>For edge-disjoint routes, at most one route may miss the signed edges.
  This applies in particular to the three branches of a theta graph.\<close>

lemma disjoint_routes_iff:
  assumes disj: "\<And>p q. p \<in> A \<Longrightarrow> q \<in> A \<Longrightarrow> p \<noteq> q \<Longrightarrow> h p \<inter> h q = {}"
  shows "inj_on (\<lambda>p. h p \<inter> S) A \<longleftrightarrow>
    (\<forall>p\<in>A. \<forall>q\<in>A. h p \<inter> S = {} \<longrightarrow> h q \<inter> S = {} \<longrightarrow> p = q)"
proof
  assume I: "inj_on (\<lambda>p. h p \<inter> S) A"
  show "\<forall>p\<in>A. \<forall>q\<in>A. h p \<inter> S = {} \<longrightarrow> h q \<inter> S = {} \<longrightarrow> p = q"
    using I unfolding inj_on_def Ball_def by metis
next
  assume H: "\<forall>p\<in>A. \<forall>q\<in>A. h p \<inter> S = {} \<longrightarrow> h q \<inter> S = {} \<longrightarrow> p = q"
  show "inj_on (\<lambda>p. h p \<inter> S) A"
  proof (rule inj_onI)
    fix p q assume P: "p \<in> A" and Q: "q \<in> A" and E: "h p \<inter> S = h q \<inter> S"
    show "p = q"
    proof (rule ccontr)
      assume N: "p \<noteq> q"
      have "h p \<inter> S = {}" using disj[OF P Q N] E unfolding Set.set_eq_iff by blast
      then show False using H P Q E N unfolding Ball_def by metis
    qed
  qed
qed

section \<open>Sequential updates and odd rings\<close>

definition dz_gate :: "('i \<Rightarrow> 'i) \<Rightarrow> 'i \<Rightarrow> ('i \<Rightarrow> 'm::ab_group_add) \<Rightarrow> ('i \<Rightarrow> 'm)" where
  "dz_gate n i x = x(i := x i + x (n i))"

definition dz_undo :: "('i \<Rightarrow> 'i) \<Rightarrow> 'i \<Rightarrow> ('i \<Rightarrow> 'm::ab_group_add) \<Rightarrow> ('i \<Rightarrow> 'm)" where
  "dz_undo n i x = x(i := x i - x (n i))"

lemma dz_gate_inverse:
  assumes "n i \<noteq> i"
  shows "dz_undo n i (dz_gate n i x) = x"
        "dz_gate n i (dz_undo n i x) = x"
  by (simp_all add: dz_gate_def dz_undo_def assms)

lemma dz_schedule_inverse:
  assumes N: "\<And>i. n i \<noteq> i"
  shows "foldr (dz_undo n) xs (fold (dz_gate n) xs x) = x"
        "fold (dz_gate n) xs (foldr (dz_undo n) xs x) = x"
proof -
  show "foldr (dz_undo n) xs (fold (dz_gate n) xs x) = x"
    by (induction xs arbitrary: x) (simp_all add: dz_gate_inverse(1)[where n=n, OF N])
  show "fold (dz_gate n) xs (foldr (dz_undo n) xs x) = x"
    by (induction xs arbitrary: x) (simp_all add: dz_gate_inverse(2)[where n=n, OF N])
qed

theorem dz_schedule_bij:
  fixes n :: "'i \<Rightarrow> 'i"
  assumes N: "\<And>i. n i \<noteq> i"
  shows "bij (fold (dz_gate n) xs :: ('i \<Rightarrow> 'm::ab_group_add) \<Rightarrow> ('i \<Rightarrow> 'm))"
  by (rule bij_betw_byWitness[where f'="foldr (dz_undo n) xs"])
     (auto simp: dz_schedule_inverse[where n=n, OF N])

text \<open>Apply the even sites in increasing order and then the odd sites.
  In particular site zero is updated before the last even site, which
  can now read the updated value at zero.\<close>

definition seam_order :: "'k::finite bit1 list" where
  "seam_order = sorted_list_of_set {i. even (Rep_bit1 i) \<and> i \<noteq> -1} @
    ((-1) # sorted_list_of_set {i. odd (Rep_bit1 i)})"

lemma seam_order_ok:
  "distinct (seam_order :: 'k::finite bit1 list)"
  "set (seam_order :: 'k::finite bit1 list) = UNIV"
  by (auto simp: seam_order_def odd_last_even distinct_sorted_list_of_set
        set_sorted_list_of_set)

definition seam_nb :: "('k::finite bit1 \<Rightarrow> bit) \<Rightarrow> 'k bit1 \<Rightarrow> 'k bit1" where
  "seam_nb e i = i + (if e i = 1 then 1 else -1)"

lemma seam_nb_ne: "seam_nb e i \<noteq> i"
  by (cases "e i = 1") (simp_all add: seam_nb_def)

definition seam_shift :: "('k::finite bit1 \<Rightarrow> 'm::ab_group_add) \<Rightarrow>
    ('k bit1 \<Rightarrow> bit) \<Rightarrow> ('k bit1 \<Rightarrow> 'm)" where
  "seam_shift x e = fold (dz_gate (seam_nb e)) seam_order x"

definition seam_unshift :: "('k::finite bit1 \<Rightarrow> 'm::ab_group_add) \<Rightarrow>
    ('k bit1 \<Rightarrow> bit) \<Rightarrow> ('k bit1 \<Rightarrow> 'm)" where
  "seam_unshift x e = foldr (dz_undo (seam_nb e)) seam_order x"

lemma seam_inverse:
  "seam_unshift (seam_shift x e) e = x"
  "seam_shift (seam_unshift x e) e = x"
  unfolding seam_shift_def seam_unshift_def
  by (simp_all only: dz_schedule_inverse[where n="seam_nb e", OF seam_nb_ne])

theorem odd_seam_bij:
  fixes e :: "'k::finite bit1 \<Rightarrow> bit"
  shows "bij (\<lambda>x::'k bit1 \<Rightarrow> 'm::ab_group_add. seam_shift x e)"
  unfolding seam_shift_def by (rule dz_schedule_bij, rule seam_nb_ne)

theorem unitary_odd_seam:
  shows "unitary (classical_operator (Some \<circ>
    (\<lambda>(x,e,S). (seam_shift x e,e,S) :: ('k::finite bit1 \<Rightarrow> 'm::ab_group_add) \<times>
       ('k bit1 \<Rightarrow> bit) \<times> 's)))"
  by (rule unitary_classical_operator,
      rule bij_betw_byWitness[where f'="\<lambda>(x,e,S). (seam_unshift x e,e,S)"])
     (auto simp: seam_inverse)

end
