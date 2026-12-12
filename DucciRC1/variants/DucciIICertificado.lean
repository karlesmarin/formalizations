module
public import Formalizations.Dynamics.Ducci.DucciFormalPapers
public import Formalizations.Dynamics.Ducci.DucciIITransfer
public import Formalizations.Dynamics.Ducci.DucciIISix

#check DucciRamified.ramification

#check DucciRadical.realized

#check DucciRadical.effective_order
#check DucciRadical.closure_class

#check DucciReturn.odd
#check DucciReturn.even

#check DucciSixStable.power_two
#check DucciSixStable.power_three
#check DucciSixStable.time_iff

#check DucciSixFirst.first
#check DucciSixFirst.admissible
#check DucciSixFirst.trivial_modulus

#check DucciFullOrder.card
#check DucciPureThree.order
#check DucciPureThree.classes
#check DucciPureThree.card
#check DucciSixSize.card
#check DucciSixSize.order

#check DucciPrimeReturn.phase

#check DucciIIGeneral.density

#check DucciIISmall.small_density

#check DucciIISix.six_density

#check DucciAnnihilator.period
#check DucciAnnihilator.shifts
#check DucciAnnihilator.unit
#check DucciAnnihilator.zero_period

#check DucciIntegralDiagonal.joint_count

#check DucciPrimeReturn.ratios

#check DucciIntegralDiagonal.spectrum

#print axioms DucciRamification.derivative_pow_eq_zero_of_char_dvd
#print axioms DucciWeight.derivative
#print axioms DucciWeight.divides
#print axioms DucciStride.scale
#print axioms DucciStride.descend
#print axioms DucciPrimeDescent.ramification
#print axioms DucciRamified.frobenius
#print axioms DucciRamified.ramification
#print axioms DucciShiftCriteria.fixed_nsmul_image
#print axioms DucciAddLift.identity
#print axioms DucciReduce.down
#print axioms DucciReduce.cycle_multiple
#print axioms DucciLocalLift.trivial_lift
#print axioms DucciLocalLift.scale
#print axioms DucciLocalLift.lift
#print axioms DucciRadPrep.ram
#print axioms DucciRadPrep.primary
#print axioms DucciCRT.exists_exponent
#print axioms DucciRecombine.combine
#print axioms DucciRadical.lift_rel
#print axioms DucciRadical.realized
#print axioms DucciRadical.effective_order
#print axioms DucciRadical.closure_class
#print axioms DucciFirstReturn.subgroup_first_return
#print axioms DucciFirstReturn.subgroup_first_return_isLeast
#print axioms DucciFirstReturn.even_return_factorization
#print axioms DucciFirstReturn.even_return_of_phase
#print axioms DucciFirstReturn.even_return_iff_phase
#print axioms DucciFirstReturn.reversal_return_constraint
#print axioms DucciFirstReturn.reversal_return_modEq
#print axioms DucciReversal.commute
#print axioms DucciReversal.constraint
#print axioms DucciOddOrder.first
#print axioms DucciEvenOrder.order_dvd_return
#print axioms DucciEvenOrder.first
#print axioms DucciReturn.rel_iff
#print axioms DucciReturn.odd
#print axioms DucciReturn.even
#print axioms DucciWPowers.twoCoeffs_exact
#print axioms DucciWPowers.threeCoeff_exact
#print axioms DucciWPowers.two_power
#print axioms DucciWPowers.three_power
#print axioms DucciSixStable.even_sum
#print axioms DucciSixStable.third
#print axioms DucciSixStable.power_two
#print axioms DucciSixStable.power_three
#print axioms DucciSixStable.time_iff
#print axioms DucciSixWitness.A_mem
#print axioms DucciSixWitness.B_mem
#print axioms DucciSixWitness.stable_two
#print axioms DucciThreeValuation.coeff
#print axioms DucciSigns.second
#print axioms DucciSigns.second_mod
#print axioms DucciSigns.coeff
#print axioms DucciSigns.odd
#print axioms DucciSixLocal.bin
#print axioms DucciSixLocal.tern
#print axioms DucciSixCRT.rel_mul
#print axioms DucciSixCRT.rel
#print axioms DucciSixCRT.sign
#print axioms DucciSixParity.parity
#print axioms DucciSignedOrder.period_pos
#print axioms DucciSignedOrder.period_dvd_iff
#print axioms DucciSignedOrder.period_isLeast
#print axioms DucciSignedOrder.period_one
#print axioms DucciSixCriterion.two
#print axioms DucciSixCriterion.three
#print axioms DucciSixCriterion.four
#print axioms DucciSixCoprime.sufficient
#print axioms DucciSixFirst.first
#print axioms DucciSixFirst.admissible
#print axioms DucciSixFirst.trivial_modulus
#print axioms DucciActions.card
#print axioms DucciFullOrder.card
#print axioms DucciPureThree.order
#print axioms DucciPureThree.classes
#print axioms DucciPureThree.card
#print axioms DucciSixSize.card
#print axioms DucciSixSize.order
#print axioms DucciShiftCriteria.commonPhase
#print axioms DucciShiftCriteria.normalizedCommonPhase
#print axioms DucciPrimeOrder.image_mem
#print axioms DucciPrimeOrder.full_coprime
#print axioms DucciPrimeOrder.full
#print axioms DucciPhase.phase
#print axioms DucciFourier.inject
#print axioms DucciFourier.rel
#print axioms DucciPrimeReturn.phase
#print axioms DucciDensity.limit_eventually
#print axioms DucciDensity.limit
#print axioms DucciPrimeDensity.truncation
#print axioms DucciPrimeDensity.all
#print axioms DucciPrimeDensity.Has.congr
#print axioms DucciPrimeDensity.Has.diff
#print axioms DucciTail.vanishes
#print axioms DucciTail.density
#print axioms DucciProjected.test
#print axioms DucciFrob.iterate
#print axioms DucciFrob.multiplier
#print axioms DucciFrob.ratio
#print axioms DucciFrobTest.criterion
#print axioms DucciTailCount.prime_power
#print axioms DucciTailCover.classes
#print axioms DucciTailCover.density
#print axioms DucciTailCover.local_bound
#print axioms DucciLengthThree.card
#print axioms DucciFour.enough
#print axioms DucciFour.necessary
#print axioms DucciFour.card
#print axioms DucciSmallDensity.three
#print axioms DucciSmallDensity.four
#print axioms DucciShiftCriteria.lengthSixWeights
#print axioms DucciSixDensity.A2_eq
#print axioms DucciSixDensity.sum_A2
#print axioms DucciSixDensity.sum_A3
#print axioms DucciSixDensity.series
#print axioms DucciJointDensity.cases_size
#print axioms DucciJointDensity.joint
#print axioms DucciSixThird.criterion
#print axioms DucciSixThird.prime
#print axioms DucciSixValuation.twice
#print axioms DucciSixValuation.criterion
#print axioms DucciSixDistribution.events
#print axioms DucciSixDistribution.distribution
#print axioms DucciAnnihilator.relation
#print axioms DucciAnnihilator.period
#print axioms DucciAnnihilator.shifts
#print axioms DucciAnnihilator.unit
#print axioms DucciAnnihilator.zero_period
#print axioms DucciJointCount.joint_constraint_card
#print axioms DucciJointTheorem.joint
#print axioms DucciSmithKernel.diagonal_kernel_card
#print axioms DucciSmithTransport.kernel_card_eq
#print axioms DucciSmithTransport.smith_kernel_card
#print axioms DucciTupleSmith.tuple_count
#print axioms DucciTupleSmith.integer_shift_count
#print axioms DucciTupleSmith.periodic_return
#print axioms DucciSplitBasis.exists_basis
#print axioms DucciAlignBasis.align
#print axioms DucciChangeBasis.diagonalize
#print axioms DucciIntegralDiagonal.exists_diagonal
#print axioms DucciIntegralDiagonal.joint_count
#print axioms DucciRatioOrder.first
#print axioms DucciRatios.one_add_ne_zero
#print axioms DucciRatios.T_pos
#print axioms DucciRatios.phase_iff
#print axioms DucciPrimeReturn.ratios
#print axioms DucciTransient.eventual_periodic_iterate
#print axioms DucciTransientComplete.decomposition_iterate
#print axioms DucciTransientComplete.joint_spectrum_count
#print axioms DucciTransientComplete.ducci_joint_spectrum
#print axioms DucciFitting.split
#print axioms DucciFitting.conjugacy
#print axioms DucciFitting.nilpotent
#print axioms DucciFitting.bijective
#print axioms DucciFitting.spectrum
#print axioms DucciIntrinsic.iterate_mem_cycleSubgroup_iff
#print axioms DucciIntrinsic.fst_eq_zero_iff
#print axioms DucciIntrinsic.a_iterate_eq_zero_iff
#print axioms DucciIntrinsic.len_eq_iff
#print axioms DucciIntrinsic.p_iterate_val
#print axioms DucciIntrinsic.minimalPeriod_p
#print axioms DucciIntrinsic.per_eq_iff
#print axioms DucciIntrinsic.spectrum
#print axioms DucciKernelDiff.Q_zero
#print axioms DucciKernelDiff.Q_succ
#print axioms DucciTupleSmith.kernel_count
#print axioms DucciMoebius.divisor_sum
#print axioms DucciMoebius.exact_period
#print axioms DucciMoebius.smith_moebius
#print axioms DucciMoebius.transient
#print axioms DucciMoebius.transient_moebius
#print axioms DucciIntegralDiagonal.kernel_card
#print axioms DucciIntegralDiagonal.spectrum
#print axioms DucciIIGeneral.density
#print axioms DucciIISmall.small_density
#print axioms DucciIISix.six_density
#print axioms DucciIIGeneral.finite_cut
#print axioms DucciIIGeneral.ap
#print axioms DucciIIIChebotarev.chebotarev_of_tauceti
#print axioms DucciIIIChebotarev.splitting_of_tauceti
#print axioms DucciIIIChebotarev.five_unconditional
#print axioms DucciIIIChebotarev.eight_unconditional
