module
public import Formalizations.Dynamics.Ducci.DucciIICertificado
public import Formalizations.Dynamics.Ducci.DucciConnections

#check DucciCycleCount.Points
#check DucciCycleCount.Cycles
#check DucciCycleCount.orbit
#check DucciCycleCount.number
#check DucciCycleCount.fiber
#check DucciCycleCount.points
#check DucciCycleCount.period
#check DucciCycleCount.invariant
#check DucciCycleCount.smith_cycles

#check DucciTorus.Torus
#check DucciTorus.toAddCircle_iff
#check DucciTorus.embed
#check DucciTorus.embed_injective
#check DucciTorus.embed_iff
#check DucciTorus.embed_map
#check DucciTorus.embed_shift
#check DucciTorus.embed_iterate_map
#check DucciTorus.embed_iterate_shift
#check DucciTorus.embed_shiftZPow
#check DucciTorus.ontoTorsion
#check DucciTorus.circleEquiv
#check DucciTorus.torsionEquiv
#check DucciTorus.torsionEquiv_apply
#check DucciTorus.embed_period
#check DucciTorus.joint_count
#check DucciTorus.integer_shift_count
#check DucciTorus.fixed_count
#check DucciTorus.smith_moebius
#check DucciTorus.exact_period
#check DucciTorus.action
#check DucciTorus.action_apply
#check DucciTorus.action_mul
#check DucciTorus.action_sub
#check DucciTorus.action_one
#check DucciTorus.action_diagonal
#check DucciTorus.action_H
#check DucciTorus.action_D
#check DucciTorus.action_pow
#check DucciTorus.fixedGroup
#check DucciTorus.mem_fixedGroup
#check DucciTorus.actionUnit
#check DucciTorus.kernelTransport
#check DucciTorus.diagonalEquiv
#check DucciTorus.zeroFactor
#check DucciTorus.cyclicFactor
#check DucciTorus.splitFactors
#check DucciTorus.kernelEquiv
#check DucciTorus.Factors
#check DucciTorus.kernelFactors
#check DucciTorus.fixedFactors
#check DucciTorus.circle_infinite
#check DucciTorus.kernel_card
#check DucciTorus.finite_kernel_iff
#check DucciTorus.fixed_finite_iff
#check DucciTorus.fixed_infinite_iff
#check DucciTorus.fixed_card
#check DucciTorus.embed_action
#check DucciTorus.kernelEmbedding
#check DucciTorus.kernelTorsionEquiv
#check DucciTorus.kernel_torsion_card
#check DucciTorus.fixed_torsion_card
#check DucciTorus.project
#check DucciTorus.lattice
#check DucciTorus.project_surjective
#check DucciTorus.project_kernel
#check DucciTorus.realQuotientEquiv
#check DucciTorus.realQuotientEquiv_mk
#check DucciTorus.project_action
#check DucciTorus.continuous_action
#check DucciTorus.project_embed

#check DucciLFSR.Poly
#check DucciLFSR.Tuple
#check DucciLFSR.k
#check DucciLFSR.Q
#check DucciLFSR.feedback
#check DucciLFSR.ambient
#check DucciLFSR.shift_monic
#check DucciLFSR.shift_factor
#check DucciLFSR.Q_eval
#check DucciLFSR.factor
#check DucciLFSR.feedback_zero
#check DucciLFSR.Q_monic
#check DucciLFSR.feedback_monic
#check DucciLFSR.ambient_monic
#check DucciLFSR.ambient_degree
#check DucciLFSR.ambient_ne
#check DucciLFSR.D
#check DucciLFSR.raw
#check DucciLFSR.raw_apply
#check DucciLFSR.D_sub_one
#check DucciLFSR.raw_X
#check DucciLFSR.raw_pow
#check DucciLFSR.raw_surjective
#check DucciLFSR.raw_ambient
#check DucciLFSR.full
#check DucciLFSR.full_mk
#check DucciLFSR.full_bijective
#check DucciLFSR.raw_eq
#check DucciLFSR.feedback_coprime
#check DucciLFSR.feedback_dvd
#check DucciLFSR.cycle_iff
#check DucciLFSR.Register
#check DucciLFSR.step
#check DucciLFSR.decode
#check DucciLFSR.decode_mk
#check DucciLFSR.injective
#check DucciLFSR.image
#check DucciLFSR.transition
#check DucciLFSR.equiv
#check DucciLFSR.conjugacy
#check DucciLFSR.iterate
#check DucciLFSR.fixed_iff
#check DucciLFSR.period
#check DucciLFSR.exact_count
#check DucciLFSR.mul_powers
#check DucciLFSR.rotate
#check DucciLFSR.joint_iff
#check DucciLFSR.joint_count
#check DucciLFSR.fixed_count
#check DucciLFSR.smith
#check DucciLFSR.nil_length
#check DucciLFSR.register_card
#check DucciLFSR.feedback_unique
#check DucciLFSR.six_two
#check DucciLFSR.basis
#check DucciLFSR.basis_apply
#check DucciLFSR.step_next
#check DucciLFSR.step_last
#check DucciLFSR.root_period
#check DucciLFSR.root_unit
#check DucciLFSR.step_bijective
#check DucciLFSR.toRegister
#check DucciLFSR.ofRegister
#check DucciLFSR.changeVariable
#check DucciLFSR.variable_identity
#check DucciLFSR.cycles
#check DucciLFSR.smith_moebius

#check DucciBinarySix.F
#check DucciBinarySix.Word
#check DucciBinarySix.Tuple
#check DucciBinarySix.K
#check DucciBinarySix.reg
#check DucciBinarySix.read
#check DucciBinarySix.pack
#check DucciBinarySix.write
#check DucciBinarySix.read_write
#check DucciBinarySix.write_next
#check DucciBinarySix.sixth
#check DucciBinarySix.after_two
#check DucciBinarySix.fifth
#check DucciBinarySix.countFixed
#check DucciBinarySix.counts
#check DucciBinarySix.companion
#check DucciBinarySix.bits
#check DucciBinarySix.inverseBits
#check DucciBinarySix.to_bits
#check DucciBinarySix.from_bits
#check DucciBinarySix.same
#check DucciBinarySix.code
#check DucciBinarySix.arrows
#check DucciBinarySix.figure
#check DucciBinarySix.labels
#check DucciBinarySix.decode
#check DucciBinarySix.transfer
#check DucciBinarySix.least
#check DucciBinarySix.least_correct
#check DucciBinarySix.countExact
#check DucciBinarySix.exacts
#check DucciBinarySix.exact_eq
#check DucciBinarySix.cycles
#check DucciBinarySix.poly
#check DucciBinarySix.coefficients
#check DucciBinarySix.coefficients_step
#check DucciBinarySix.coefficients_injective
#check DucciBinarySix.polynomialModel
#check DucciBinarySix.register_cycles
#check DucciBinarySix.zeta
#check DucciBinarySix.labelModel
#check DucciBinarySix.finite_smith
#check DucciBinarySix.covers

#check DucciConnections.Grid
#check DucciConnections.step
#check DucciConnections.conjugacy
#check DucciConnections.ambient_period
#check DucciConnections.toral_cycles
#check DucciConnections.common
#check DucciConnections.register
#check DucciConnections.six

#print axioms DucciCycleCount.Points
#print axioms DucciCycleCount.Cycles
#print axioms DucciCycleCount.orbit
#print axioms DucciCycleCount.number
#print axioms DucciCycleCount.fiber
#print axioms DucciCycleCount.points
#print axioms DucciCycleCount.period
#print axioms DucciCycleCount.invariant
#print axioms DucciCycleCount.smith_cycles

#print axioms DucciTorus.Torus
#print axioms DucciTorus.toAddCircle_iff
#print axioms DucciTorus.embed
#print axioms DucciTorus.embed_injective
#print axioms DucciTorus.embed_iff
#print axioms DucciTorus.embed_map
#print axioms DucciTorus.embed_shift
#print axioms DucciTorus.embed_iterate_map
#print axioms DucciTorus.embed_iterate_shift
#print axioms DucciTorus.embed_shiftZPow
#print axioms DucciTorus.ontoTorsion
#print axioms DucciTorus.circleEquiv
#print axioms DucciTorus.torsionEquiv
#print axioms DucciTorus.torsionEquiv_apply
#print axioms DucciTorus.embed_period
#print axioms DucciTorus.joint_count
#print axioms DucciTorus.integer_shift_count
#print axioms DucciTorus.fixed_count
#print axioms DucciTorus.smith_moebius
#print axioms DucciTorus.exact_period
#print axioms DucciTorus.action
#print axioms DucciTorus.action_apply
#print axioms DucciTorus.action_mul
#print axioms DucciTorus.action_sub
#print axioms DucciTorus.action_one
#print axioms DucciTorus.action_diagonal
#print axioms DucciTorus.action_H
#print axioms DucciTorus.action_D
#print axioms DucciTorus.action_pow
#print axioms DucciTorus.fixedGroup
#print axioms DucciTorus.mem_fixedGroup
#print axioms DucciTorus.actionUnit
#print axioms DucciTorus.kernelTransport
#print axioms DucciTorus.diagonalEquiv
#print axioms DucciTorus.zeroFactor
#print axioms DucciTorus.cyclicFactor
#print axioms DucciTorus.splitFactors
#print axioms DucciTorus.kernelEquiv
#print axioms DucciTorus.Factors
#print axioms DucciTorus.kernelFactors
#print axioms DucciTorus.fixedFactors
#print axioms DucciTorus.circle_infinite
#print axioms DucciTorus.kernel_card
#print axioms DucciTorus.finite_kernel_iff
#print axioms DucciTorus.fixed_finite_iff
#print axioms DucciTorus.fixed_infinite_iff
#print axioms DucciTorus.fixed_card
#print axioms DucciTorus.embed_action
#print axioms DucciTorus.kernelEmbedding
#print axioms DucciTorus.kernelTorsionEquiv
#print axioms DucciTorus.kernel_torsion_card
#print axioms DucciTorus.fixed_torsion_card
#print axioms DucciTorus.project
#print axioms DucciTorus.lattice
#print axioms DucciTorus.project_surjective
#print axioms DucciTorus.project_kernel
#print axioms DucciTorus.realQuotientEquiv
#print axioms DucciTorus.realQuotientEquiv_mk
#print axioms DucciTorus.project_action
#print axioms DucciTorus.continuous_action
#print axioms DucciTorus.project_embed

#print axioms DucciLFSR.Poly
#print axioms DucciLFSR.Tuple
#print axioms DucciLFSR.k
#print axioms DucciLFSR.Q
#print axioms DucciLFSR.feedback
#print axioms DucciLFSR.ambient
#print axioms DucciLFSR.shift_monic
#print axioms DucciLFSR.shift_factor
#print axioms DucciLFSR.Q_eval
#print axioms DucciLFSR.factor
#print axioms DucciLFSR.feedback_zero
#print axioms DucciLFSR.Q_monic
#print axioms DucciLFSR.feedback_monic
#print axioms DucciLFSR.ambient_monic
#print axioms DucciLFSR.ambient_degree
#print axioms DucciLFSR.ambient_ne
#print axioms DucciLFSR.D
#print axioms DucciLFSR.raw
#print axioms DucciLFSR.raw_apply
#print axioms DucciLFSR.D_sub_one
#print axioms DucciLFSR.raw_X
#print axioms DucciLFSR.raw_pow
#print axioms DucciLFSR.raw_surjective
#print axioms DucciLFSR.raw_ambient
#print axioms DucciLFSR.full
#print axioms DucciLFSR.full_mk
#print axioms DucciLFSR.full_bijective
#print axioms DucciLFSR.raw_eq
#print axioms DucciLFSR.feedback_coprime
#print axioms DucciLFSR.feedback_dvd
#print axioms DucciLFSR.cycle_iff
#print axioms DucciLFSR.Register
#print axioms DucciLFSR.step
#print axioms DucciLFSR.decode
#print axioms DucciLFSR.decode_mk
#print axioms DucciLFSR.injective
#print axioms DucciLFSR.image
#print axioms DucciLFSR.transition
#print axioms DucciLFSR.equiv
#print axioms DucciLFSR.conjugacy
#print axioms DucciLFSR.iterate
#print axioms DucciLFSR.fixed_iff
#print axioms DucciLFSR.period
#print axioms DucciLFSR.exact_count
#print axioms DucciLFSR.mul_powers
#print axioms DucciLFSR.rotate
#print axioms DucciLFSR.joint_iff
#print axioms DucciLFSR.joint_count
#print axioms DucciLFSR.fixed_count
#print axioms DucciLFSR.smith
#print axioms DucciLFSR.nil_length
#print axioms DucciLFSR.register_card
#print axioms DucciLFSR.feedback_unique
#print axioms DucciLFSR.six_two
#print axioms DucciLFSR.basis
#print axioms DucciLFSR.basis_apply
#print axioms DucciLFSR.step_next
#print axioms DucciLFSR.step_last
#print axioms DucciLFSR.root_period
#print axioms DucciLFSR.root_unit
#print axioms DucciLFSR.step_bijective
#print axioms DucciLFSR.toRegister
#print axioms DucciLFSR.ofRegister
#print axioms DucciLFSR.changeVariable
#print axioms DucciLFSR.variable_identity
#print axioms DucciLFSR.cycles
#print axioms DucciLFSR.smith_moebius

#print axioms DucciBinarySix.F
#print axioms DucciBinarySix.Word
#print axioms DucciBinarySix.Tuple
#print axioms DucciBinarySix.K
#print axioms DucciBinarySix.reg
#print axioms DucciBinarySix.read
#print axioms DucciBinarySix.pack
#print axioms DucciBinarySix.write
#print axioms DucciBinarySix.read_write
#print axioms DucciBinarySix.write_next
#print axioms DucciBinarySix.sixth
#print axioms DucciBinarySix.after_two
#print axioms DucciBinarySix.fifth
#print axioms DucciBinarySix.countFixed
#print axioms DucciBinarySix.counts
#print axioms DucciBinarySix.companion
#print axioms DucciBinarySix.bits
#print axioms DucciBinarySix.inverseBits
#print axioms DucciBinarySix.to_bits
#print axioms DucciBinarySix.from_bits
#print axioms DucciBinarySix.same
#print axioms DucciBinarySix.code
#print axioms DucciBinarySix.arrows
#print axioms DucciBinarySix.figure
#print axioms DucciBinarySix.labels
#print axioms DucciBinarySix.decode
#print axioms DucciBinarySix.transfer
#print axioms DucciBinarySix.least
#print axioms DucciBinarySix.least_correct
#print axioms DucciBinarySix.countExact
#print axioms DucciBinarySix.exacts
#print axioms DucciBinarySix.exact_eq
#print axioms DucciBinarySix.cycles
#print axioms DucciBinarySix.poly
#print axioms DucciBinarySix.coefficients
#print axioms DucciBinarySix.coefficients_step
#print axioms DucciBinarySix.coefficients_injective
#print axioms DucciBinarySix.polynomialModel
#print axioms DucciBinarySix.register_cycles
#print axioms DucciBinarySix.zeta
#print axioms DucciBinarySix.labelModel
#print axioms DucciBinarySix.finite_smith
#print axioms DucciBinarySix.covers

#print axioms DucciConnections.Grid
#print axioms DucciConnections.step
#print axioms DucciConnections.conjugacy
#print axioms DucciConnections.ambient_period
#print axioms DucciConnections.toral_cycles
#print axioms DucciConnections.common
#print axioms DucciConnections.register
#print axioms DucciConnections.six
