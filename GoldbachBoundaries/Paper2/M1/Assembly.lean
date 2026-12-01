module

public import GoldbachBoundaries.Paper2.M1.Residue
public import GoldbachBoundaries.Paper2.M1.Fill.Binf_le_Bsup_le_one
public import GoldbachBoundaries.Paper2.M1.Fill.Bsup_attained
public import GoldbachBoundaries.Paper2.M1.Fill.Bsup_facts
public import GoldbachBoundaries.Paper2.M1.Fill.Bsup_lt_one_of_Hinf
public import GoldbachBoundaries.Paper2.M1.Fill.Fdelta_spec
public import GoldbachBoundaries.Paper2.M1.Fill.IcQ_congr
public import GoldbachBoundaries.Paper2.M1.Fill.Ic_differentiableOn
public import GoldbachBoundaries.Paper2.M1.Fill.Ic_sub_Ic
public import GoldbachBoundaries.Paper2.M1.Fill.Qcont_conj
public import GoldbachBoundaries.Paper2.M1.Fill.Rcoef_eq_finsum
public import GoldbachBoundaries.Paper2.M1.Fill.Rcoef_inv
public import GoldbachBoundaries.Paper2.M1.Fill.Rcoef_real_conj
public import GoldbachBoundaries.Paper2.M1.Fill.T_differentiableOn
public import GoldbachBoundaries.Paper2.M1.Fill.«T_eq_verticalIntegral'_KerS»
public import GoldbachBoundaries.Paper2.M1.Fill.TcQ_congr
public import GoldbachBoundaries.Paper2.M1.Fill.Tc_analyticAt
public import GoldbachBoundaries.Paper2.M1.Fill.Tc_eq_T
public import GoldbachBoundaries.Paper2.M1.Fill.Tc_indep
public import GoldbachBoundaries.Paper2.M1.Fill.Tc_meromorphicAt
public import GoldbachBoundaries.Paper2.M1.Fill.Tc_mono_delta
public import GoldbachBoundaries.Paper2.M1.Fill.Tcont_conj
public import GoldbachBoundaries.Paper2.M1.Fill.Tcont_props
public import GoldbachBoundaries.Paper2.M1.Fill.conj_mem_poleSetQ
public import GoldbachBoundaries.Paper2.M1.Fill.«differentiableOn_verticalIntegral'»
public import GoldbachBoundaries.Paper2.M1.Fill.eventuallyEq_Tcont_of_codiscrete
public import GoldbachBoundaries.Paper2.M1.Fill.exists_adm_reg
public import GoldbachBoundaries.Paper2.M1.Fill.exists_goodHeight
public import GoldbachBoundaries.Paper2.M1.Fill.finite_zeros_re_gt
public import GoldbachBoundaries.Paper2.M1.Fill.finsum_nu_eq_pairSum
public import GoldbachBoundaries.Paper2.M1.Fill.half_le_Binf
public import GoldbachBoundaries.Paper2.M1.Fill.hasResidue_Qcont_Rcoef
public import GoldbachBoundaries.Paper2.M1.Fill.hasResidue_Tc
public import GoldbachBoundaries.Paper2.M1.Fill.hasResidue_Tcont
public import GoldbachBoundaries.Paper2.M1.Fill.integrable_KerS_Q_line
public import GoldbachBoundaries.Paper2.M1.Fill.isOpen_RegC
public import GoldbachBoundaries.Paper2.M1.Fill.isQCont_eventuallyEq
public import GoldbachBoundaries.Paper2.M1.Fill.mellin_one_add_cpow_neg
public import GoldbachBoundaries.Paper2.M1.Fill.meromorphicOn_term
public import GoldbachBoundaries.Paper2.M1.Fill.meromorphicOrderAt_Qcont_ge
public import GoldbachBoundaries.Paper2.M1.Fill.meromorphicOrderAt_Qcont_neg_iff
public import GoldbachBoundaries.Paper2.M1.Fill.norm_KerS_mul_pow_le
public import GoldbachBoundaries.Paper2.M1.Fill.norm_Qcont_le_growth
public import GoldbachBoundaries.Paper2.M1.Fill.norm_gs_le_far
public import GoldbachBoundaries.Paper2.M1.Fill.norm_negLogDerivZeta_le_strip
public import GoldbachBoundaries.Paper2.M1.Fill.norm_sigmaTail_two_le
public import GoldbachBoundaries.Paper2.M1.Fill.not_mem_poleSetQ_of_goodHeight
public import GoldbachBoundaries.Paper2.M1.Fill.«one_add_cpow_neg_eq_verticalIntegral'»
public import GoldbachBoundaries.Paper2.M1.Fill.pairSum_one_add
public import GoldbachBoundaries.Paper2.M1.Fill.pinchPairs_finite
public import GoldbachBoundaries.Paper2.M1.Fill.pinchPairs_one_add_subset
public import GoldbachBoundaries.Paper2.M1.Fill.pinch_locallyFinite
public import GoldbachBoundaries.Paper2.M1.Fill.poleSetQ_locallyFinite
public import GoldbachBoundaries.Paper2.M1.Fill.poleSetQ_re_bounds
public import GoldbachBoundaries.Paper2.M1.Fill.poleSetQ_re_le_Bsup
public import GoldbachBoundaries.Paper2.M1.Fill.sum_zetaMult_window_le
public import GoldbachBoundaries.Paper2.M1.Fill.«verticalIntegral'_eq_add_sum_of_simplePoles»

/-!
# M1: the 56 lemmas, assembled

Imports the proof of each of the 56 lemmas of `QnoRH`, `BNumbers`, `Kernel`, `Growth`, `Shift`, `Cont` and
`Residue` (`Fill/<name>.lean`, one theorem `<name>` per file, statement verbatim from the skeleton, the skeleton's
sketch as its docstring), with the helper files `Fill/ACommon`, `BCommon`, `KernelCommon`, `E1Common`, `E2Common`.
The skeleton files keep only the real lemmas that use none of the 56 (`Rcoef_one'`, `AdmC.Binf_lt_one`,
`KerS_sub_symm`). The real lemmas that use one of the 56 sit at the end of the fill file of the lemma they use:
`isQCont_order_ge` in `Fill/isQCont_eventuallyEq.lean`, `conj_mem_Pinch` in `Fill/conj_mem_poleSetQ.lean`,
`Tcont_eq_Tc` in `Fill/Tc_indep.lean`, `Tcont_eqOn_T` in `Fill/Tc_eq_T.lean`, `halfPlane_two_Binf_subset` in
`Fill/half_le_Binf.lean`. `Skeleton.lean` imports this file.
-/
