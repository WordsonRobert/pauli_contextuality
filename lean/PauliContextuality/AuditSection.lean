/-
AuditSection.lean — axiom audit of the section–square development (all kernel-only).
-/
import PauliContextuality.Audit
import PauliContextuality.SectionTransfer
import PauliContextuality.SectionAsym
import PauliContextuality.SectionRateMain
import PauliContextuality.SectionGame
import PauliContextuality.SectionUpper
import PauliContextuality.SectionW21
import PauliContextuality.SectionQProdMain
import PauliContextuality.SectionQPlus
import PauliContextuality.SectionQFamily
import PauliContextuality.SectionQSec
import PauliContextuality.SectionDirect
import PauliContextuality.SectionQSecGen
import PauliContextuality.YeBridge
import PauliContextuality.YeBridgeQm

open PauliCtx.SectionSquare PauliCtx.AntisymSpectral PauliCtx.SectionReal PauliCtx.SectionRate

#audit_pure
  antisym_mulVec_sq pair_bound
  trace_cube_split trace_H_cube trace_O_part Cm_antisym trace_CC completion
  two_mul_card_Bs card_OP_QMs lines_QMs lines_QMs_eq card_Wn
  coord_sq_le cubic_le reduce
  QMs2_ge QMs3_ge QMs4_ge QMs5_ge QMs6_ge QMs7_ge QMs8_ge QMs9_ge QMs10_ge
  W_transfer W5_ge_sq W7_ge_sq W9_ge_sq W11_ge_sq W13_ge_sq W15_ge_sq W17_ge_sq W19_ge_sq W21_ge_sq
  QMs_asym
  caseA caseBC Gform Gbound QMs_rate_ge3 QMs_rate QMs_ratio
  QMs_lines_pos QMs_value_le QMs_value_ge QMs_rho_tendsto QMs_value_tendsto
  PauliCtx.Spectral.sig_join PauliCtx.Spectral.trace_T3 PauliCtx.Spectral.trace_SST PauliCtx.Spectral.trace_S3
  qjoin_qmi card_qjoin card_qmi_cast sig_join_qmi deg_QMs_le_of Xq_qmi_zero

-- the explicit upper bounds rest on finite computations (`native_decide`): one 2015-point witness (QMs5_le),
-- and the 64/256-point block data of the product rule (the rest)
#audit_comp QMs5_le PauliCtx.Spectral.W21_le QMs5_le_prod QMs6_le QMs7_le QMs8_le QMs9_le QMs10_le

-- Q⁺ upper bounds: the pair-count product rule and the line-count identity are kernel-only
#audit_pure Np_join card_OP_quad qjoin_qplus deg_Xq_le_of sig_join_qplus
#audit_comp QPs6_le QPs7_le QPs8_le QPs9_le QPs10_le QPs11_le

-- Closed forms for every n: the bias rule, pair-count product rule and family theorems are kernel-only
#audit_pure xi_join isQForm_qjoin npC_conv npC_join hasC_qjoin deg_Xq_type deg_Xq_le_np fam_type
-- the family theorems use the 3-qubit block's tau = 1324 certificate (qt3), hence one native certificate
#audit_comp fam_data fam_deg famQP famQM_gen famQM
#audit_comp tau_qhi tau_qlo sig_hhi sig_hlo np_h3C np_h4C np_e3C np_e4C
#audit_comp QPs_fam3 QPs_fam4 QPs_fam8 QMs_fam1 QMs_fam2 QMs_fam3 QMs_fam4 QMs_fam5 QMs_fam6
#audit_comp QMs5_le_fam QMs6_le_fam QMs7_le_fam QMs8_le_fam QMs9_le_fam QMs10_le_fam QMs11_le_fam QMs12_le_fam QMs13_le_fam
#audit_comp QPs6_le_fam QPs7_le_fam QPs8_le_fam QPs9_le_fam QPs10_le_fam QPs11_le_fam QPs12_le_fam QPs13_le_fam QPs14_le_fam

-- Hyperbolic quadrics through symplectic sections: the general theorem is kernel-only
#audit_pure liftY_inj omega_liftY qplus_liftY liftY_add liftY_isLine deg_liftY deg_sec_y0 isOrth_refl orth_trans deg_sec_ge QPs_sec_bound cov_of card_joint cov_of_pt
-- instances on 4 and 5 qubits: coverage, transitivity and counts by native_decide
#audit_comp QPs4_ge_sec QPs4_eq QPs5_sec QPs5_ge_sec QPs5_ge_of_W7 QPs6_sec QPs6_ge_sec

-- direct search witness on six qubits (R18): one native certificate
#audit_comp Qp11_witness QPs6_le_wit QPs6_bounds

-- R22: the symplectic-section bound for every number of qubits (kernel-only)
#audit_pure gauss0 gaussG orth0 two_card_ns four_card_ptcov eight_card_trans trans_gen QPs_sec_gen
#audit_pure QPs6_sec' QPs7_sec QPs6_ge_of_W9 QPs6_exact_dvd QPs7_ge_of_W11 QPs7_exact_dvd

-- R24: deg W(7,2) = 1575 and deg Q⁺(9,2) = 6975 with Zhaoting Ye's FourQubitMagic (MIT); one native sign table
#audit_pure symp_eq_omega yeSign_isSignAssign
#audit_comp gamma_cob4 frustPairs_yeSign W7_ge_1575 W7_eq_1575 QPs5_eq_6975
#audit_comp qminus_eq_quadForm frustPairs_yeSign_QM Qminus7_ge_315 Qminus7_eq_315 QMs3_eq_315
