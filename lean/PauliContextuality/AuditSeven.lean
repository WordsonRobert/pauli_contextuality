/-
AuditSeven.lean — axiom audit of the seven-results run (R26–R35).
`#audit_pure` fails unless the theorem uses only propext, Classical.choice, Quot.sound;
`#audit_comp` reports the number of native_decide certificates it depends on.
-/
import PauliContextuality.Audit
import PauliContextuality.MagicExact
import PauliContextuality.GadgetLog
import PauliContextuality.Rates
import PauliContextuality.Noise
import PauliContextuality.GadgetReal
import PauliContextuality.Constant
import PauliContextuality.MagicAttain9
import PauliContextuality.GadgetEmbed
import PauliContextuality.Werner

open PauliCtx.Spectral PauliCtx.Hardness PauliCtx.SectionSquare

-- R26: sharpened eigenvalue bound and the general degree ⇔ magic link
#audit_pure eig_data cube_others_lower others_cs sharp_cube_lower quad_Mg' quad_signOf valid_of_magic
  deg_of_magic trace_cube_le_of_deg magic_of_deg ell_W4 cubic_W4 ell_QP9 cubic_QP9
-- R26: exact maximal magic (rests on deg W(7,2) ≥ 1575 and deg Q⁺(9,2) = 6975, R24)
#audit_comp stabnorm_W4_le stabnorm_QP9_le
-- R27: XOR-level core of the log-qubit reduction
#audit_pure gvar_inj gvar_count gad_sum gwit_eqv gad_local slotMap_inj gad_viol E3_viol gad_opt
  gvar_has_aux gvar_set_inj gset_inj PsiG_sign PsiG_viol deg_PsiG deg_realize
-- R28: barrier
#audit_pure sub_deg_le_rho k_qubit_barrier
#audit_comp rho4_eq kappa4_eq
-- R29: rates
#audit_pure ratio_le_rho deficit_lower_sub four_card_sing_perp two_card_QPs inner_QPs lines_QPs lines_QPs_pos
  QPs_ratio_ge rate_three
-- R30: noise
#audit_pure certifies_iff certifies_W parity_noise
#audit_comp threshold_W4
-- R32: the constant κ_N = (1/2 − ρ_N)·2^{N/2}
#audit_pure kappa_le_of_magic kappa_ge_of_state card_lines_W5'
#audit_comp rho3_eq rho2_eq kappa2_eq kappa3_eq
#audit_comp kappa4_eq' kappa_not_mono kappa5_bracket
-- R33: maximal magic is attained (exact Pauli-coefficient arithmetic, eigenvector from a cubic identity)
#audit_pure toCx_gmul toCx_gI toMat_cmul toMat_add toMat_smul toMat_delta0 toMat_coefOf eigvec_of_cubic
  dot_star_self_re stabnorm_ge_of_eig attain_of_cubic
#audit_comp Mg_W7wit_cubic stabnorm_W4_attained Mg_Qp9wit_cubic stabnorm_QP9_attained
-- R34: item 6, the log-qubit reduction (structure lemma, counting, Pauli labels)
#audit_pure auxIn'_iff tgtIn'_iff nat_all_of countP_range_eq card_filter_fin mask_exists auxS_eq tgtS_eq auxW_eq
  tgtW_eq f_code auxS_univ tgtS_univ mem_gset_inr mem_gset_inl sum_T_split wT_aux wT_tgt wT_copy count_sep
  mem_span_lineVec card_badSets tauLoc_sum tauLoc_comm tauLoc_sgn sgnF_labG
#audit_comp chk1_all chk2_all gad_aux_two gad_weight_three wT_structure indV_not_mem exists_homSol_pair exists_zeta
  lines_XG sign_XG log_qubit_reduction
-- R35: the Werner-pair value of the W(2n−1,2) game, from the measurements (Bodor et al., Prop. 2)
#audit_pure eprC_expect conj_P conj_projP conj_projA projP_orth twisted_win sum_wW werner_corr sum_eta_wt wernerQ_eq
  card_perp card_fst sum_OP_pt card_OP_W' werner_value
