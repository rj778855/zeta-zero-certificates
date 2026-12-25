import ZetaZeroCertificates

open ZetaZeroCertificates.ObstructionCertificates
open ZetaZeroCertificates.BispectrumAndMollifierCertificates
open ZetaZeroCertificates.KatzSarnakMonotoneCubic
open ZetaZeroCertificates.LukacsTailMarkovCertificates
open ZetaZeroCertificates.LukacsDeg6Certificates
open ZetaZeroCertificates.BinaryMitosisBramson
open ZetaZeroCertificates.InhomogeneousPrimeMitosis
open ZetaZeroCertificates.BinaryMitosisLowerTail
open ZetaZeroCertificates.InhomogeneousPrimeLowerTail
open ZetaZeroCertificates.SteinhausPrimeMitosis
open ZetaZeroCertificates.SteinhausPrimeLowerTail
open ZetaZeroCertificates.SteinhausPrimeLowerTailFull
open ZetaZeroCertificates.Paper1Tables
open ZetaZeroCertificates.OverlappingBandCovariance

-- Module 1: Pair-Correlation Obstructions, Energy Bound & Multi-Channel Floor
#print axioms theorem1_obstruction_formula
#print axioms theorem1_mt_refutes_c3
#print axioms cInfty_ge_cLim
#print axioms theorem2_L7_formula
#print axioms theorem2_L7_fejer_sharp
#print axioms theorem2_L7_perturbed_bound
#print axioms lemma2_narrow_strip_implies_c3
#print axioms theorem3_quantitative_energy_bound
#print axioms theorem4_multi_channel_sos_floor

-- Module 2: 3-Point Bispectrum Trace & Conrey Rational Mollifier Certificates
#print axioms tr3_spectral_pinching
#print axioms simple_count_from_cube_sum
#print axioms theorem5_bispectrum_592_875
#print axioms theorem6_conrey_simple_zeros_cert
#print axioms theorem7_conrey_critical_zeros_cert

-- Module 3: Monotone-Cubic Katz-Sarnak Bounds
#print axioms monotone_cubic_markov_bound
#print axioms katz_sarnak_SO_even_sigma_2_3
#print axioms katz_sarnak_USp_SO_odd_sigma_2_3
#print axioms katz_sarnak_HM07_sigma_half

-- Module 4: Exact Fejer Cumulant Integrals & Lukacs Tail-Markov Records (Deg 3 & 4)
#print axioms fejer_half_k2_integral
#print axioms fejer_two_thirds_k2_cross_integral
#print axioms fejer_half_k3_integral
#print axioms fejer_two_thirds_k3_simplex_integral
#print axioms fejer_half_k4_simplex_integral
#print axioms lukacs_deg3_tail_bound
#print axioms lukacs_deg3_katz_sarnak_records
#print axioms lukacs_deg4_tail_bound
#print axioms lukacs_deg4_cumulant_bridge
#print axioms lukacs_deg4_katz_sarnak_records

-- Module 5: Degree-6 Exact Fejer Cumulant Integrals & Lukacs Tail-Markov Records
#print axioms fejer_third_k2_integral
#print axioms fejer_third_k4_simplex_integral
#print axioms fejer_third_k5_simplex_integral
#print axioms fejer_third_k6_simplex_integral
#print axioms lukacs_deg6_tail_bound
#print axioms lukacs_deg6_cumulant_bridge
#print axioms lukacs_deg6_katz_sarnak_records

-- Module 6: Binary Mitosis BRW Explicit Non-Asymptotic Bramson Upper Tail
#print axioms binary_mitosis_bramson_upper_tail

-- Module 7: Inhomogeneous Prime-Shell Mitosis BRW & Sub-Gaussian Euler Product Bounds
#print axioms inhomogeneous_prime_shell_bramson_upper_tail
#print axioms inhomogeneous_prime_shell_bramson_standard_frame
#print axioms prime_cosine_bessel_subgaussian
#print axioms prime_shell_mgf_le_gaussian
#print axioms real_prime_shells_1_2_verify_envelope

-- Module 8: Binary Mitosis BRW Explicit Non-Asymptotic Bramson Lower Tail & Two-Sided Front
#print axioms binary_mitosis_bramson_lower_tail_diffusive
#print axioms binary_mitosis_bramson_front_lower_bound
#print axioms binary_mitosis_bramson_two_sided_front

-- Module 9: Inhomogeneous Prime-Shell Mitosis BRW Lower Tail & Complete Two-Sided Front
#print axioms inhomogeneous_prime_shell_bramson_lower_tail_diffusive
#print axioms inhomogeneous_prime_shell_bramson_front_lower_bound
#print axioms inhomogeneous_prime_shell_bramson_two_sided_front

-- Module 10: Exact Non-Gaussian Steinhaus Prime-Cosine Mitosis BRW Upper Tail
#print axioms steinhaus_single_prime_gauss_deriv_le
#print axioms steinhaus_prime_shell_bramson_upper_tail
#print axioms steinhaus_prime_shell_bramson_standard_frame
#print axioms real_steinhaus_shells_1_2_verify_envelope

-- Module 11: Exact Non-Gaussian Steinhaus Single-Prime Lower Comparison & Complete Two-Sided Front
#print axioms steinhaus_single_prime_subsol_ge
#print axioms steinhaus_prime_shell_bramson_lower_tail_diffusive
#print axioms steinhaus_prime_shell_bramson_front_lower_bound
#print axioms steinhaus_prime_shell_bramson_two_sided_front
#print axioms real_steinhaus_shells_1_2_verify_quartic

-- Module 12: Certified Katz-Sarnak Vanishing-Order Tables (optimal product-of-squares certificates)
#print axioms tail_bound
#print axioms bound_SOeven_r10
#print axioms bound_SOeven_r2
#print axioms bound_SOeven_r4
#print axioms bound_SOeven_r6
#print axioms bound_SOeven_r8
#print axioms bound_SOodd_r3
#print axioms bound_SOodd_r5
#print axioms bound_SOodd_r7
#print axioms bound_SOodd_r9
#print axioms bound_USp_r10
#print axioms bound_USp_r2
#print axioms bound_USp_r4
#print axioms bound_USp_r6
#print axioms bound_USp_r8

-- Module 13: Overlapping Prime-Band Covariance & Dyadic Tree Comparison (Bridge 2, Theorems 34-36)
#print axioms steinhaus_prime_cov_exact
#print axioms steinhaus_cross_prime_cov_zero
#print axioms low_freq_shell_tree_defect_le
#print axioms cum_low_freq_defect_le
#print axioms high_freq_pink_cov_decay
#print axioms cum_high_freq_pink_cov_le
