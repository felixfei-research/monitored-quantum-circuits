import Research.QuantumPRLSpectrum
import Research.QuantumPRLRenyi
import Research.QuantumTemporalSelection
import Research.QuantumPRLPurification
import Research.QuantumPrefixCausality

/-! Exact endpoint signatures for comparison with the supplied manuscript. -/
set_option pp.fullNames true

-- sc:thm:spectral / sc:spectrum
#check @Research.QuantumPRLSpectrum.haar_spectral_theorem
#print axioms Research.QuantumPRLSpectrum.haar_spectral_theorem

-- sc:spectrum
#check @Research.QuantumPRLSpectrum.haar_numerical_spectrum
#print axioms Research.QuantumPRLSpectrum.haar_numerical_spectrum

-- sc:thm:spectral / sc:renyi
#check @Research.QuantumPRLRenyi.haar_renyi_volume_law
#print axioms Research.QuantumPRLRenyi.haar_renyi_volume_law

-- sc:cor:vn / sc:eq:main
#check @Research.QuantumPRLRenyi.haar_vonNeumann_explicit
#print axioms Research.QuantumPRLRenyi.haar_vonNeumann_explicit

-- sc:thm:memory / sc:fidelity / sc:diamond
#check @Research.QuantumTemporalSelection.exists_full_rate_memory_encoder
#print axioms Research.QuantumTemporalSelection.exists_full_rate_memory_encoder

-- sc:thm:memory decoder prefix dependence
#check @Research.QuantumPrefixCausality.observed_decoderMap_prefix_congr
#print axioms Research.QuantumPrefixCausality.observed_decoderMap_prefix_congr

-- sc:thm:purification / sc:purification
#check @Research.QuantumPRLPurification.literal_mixed_entropy_horizon
#print axioms Research.QuantumPRLPurification.literal_mixed_entropy_horizon

-- Decisive dependency interfaces; all are proved in the same frozen project.
#check @Research.HaarFourthMoment.haar_fourth_moment
#check @Research.ChoiHilbertNorm.centeredChoi_covariance_sq
#check @Research.ChoiHilbertNorm.centered_hs_norm_constant_iff
#check @Research.HaarCompression.haarCompression_hs_bound
#check @Research.BrickworkMasks.raw_to_effective_mask_mass
#check @Research.BrickworkMasks.intervalLength_one_or_two
#check @Research.QuantumWallExpansion.complete_compressed_wall_expansion
#check @Research.QuantumTemporalMaskAverage.rawMaskMean_bound
#check @Research.QuantumRawInstrument.literalCircuitKraus_repeated
#check @Research.QuantumRawInstrument.literalCircuitKraus_inconsistent
#check @Research.QuantumRawObservables.literal_record_sum_exact
#check @Research.QuantumTemporalBorn.temporal_contraction_eq_reference
#check @Research.QuantumSpatialBorn.spatial_contraction_eq_physical_marginal
#check @Research.QuantumTemporalEncoderAverage.original_terminal_mean_eq_rawMaskMean
#check @Research.QuantumTemporalEncoderAverage.original_terminal_mean_bound
#check @Research.QuantumRawMixedState.rawMixedDensity_eq_physicalMarginal
#check @Research.QuantumEntropyHit.entropyHitProbability_le_referenceHitProbability
