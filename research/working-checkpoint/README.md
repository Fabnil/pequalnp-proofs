# Research checkpoint

Saved at 2026-11-29T10:34:04.173359+00:00 from the P and NP workspace.

The parent retains the immutable published sparse matching, circuit and polynomial proofs. The research directory contains the working source files and notes. This folder also contains the work log, public proof packages, and working mathematical source snapshots, including earlier attempts. The checkpoint is a backup in the fork.

The high-girth distance proof is now complete. The checked single file is [GirthSeparatedCovers.lean](../GirthSeparatedCovers.lean). The original checkpoint and modular development are preserved in branch history and in working-sources/girth-distance/.

External paper downloads, build caches, toolchains, runtime logs, Desk lease records, and operational settings are outside this source checkpoint.

Updated at 2026-11-29T12:24:47.014045+00:00. The completed switch size theorem is [HighGirthSwitchSize.lean](../HighGirthSwitchSize.lean). Its source modules and assembler are in working-sources/switch-size/ and use the earlier girth-distance/ and sparse-girth/ source modules in the same snapshot.

Updated at 2026-11-29T12:50:47.287062+00:00. The checked [ResolutionWidthTripleCover.lean](../ResolutionWidthTripleCover.lean) contains the resolution lower bound and its concrete family. The working proof modules, along with the assembler used in the original workspace, are in working-sources/resolution-cover/.

Updated at 2026-11-29T13:08:41.484698+00:00. The checked [ExpanderResolutionTripleCover.lean](../ExpanderResolutionTripleCover.lean) gives the exponential length lower bound using the previous resolution-cover package. The working modules and assembler are in working-sources/linear-cover/.

Updated at 2026-11-29T13:24:06.884848+00:00. The checked [HighGirthResolutionTripleCover.lean](../HighGirthResolutionTripleCover.lean) gives lower bounds for fixed and growing incidence girth. Its working modules and assembler are in working-sources/girth-width/.

Updated at 2026-11-29T13:37:46.077054+00:00. The checked [BalancedPerfectCoverResolution.lean](../BalancedPerfectCoverResolution.lean) gives resolution lower bounds for ordinary perfect matching with three equal sides. Its working modules and assembler are in working-sources/perfect-cover/.
