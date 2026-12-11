# Rule 30

**Masked-neighbor languages.** An explicit potential bounds the number of words allowed by a given boundary trace; a period-five wall gives a concrete classification. [Read the PDF](rule30_mask_languages.pdf) · [LaTeX](rule30_mask_languages.tex).

**Response and shielding tests.** The paper gives explicit finite inputs distinguishing boundary agreement from its transport and proves the threshold under its stated wall hypotheses. [Read the PDF](rule30_response_shields.pdf) · [LaTeX](rule30_response_shields.tex).

**Terminal normalization.** A normalizer for finite rows commutes with evolution in the moving frame. The paper counts its preimages and characterizes eventual period-two discrepancies. [Read the PDF](rule30_terminal_normalization.pdf) · [LaTeX](rule30_terminal_normalization.tex).

**Inverse spatial periods, nonlocal returns, and white-wall capture in Rule 30.** Successive doublings of the spatial period are separated by at least four steps once the earlier base period is even and exceeds four. The paper gives sharp examples for one gap, bounds on repeated spatial patches, nonlocal finite return histories and capture-time bounds for a single cell near an imposed white wall. [PDF](rule30_inverse_returns.pdf) · [LaTeX](rule30_inverse_returns.tex) · [Inverse verifier](rule30_inverse_verifier.py) · [Capture verifier](rule30_capture_verifier.py).

**Infinite-state coding operators for Rule 30.** The paper proves that two explicit transformations of binary observations require infinitely many states. Separate orbit implications for two selected outputs remain conditional. [PDF](rule30_infinite_state_operators.pdf) · [LaTeX](rule30_infinite_state_operators.tex) · [Finite pinning checks](rule30_operator_pinning_verifier.py).

**Certified reset grammars and periodic-center exclusions for Rule 30.** Exact causal checks and symbolic arguments exclude specified families of eventual center sequences. The singleton center-column prize problem remains open. [PDF](rule30_reset_certificates.pdf) · [LaTeX](rule30_reset_certificates.tex) · [Reset verifier](rule30_reset_verifier.py).

The four verifiers use Python 3 and the standard library. The papers explain how their finite assertions enter the proofs.

The [additional historical replay](rule30_replay_supplement.py) includes the original 256-entry potential for the masked-word bound, the corrected periodic schedules, two explicit return paths, and finite-strip tests omitted from the first four checkers. Run `python3 rule30_replay_supplement.py --deep-six-ten` to include the extended checks. The revised reset paper credits the earlier Rule30PrizeKit proofs of the qualitative seventeen-white exclusion and the nine-black pinning lemma; its cylinder argument and explicit mismatch horizon are given separately.
