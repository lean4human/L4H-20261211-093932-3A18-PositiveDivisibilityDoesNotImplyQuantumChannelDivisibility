# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Positive divisibility does not imply ordinary divisibility of quantum channels

## Original statement

    Davalos, Ziman, and Pineda ask whether positive divisibility of a quantum channel implies ordinary divisibility. Prove their negative answer to the inclusion question over finite dimensions:
    $$
    \neg\Bigl[\forall d\in\mathbb{N}_{>0},\ \forall\Phi\in\mathcal{C}(d),\
    \Phi\in\mathcal{C}^{\mathrm P}(d)\ \Longrightarrow\
    \Phi\in\mathcal{C}_{\mathrm{div}}(d)\Bigr].
    $$
    The authors give a counterexample at $d=2$. Its matrix in the ordered Pauli basis is $\operatorname{diag}(1,\tfrac{4}{5},\tfrac{4}{5},\tfrac{3}{5})$.

## Source or original work

    David Davalos, Mario Ziman, and Carlos Pineda, Divisibility of qubit channels and dynamical maps, Quantum, volume three, article one hundred forty-four, published in 2019. In arXiv version four, the authors ask the question in Section Two, subsection Two point Three, immediately after Equation Two on page Three, and give the counterexample at the end of Section Three, subsection Three point Three, on page Nine.

## Definitions and assumptions

    For each positive integer $d$, let $M_d(\mathbb C)$ be the algebra of $d\times d$ complex matrices. Let $\mathcal{C}(d)$ consist of the complex-linear trace-preserving maps on this algebra whose amplifications $\mathrm{id}_k\otimes\Phi$ are positive for every integer $k>1$. Positivity means preservation of positive semidefinite matrices. Trace preservation is required on all input matrices.
    
    Under the paper's convention, $\Phi\in\mathcal{C}_{\mathrm{div}}(d)$ if $\Phi$ is a unitary conjugation or if $\Phi=\Phi_1\circ\Phi_2$ for two channels in $\mathcal{C}(d)$ that are both nonunitary. A unitary conjugation has the form $X\mapsto UXU^\dagger$ with $U^\dagger U=UU^\dagger=I$.
    
    For each real $T\geq 0$, take continuous paths $\Lambda:[0,T]\to\mathcal{C}(d)$ with $\Lambda_0=\mathrm{id}$. For every pair of real times $0\leq t<s\leq T$, require the propagator $\Lambda_t^{-1}\circ\Lambda_s$, in the composition order printed in the paper, to exist and be positive and trace preserving. The class $\mathcal{C}^{\mathrm P}(d)$ consists of channels in the closure of all such finite-time endpoints $\Lambda_T$. Continuity and closure use the usual topology in matrix-unit coordinates. The closure includes infinite-time limits whenever they exist.

## Source attribution

Authors: David Davalos, Mario Ziman, Carlos Pineda

Location: Section Two, subsections Two point One and Two point Two, pages Two and Three, for the definitions. Section Two, subsection Two point Three, immediately after Equation Two, page Three, for the question. Section Three, subsection Three point Two, Equation Eight, page Five, and the end of subsection Three point Three, page Nine, for the qubit criterion and counterexample. Section Five, page Twelve, summarizes the answer.

David Davalos, Mario Ziman, and Carlos Pineda pose the inclusion question and give the Pauli channel counterexample in the same paper. For the qubit membership criterion and the indivisibility of the Pauli tetrahedron faces, the authors cite the results of Michael M. Wolf and J. Ignacio Cirac.

Previous manuscript commit: `aae22b57ff7e0408ed08cf00ab29945b75ce8dec`

## 中文题面

Davalos、Ziman 和 Pineda 问，量子信道的正可分性是否蕴涵通常可分解性。证明原文对这一有限维包含关系的否定答案：
$$
\neg\Bigl[\forall d\in\mathbb{N}_{>0},\ \forall\Phi\in\mathcal{C}(d),\
\Phi\in\mathcal{C}^{\mathrm P}(d)\ \Longrightarrow\
\Phi\in\mathcal{C}_{\mathrm{div}}(d)\Bigr].
$$
作者给出维数 $d=2$ 的反例。该信道在按单位矩阵和泡利矩阵排列的基下的表示矩阵为 $\operatorname{diag}(1,\tfrac{4}{5},\tfrac{4}{5},\tfrac{3}{5})$。
