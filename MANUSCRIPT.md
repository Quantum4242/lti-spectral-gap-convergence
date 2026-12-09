# Limits of LTI spectral-gap certification and completeness for injective matrix product state chains

**v0.2 narrative revision · 9 December 2026**

The typeset manuscripts are the canonical versions: [English](paper/paper-en.tex) and [中文](paper/paper-zh.tex). This Markdown exposition preserves the detailed analytical proof and includes the classical obstructions.

The exact finite-matrix convergence theorem is kernel-verified in Lean 4.36.0 at commit `2f9694a7b43c2259c48684ecf829846bacc5e505` (893/893 strict axiom reports). This revised analytical exposition is prepared for independent review; it is not yet a journal submission or a claim of priority. A subsequent clean project rebuild independently recompiled all project sources and passed the same 893-name audit.

## Abstract

Rai et al. introduced an increasing-locality semidefinite hierarchy for spectral-gap certification and asked whether the bounds converge to the actual thermodynamic gap. In the convention of the least strictly positive periodic eigenvalue, universal convergence fails already for classical nearest-neighbour interactions: an Ising chain has gap 2 and certificate optimum 1, and a cyclic q-state model has gap 1 and optimum 1/q. These examples have multiple infinite frustration-free states and do not satisfy the uniqueness hypothesis of catalogue problem 058. We then establish convergence in the unique injective-MPS class under the explicit tensor hypotheses below. The unrestricted SDP optima and the periodic gaps converge to the same local variational gap without an assumed positive periodic limit. Buffered sewing, relative energy comparison on unnormalized positive LTI matrices, and endpoint whitening provide the proof. The positive theorem is kernel-verified; the classical obstructions are direct analytical calculations outside the 893-name audit.

## Introduction

Section 5 of Rai et al. [1] distinguishes detecting a positive gap at a finite hierarchy level from converging to the true gap. We study the latter. Local certificates cannot automatically enforce global constraints on defects: a periodic Ising configuration must have an even number of domain walls, while a local interval permits a single wall. Distant walls are invisible to the truncated anticommutator sum. The classical examples below motivate the narrower uniqueness and injective-MPS hypotheses of [4], rather than supplying counterexamples to [4].

A separate question is obtaining rigorous lower bounds on canonical MPS parent Hamiltonians, studied for example in [6]. The present theorem concerns the actual interaction, and does not identify its open-chain kernels with the canonical MPS support. The uncle-Hamiltonian construction in [7] illustrates why specifying an MPS ground state does not by itself determine the excitation spectrum of compatible interactions. The key new proof obstacle here is the unbounded trace of feasible positive LTI dual matrices normalized by their interaction energy. Relative parent-energy control via buffered sewing and compactness removes this obstruction; endpoint whitening yields a sharp second-moment estimate. The periodic upper bound and the SDP lower bound then meet at the local variational quantity.

## 1. Setting and statement

Let the on-site Hilbert space be $\mathbb C^p$, and let $0\ne h\succeq0$ act on two adjacent sites, with $h\preceq I$. Write $h_i$ for the translate acting on sites $i,i+1$. Assume that there is exactly one infinite-chain state $\omega$ with $\omega(h_i)=0$ for every $i$, including among states not required to be translation invariant. Assume that a tensor $A=(A^s)_{s=1}^p$ of finite positive bond dimension $D$ has an injective block map at some positive block length, and that the interaction annihilates its two-site tensor, i.e. $\sum_{s,t}h_{ij,st}A^s A^t=0$ for every pair of physical output indices $i,j$. These are the explicit tensor hypotheses of the formal theorem. They imply that after primitive transfer normalization the periodic MPS marginals tend to $\omega$, by uniqueness. Conversely, for an injective MPS representing a frustration-free state, the long-block reduced density matrices have support equal to the image of the block map. Positivity of the interaction then gives $h_1 V_{k+2}=0$ for a sufficiently large injective length $k$. The products of $k$ matrices span $M_D(\mathbb C)$, so for each $i,j$ the matrix $\sum_{s,t}h_{ij,st}A^s A^t$ annihilates every right suffix product, hence the identity. This yields the two-site annihilation condition.

For large $N$, put $H_N=\sum_{i=1}^N h_i$ on a periodic ring and denote by $\Delta_N$ its least strictly positive eigenvalue, above the full zero eigenspace. Existence of a periodic zero vector for large $N$ follows from the MPS construction below.

Define the local variational quantity

$$
g=\inf_{\substack{B\text{ finite support}\\v(B)>0}}\frac{E(B)}{v(B)},\qquad
v(B)=\omega(B^\dagger B)-|\omega(B)|^2,\qquad
E(B)=\sum_{i\in\mathbb Z}\omega(B^\dagger h_iB).
$$

The sum is finite: disjoint terms commute with $B$ and annihilate the frustration-free state in its quadratic form. Thus $0\le g<\infty$. There are local operators of positive variance, since a state on a full matrix algebra of dimension $p\ge2$ cannot be multiplicative on all its elements.

**Theorem 1.** Under these assumptions, the unrestricted LTI SDP optimum $\gamma_n$ and the periodic gaps satisfy

$$
\lim_{n\to\infty}\gamma_n=\lim_{N\to\infty}\Delta_N=g.
$$

In particular, if the periodic gap has a positive limit $\Delta$, then $\gamma_n\to\Delta$. The result does not impose equality of the original open-chain kernels with the MPS support and does not require algebraic entries of $h$.

The target is the injective-MPS case of the open completeness question in §5 of [1], also recorded as catalogue problem 058 [4]. Uniqueness in the theorem is uniqueness of the infinite FF state, including non-translation-invariant states. Every infinite FF state is a ground state in the local-stability sense: for a local perturbation operator $B$, the ground-state energy form is the nonnegative sum $\sum_i\omega(B^\dagger h_iB)$, with only overlapping terms contributing. Thus uniqueness of the infinite ground state supplies the FF uniqueness condition when understood among all infinite ground states. No claim is made for uniqueness only within translation-invariant states. The algebraic-entry and positive-periodic-limit hypotheses of [4] are not needed for the formal theorem; the comparison of conventional infinite-state assumptions to the finite-matrix encoding is a mathematical interpretation to be independently reviewed.

## 2. The exact SDP and its soundness

Let $n$ denote the number of sites (the Lean parameter is $n-1$). We use the cutoff in [1, Eqs. (9)–(12)] for nearest-neighbour interactions ($k=2$ in [1]). For $n\ge5$ let

$$
C_n=h_1^2+\sum_{s=1}^{n-3}(h_1h_{1+s}+h_{1+s}h_1).
$$

The primal maximizes $\gamma$ over real $\gamma$ and Hermitian $(n-1)$-site $Y$, subject to

$$
C_n-\gamma h_1+I\otimes Y-Y\otimes I\succeq0.
$$

The exact dual infimum is

$$
\gamma_n=\inf_{\rho\succeq0}
\left\{\operatorname{Tr}(\rho C_n):
\operatorname{Tr}_1\rho=\operatorname{Tr}_n\rho,\quad
\operatorname{Tr}(\rho h_1)=1\right\}.
\tag{1}
$$

These are a matched primal and dual pair. The trace is not fixed. Strict feasibility of the dual follows by choosing the identity divided by $\operatorname{Tr}(h_1)$ on the $n$-site space. The inequality $\{h_1,h_2\}\succeq-h_1^2-h_2^2$ and LTI imply $\operatorname{Tr}(\rho C_n)\ge-\operatorname{Tr}(\rho h_1^2)\ge-1$. The other terms have disjoint supports and are positive. Hence the dual infimum is finite. Finite-dimensional SDP Slater duality yields equality of the values and primal attainment, as formalized by `LTI.ActualSDP.actualStrongDuality`. We do not require dual attainment.

The one extra disjoint term at distance $n-2$ in [1, Eq. (17)] can instead be included in both programs. All estimates below are unchanged, since its dual expectation is nonnegative. The additional restrictions of [1, Appendix D] are not part of our theorem.

On sufficiently large rings, summing any primal inequality cancels the two translates of $Y$. The terms of $H_N^2$ not included in the resulting sum are positive products of disjoint interactions. Consequently $H_N^2-\gamma H_N\succeq0$, which yields

$$
\gamma_n\le\liminf_{N\to\infty}\Delta_N.
\tag{2}
$$

## 3. Classical obstructions to universal convergence

For fixed locality n ≥ 5, summing the feasible primal inequality over a sufficiently large periodic ring cancels its coboundary and gives

$
Q_{n,N}(\gamma)=\sum_{i=1}^N\left(h_i^2+\sum_{s=1}^{n-3}\{h_i,h_{i+s}\}-\gamma h_i\right)\succeq0.
$

**Ising chain.** Let $h=(I-Z\otimes Z)/2$. The diagonal energies count domain walls, which occur in even numbers on a ring. Two walls are attainable for N ≥ 2, hence $\Delta_N=2$. For every fixed n choose a sufficiently large ring with exactly two walls separated in both cyclic directions by more than n−3 bonds. The expectation of Q is $2-2\gamma$, so $\gamma_n\le1$. Conversely $h_i^2=h_i$ and all pair products are positive, hence $Y=0,\gamma=1$ is feasible. Thus $\gamma_n=1$ at every considered level while the periodic limit is 2.

**Arbitrarily small relative certificate.** Fix q ≥ 3 and use the diagonal interaction

$
w(a,b)=\begin{cases}
0&b=a,\\
1/q&b=a+1\pmod q,\\
1&\text{otherwise},
\end{cases}\qquad a,b\in\mathbb Z/q\mathbb Z.
$

A nonzero periodic energy is at least 1: either a unit-energy bond occurs or the number of forward steps is a positive multiple of q. For N ≥ q a ring with exactly q forward steps attains energy 1. For fixed locality, separate all q forward steps by more than n−3 bonds cyclically. Their Q expectation is $1/q-\gamma$, forcing $\gamma_n\le1/q$. Since $h^2\succeq h/q$ and every product is diagonal and positive, $Y=0,\gamma=1/q$ is feasible. Consequently $\gamma_n=1/q$ for all n ≥ 5, whereas $\lim_N\Delta_N=1$.

Each example has distinct constant-product infinite frustration-free states, so neither violates the unique-state assumption of Theorem 1. These are exact elementary analytical proofs, not new Lean audit items; no separate priority claim is made. They refute universal convergence in the periodic-gap convention, not universal finite-level positive-gap detection.

## 4. MPS input and periodic local limits

For a word $\mathbf s$ of length $t$, put $A^{\mathbf s}=A^{s_1}\cdots A^{s_t}$. The block map $V_t:\mathbb C^D\otimes\mathbb C^D\to(\mathbb C^p)^{\otimes t}$ has columns

$$
(V_te_{ab})_{\mathbf s}=(A^{\mathbf s})_{ab}.
$$

Let $S_t=\operatorname{im}V_t$ and $P_t$ be its orthogonal projection. The standard injective-MPS transfer and parent-intersection theorems [2,3] provide the mathematical context; the required finite-matrix implications are established in the Lean development. More explicitly, after rescaling the tensor so that its primitive transfer radius is one:

* the Gram matrices $V_t^\dagger V_t$ converge to a positive definite tensor product of two endpoint matrices, so $V_t$ is injective and uniformly bounded above and below at all large lengths;
* the unnormalized periodic trace MPS $\Phi_N$, with coefficients $\operatorname{tr}(A^{s_1}\cdots A^{s_N})$, has norm tending to one, and its normalized fixed-block density matrices converge to those of $\omega$;
* the support of the infinite-state marginal on a sufficiently long interval of length $t$ is $S_t$; for a sufficiently large fixed parent range $k$, the common kernel of all translates of $q=I-P_k$ on any sufficiently long open interval is $S_t$.

For clarity, the first two assertions follow from the same transfer limit, which is derived from the block injection rather than postulated in the main theorem. In conjugate-first coordinates the transfer entries are $\mathcal E_{(a,c),(b,d)}=\sum_s\overline{A^s_{ab}}A^s_{cd}$. Its powers converge to a rank-one spectral projection; reshuffling its indices gives the Gram limit. Also $\|\Phi_N\|^2=\operatorname{tr}(\mathcal E^N)\to1$. For a fixed block and any fixed block observable, the periodic expectation is a contraction with the transfer power of the complementary block. Passing to the rank-one limit gives the infinite MPS marginal. Positive definite endpoint matrices give the support assertion. The intersection theorem is used only for fixed finite windows, not for the original Hamiltonian's open-chain kernels.

Every internal $h_i$ annihilates $S_t$ for sufficiently long $t$, by positivity and the support of the FF marginal. The same is true of any fully supported parent term $q_i$, by the block tensor factorization. In particular the periodic trace vector is FF for large $N$: expand it across a local interval as a linear combination of its MPS block columns. Translation invariance also treats the periodic seam. Write $\Omega_N=\Phi_N/\|\Phi_N\|$.

## 5. Local excitation inequalities and the periodic upper bound

For fixed local $B$, write $\psi_N=B\Omega_N$ and let

$$
D_B=\sum_{i:\,\operatorname{supp}h_i\cap\operatorname{supp}B\ne\varnothing}h_i B.
$$

For sufficiently large $N$, $H_N\psi_N=D_B\Omega_N$. Hence the first and second energy moments converge to $E(B)$ and $E_2(B)=\omega(D_B^\dagger D_B)$. Cauchy–Schwarz applied to the centered vector $(B-\langle\Omega_N,B\Omega_N\rangle I)\Omega_N$ and $H_N\psi_N$, followed by the local limit, gives $E(B)^2\le v(B)E_2(B)$. If $v(B)=0$ then $E(B)=0$. Otherwise $E(B)\ge gv(B)$. In either case,

$$
E_2(B)\ge g E(B).
\tag{3}
$$

For any fixed local positive contraction $X$ annihilating $\Omega_N$ at all large $N$, its expectation in $\psi_N$ is bounded by the squared norm of the centered vector. Thus

$$
E(B)\ge g\lim_N\langle\psi_N,X\psi_N\rangle.
\tag{4}
$$

Both inequalities extend by summation to finitely many fixed local excitations, also with $\Phi_N$ instead of $\Omega_N$ since $\|\Phi_N\|\to1$. No assumption on a periodic gap limit is made here.

Let $G_N$ project onto $\ker H_N$. For every fixed local operator $B$,

$$
\|G_N B G_N-\omega(B)G_N\|\longrightarrow0.
\tag{5}
$$

For self-adjoint $B$, failure would supply normalized periodic zero-energy vectors whose local expectation deviates by a fixed amount. Place the support near the center of the ring represented as a growing interval. A diagonal subsequence of finite-block density matrices converges to a consistent family of marginals. Each local interaction has zero limiting expectation, so this family defines an infinite FF state, contradicting uniqueness. Apply this to real and imaginary parts for general $B$.

It follows that $\|(I-G_N)B\Omega_N\|^2\to v(B)$. Since $H_NG_N=0$, the variational principle for the least positive eigenvalue gives, for every $v(B)>0$, $\limsup_N\Delta_N\le E(B)/v(B)$. Therefore

$$
\limsup_N\Delta_N\le g.
\tag{6}
$$

## 6. Buffered sewing and relative energy comparison

Choose a parent range $k$ and a fixed $m$ large enough for the MPS block inverse at length $m$ and the parent intersection property at length $m+1$. Take odd input size $n=2(m+s+1)+1$ and retained interval $I$ of length $2s+3=n-2m$. Insert a buffer of length $r+2$ so the ring is ordered first block, interior, last block, buffer. The two sites of the buffer adjacent to the old input form a one-site collar on each side of that input; its other $r$ sites lie outside the collar. This convention agrees with `PhysicalSewnAction`, `RawMomentLimits` and `PhysicalRelativeBridge`.

On the two endpoint blocks use $W=V_m\otimes V_m$ and let $P$ be its image projection. Let $G=W^{-1}P$, the left inverse on the image extended by zero on its orthogonal complement. Arrange the outer virtual endpoints as $O=(L_1,R_2)$ and the inner endpoints as $J=(R_1,L_2)$. Write

$$
\eta_0=D^{-1}\sum_{a,b}e_{ab}^{O}\otimes e_{ba}^{\mathrm{buf}},\qquad
C_j=|\eta_0\rangle\langle j|_O\otimes I_J
$$

with the indicated rearrangements of factors. The normalized vector $\eta_0$ ensures $\sum_j C_j^\dagger C_j=I$. The physical Kraus maps, extended by identity on $I$, are

$$
K_j^{(r)}=(V_m\otimes V_m\otimes V_{r+2})C_jG,\qquad
K_*^{(r)}v=((I-P)v)\otimes V_{r+2}e_{11}.
\tag{7}
$$

All output factors are placed in ring order. Explicitly, input virtual columns ordered as ((a,d),(b,c)) carry coefficients W_m(ℓ,ab) W_m(t,cd), and output columns ordered as (((a,d),(e,f)),(b,c)) carry coefficients W_m(ℓ,ab) W_m(t,cd) W_{r+2}(z,ef), where ℓ,t,z are the endpoint and buffer physical words. The formulas apply with V in place of W before whitening. The inner-pair inverse gauge is ordered as T_R^{-1} ⊗ T_L^{-1}, and cancels its corresponding output factors; the outer and buffer factors act by T ⊗ T on the reset vector. This matches PhysicalSewing.inputOrder, outputOrder and SewingGauge.actualReset. Product Gram bounds, the inverse on $P$, the reset mass identity and the orthogonal complement give constants $0<a\le b<\infty$, depending only on $m$ and the tensor, such that for all sufficiently large $r$,

$$
aI\preceq\sum_\nu (K_\nu^{(r)})^\dagger K_\nu^{(r)}\preceq bI.
\tag{8}
$$

Indeed, if the Gram bounds for $V_t$ are $l_t I\preceq V_t^\dagger V_t\preceq u_t I$, the good branches have bounds $l_m^2l_{r+2}/u_m^2$ and $u_m^2u_{r+2}/l_m^2$ on $P$. The complement has bounds $l_{r+2},u_{r+2}$. The inner tensor factor is unchanged, so these inequalities also hold for arbitrary entangled input vectors.

Let $P_{\rm ends}$ denote the product of the MPS support projections on the first and last $m+1$ sites; the windows are disjoint. The complement branch kills this space because its endpoint blocks are in $\operatorname{im}W$. On a product of the two window columns with arbitrary vector on the remaining middle sites, the good branches contract the old outer virtual endpoints with $\langle j|$ and replace them by the buffer contraction. In detail, if $L=A^{\mathbf s_{\rm first}}$, $R=A^{\mathbf s_{\rm last}}$, $B_r=A^{\mathbf s_{\rm buf}}$, and $A^i,A^t$ are the adjacent first and last interior site tensors, the sewn coefficient is proportional to

$$
\sum_{a,b}(A^t R)_{u b}(B_r)_{ba}(L A^i)_{a v}
=(A^t R B_r L A^i)_{uv}.
\tag{9}
$$

The old external endpoints contribute only a scalar depending on $j$. This is exactly a column of the MPS support on the cyclic window last $m+1$, buffer, first $m+1$. Such input columns span $\operatorname{im}P_{\rm ends}$, hence every interaction touching the modified endpoints or crossing a buffer seam annihilates $K_\nu P_{\rm ends}$. Interactions strictly internal to the buffer annihilate every output, since all buffer components belong to $S_{r+2}$.

Let $H_I$ contain the $L_n=n-2m-1$ interior bonds, and $H_{\partial}$ the remaining $2m+2$ bonds excluding those strictly internal to the buffer. Define $\sigma_r=\sum_\nu K_\nu^{(r)}\rho(K_\nu^{(r)})^\dagger$ for any positive input $\rho$. By identity action on $I$ and (8), and by boundary annihilation,

$$
\operatorname{Tr}(\sigma_r H_I)\le b\operatorname{Tr}(\rho H_I),\qquad
\operatorname{Tr}(\sigma_r H_{\partial})\le b(2m+2)\operatorname{Tr}\rho(I-P_{\rm ends}).
\tag{10}
$$

The second bound uses the fact that the positive boundary pullback is supported in $I-P_{\rm ends}$ and bounded above by $b(2m+2)I$. By the parent intersection property, the fixed $(m+1)$-site open parent Hamiltonian has kernel $S_{m+1}$. On the orthogonal complement of $S_{m+1}$ the parent Hamiltonian is strictly positive, so it dominates $g'_{m+1}(I-P_{m+1})$ for some $g'_{m+1}>0$ by finite dimensionality (any positive constant suffices if the complement is zero). The union bound for the two commuting endpoint projections yields

$$
I-P_{\rm ends}\preceq
\frac{\sum_{i:\,q_i\ {\rm in\ either\ end\ window}}q_i}{g'_{m+1}}.
\tag{11}
$$

For positive LTI $\rho$ with $\operatorname{Tr}(\rho q_1)=1$ and $\operatorname{Tr}(\rho h_1)=\epsilon$, every translated term of the same local range has the same expectation, by repeated restriction of the LTI marginal. Equations (10)–(11) give $\operatorname{Tr}(\sigma_r H_{n+r+2})\le bL_n\epsilon+B_m$, with $B_m=2b(2m+2)(m+2-k)/g'_{m+1}$.

Now put $X=I-P_{n-2m}$ on the interior. This is a local positive contraction annihilating the periodic MPS, and $\operatorname{Tr}(\sigma_r X)\ge a\operatorname{Tr}(\rho X)$.

For fixed $n,\rho$, write $\rho=RR^\dagger$ and use its columns as input vectors. For each Kraus branch and column index, the output in (7) can be expressed as $\sum_{a,b} f_{ab}\otimes V_{r+2}e_{ba}$ with coefficients independent of $r$: only the buffer map depends on $r$. In the physical order of the old input, let $F$ be the matrix with columns $f_{ab}$. Choose a left inverse $J_n V_n=I$, and define the local excitation operator $B=FJ_n$. Then $BV_n=F$ and the output is exactly $B\Phi_{n+r+2}$. In the whitened construction the fixed gauge factors are absorbed in $F$.

To pass the energy moments to the limit, consider the old $n$ sites with the two collar sites. Reordering the ring to collar, then remaining buffer, gives the lifted collar Hamiltonian $H^{\rm col}$ on $n+2$ sites; the rest is the sum of the bonds internal to the buffer of length $r+2$. The latter annihilates each output branch, including the complement branch. The full Hamiltonian and the collar Hamiltonian therefore have the same action on every output vector. This proves equality of first moments and, by equality of the squared norms of their actions, of second moments. It does not require the two Hamiltonian parts to commute. The retained support complement $X$ is also a fixed operator on the collar. For every fixed collar observable $C$, the limiting moment is the sum of $\omega(B^\dagger C B)$ over the finitely many fixed branch operators, with each $B$ lifted by identity on the collar sites. This is the identity `RawMomentLimits.rawMomentLimit`; `PhysicalSewnAction.actualSewnBranchAction` proves the exact Hamiltonian action, and `PhysicalRelativeBridge.retainedRawLift` identifies the retained complement. Hence (4) applies after taking $r\to\infty$ at fixed $n,\rho$. It follows that

$$
ag\operatorname{Tr}(\rho X)\le bL_n\epsilon+B_m.
\tag{12}
$$

**Lemma 2 (relative LTI comparison).** If $g>0$, there are $n_0$ and $C>0$ such that every positive LTI matrix on $n\ge n_0$ sites satisfies $\operatorname{Tr}(\rho q_1)\le C\operatorname{Tr}(\rho h_1)$.

First prove the comparison on odd input sizes as used above. If it fails at arbitrarily large odd sizes, choose arbitrarily large odd $n$ and positive LTI matrices violating comparison with constant $n^2$, rescaled to $\operatorname{Tr}(\rho_n q_1)=1$, so that $\epsilon_n=\operatorname{Tr}(\rho_n h_1)<n^{-2}$. (Restriction of LTI marginals preserves both expectations, so comparison at one finite level propagates to all larger levels.) Let $\tau_n=X(\rho_n)_I X$ be the compressed interior marginal. Every $h_i$ and $q_i$ fully inside the interior annihilates $S_{|I|}$; thus their expectations in $\tau_n$ remain $\epsilon_n$ and $1$, respectively. In particular $1\le\operatorname{Tr}\tau_n$, since $q_i\preceq I$. By (12), $\operatorname{Tr}\tau_n\le (bL_n\epsilon_n+B_m)/(ag)$, uniformly bounded. The normalized compressed states, on growing centered intervals, have a convergent diagonal subsequence of marginals. Every fixed $h_i$ has zero expectation in the limiting infinite state while a fixed parent projector $q_i$ has strictly positive expectation. This contradicts uniqueness of $\omega$, since $\omega(q_i)=0$. This proves the lemma on odd sizes. Restricting an LTI matrix of even size to the preceding odd interval preserves both fixed-range expectations; hence the same eventual bound extends to all sizes. No LTI condition on the compressed states or a trace bound on the original dual matrices is needed.

## 7. Whitening and second moments

Choose fixed invertible endpoint matrices $T_L,T_R$ such that

$$
W_s=V_s(T_L\otimes T_R),\qquad
l_s I\preceq W_s^\dagger W_s\preceq u_s I,\qquad l_s,u_s\to1.
$$

This follows from the strictly positive product Gram limit. We may choose $0<l_s\le1\le u_s$ for sufficiently large $s$. Replace $V_m,V_{r+2}$ in (7) by $W_m,W_{r+2}$. In the reset, replace $\eta_0$ by the normalized inverse image under the product of the endpoint transforms on the two outer and the two buffer indices. The inner endpoint transforms cancel against the inverse block map. In original coordinates (9) is unchanged up to a scalar from this normalization and from the input outer-index contraction. The complement uses $W_{r+2}e_{11}$; it still annihilates the good endpoint support. Thus the exact annihilation and the fixed local excitation representation remain valid.

The mass bounds for this whitened construction can be taken as

$$
a_{mr}=l_m^2 l_{r+2}/u_m^2,\qquad b_{mr}=u_m^2u_{r+2}/l_m^2.
$$

For fixed $m$ their limits as $r\to\infty$ are $a_m=(l_m/u_m)^2$ and $b_m=(u_m/l_m)^2$; both tend to one as $m\to\infty$.

Take a feasible matrix in (1). Write $e_0=\operatorname{Tr}(\rho h_1^2)$, $e_s=\operatorname{Tr}(\rho\{h_1,h_{1+s}\})$ and $F_n=e_0+\sum_{s=1}^{n-3}e_s$. Then $e_0\le1$, $e_1\ge-2$ and $e_s\ge0$ for $s\ge2$. The overlap bound follows from the positive square $(h_1+h_2)^2$ and LTI; disjoint terms commute. Counting interior pairs by separation gives

$$
\operatorname{Tr}(\rho H_I)=L_n,\qquad
\operatorname{Tr}(\rho H_I^2)
=L_ne_0+\sum_{s=1}^{L_n-1}(L_n-s)e_s
\le L_n F_n+2.
\tag{13}
$$

Identity action on the interior implies that $H_I$ intertwines with each rectangular Kraus map. Consequently the whitened output satisfies

$$
\operatorname{Tr}(\sigma_r H_{n+r+2})\ge a_{mr} L_n,\qquad
\operatorname{Tr}(\sigma_r H_I^2)\le b_{mr}(L_nF_n+2).
\tag{14}
$$

The positivity of the boundary-square pullback and its annihilation of $P_{\rm ends}$ give

$$
\sum_\nu K_\nu^\dagger H_{\partial}^2K_\nu
\preceq b_{mr}(2m+2)^2(I-P_{\rm ends}).
$$

By (11) and Lemma 2, for all sufficiently large $n$,

$$
\operatorname{Tr}(\sigma_r H_{\partial}^2)
\le C_{mr}:=\frac{2b_{mr}(2m+2)^2(m+2-k)C}{g'_{m+1}}.
\tag{15}
$$

Only the fixed-window positive gap is needed. All buffer-internal terms annihilate the range of $\sigma_r^{1/2}$, so the Hilbert–Schmidt triangle inequality applied to $H_{n+r+2}\sigma_r^{1/2}$ gives

$$
\operatorname{Tr}(\sigma_r H_{n+r+2}^2)
\le\big(\sqrt{b_{mr}(L_nF_n+2)}+\sqrt{C_{mr}}\big)^2.
$$

Apply (3) to the finitely many fixed local operators representing the outputs, then pass to $r\to\infty$ for fixed $n,\rho$. With $C_m=\lim_r C_{mr}$, (14) yields

$$
g a_m L_n\le
\big(\sqrt{b_m(L_nF_n+2)}+\sqrt{C_m}\big)^2.
$$

Every feasible dual matrix therefore obeys the same lower bound, and (1) gives

$$
\gamma_n\ge
\frac{(\sqrt{g a_mL_n}-\sqrt{C_m})_+^2}{b_mL_n}
-\frac{2}{L_n}.
\tag{16}
$$

For $g>0$, first take odd $n\to\infty$ at fixed $m$, then take $m\to\infty$. Equation (16) gives the lower limit on odd input sizes. The unrestricted hierarchy is eventually nondecreasing: extend a feasible certificate by an identity site and add the newly included positive disjoint-bond anticommutator. This gives the lower limit for all levels (`HierarchyMonotonicity.lowerEvenLevelsAll`, where the Lean cutoff index is one less than the number of sites). Combining (2) and (6) proves the two claimed limits. The order of the three limits is essential: no uniformity in the local excitation operators or their norms as the input changes is required.

If $g=0$, (6) and nonnegativity of the periodic gaps give $\Delta_N\to0$ and (2) gives $\gamma_n\le0$. For any feasible dual matrix, take $L_n=n-2$ consecutive bonds, whose largest separation is $n-3$. The same count as (13) gives $0\le L_nF_n+2$, hence

$$
-\frac{2}{n-2}\le\gamma_n\le0.
$$

This proves Theorem 1 in the remaining case. The proof is qualitative; quantitative rates are deferred to a later version.

## 8. Formal verification and scope

The theorem in this manuscript is accompanied by a complete finite-matrix Lean development. The following table maps the principal analytical statements to the certified source modules. All modules refer to the same proof-source commit, not to a mixture of development snapshots.

| Mathematical step | Lean declaration or module |
|---|---|
| Exact unrestricted primal/dual and periodic soundness | `ExactSDP`, `ActualSDP.actualStrongDuality`, `ActualSDP.optimalPeriodicSoundness` |
| Primitive normalization and joint Gram/transfer limit | `NormalizedGroundBridge.normalizedJointLimits` |
| Identification of limiting ground marginals | `PhysicalGroundIdentification.identifyGroundMarginal` |
| Fixed finite parent support and gap | `ParentWindowGap.actualFiniteParentGap`, `PhysicalLowerAssembly.existsParentEnd` |
| Actual whitened exterior and support data | `PhysicalSewingInstance.existsExteriorData`, `PhysicalSewingInstance.channelBounds` |
| Collar action and moment limit | `PhysicalSewnAction.actualSewnBranchAction`, `RawMomentLimits.rawMomentLimit` |
| Relative energy bootstrap and compactness | `PhysicalRelativeBridge.firstMomentBootstrap`, `PhysicalLowerAssembly.relativeFromFixedData` |
| Second-moment lower bound | `PhysicalLowerAssembly.fixedSDPBound` |
| Asymptotic mass ratios and cutoff limit | `NormalizedLowerAssembly.normalizedPositiveLower` |
| Full-kernel periodic Rayleigh upper bound | `PhysicalRayleighUpper.actualPeriodicInfUpper`, `PhysicalSpectralData.periodicDataFamily` |
| Both spectral-gap limits | `MainConvergence.ltiSpectralGapConvergence` |

The accepted audit on 9 December 2026 checked 893 distinct declared axiom reports with only propext, Classical.choice and Quot.sound allowed. See [VERIFICATION_893.md](VERIFICATION_893.md) and the [successful build](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48259298957). The accepted build reused 870 previously compiled declarations with identical source and dependency fingerprint and freshly compiled the final 23. A subsequent [clean project rebuild](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709) freshly compiled all project modules and passed all 893 reports; see the archived declaration list in `audit/axioms-clean.tsv`.

The original literature asks about a broader class of frustration-free spin systems. Section 3 gives classical counterexamples to universal convergence under the periodic-gap convention. Here the explicit injection and FF uniqueness hypotheses are essential to the argument. We have not established completeness of the modified, restricted numerical certification program of Appendix D of [1], or an effective convergence rate. The formal theorem uses arbitrary complex matrices, not an algorithm for exact certificates over a specified algebraic number field. Its conclusion concerns the exact mathematical optimum of the unrestricted program, rather than finite-precision numerical outputs.

A targeted literature screen on 9 December 2026 retrieved the original open question and catalogue statement, and distinguished the different finite-system NPA hierarchy of [5]. It did not identify a prior proof of this exact LTI thermodynamic convergence statement. This is not exhaustive and does not establish priority. Independent review should include the state-class correspondence, the exact SDP normalization and cutoff, the reset gauge and cyclic ordering, the fixed-operator representation, and the order of limits. All quantitative extensions remain outside the release scope.

## Conclusion

The classical obstructions show why increasing locality alone does not recover all global excitation constraints. Under the unique injective-MPS assumptions, relative energy control and whitened sewing instead force the sharp asymptotic lower bound, and the periodic Rayleigh upper bound yields the common limit. The result answers the specified qualitative convergence question, not universal gap detection or effective convergence rates. The positive theorem alone is covered by the 893-name audit.

## AI assistance

This work was researched with the assistance of Codex.

## References

1. K. S. Rai, I. Kull, P. Emonts, J. Tura, N. Schuch, F. Baccari, *A Hierarchy of Spectral Gap Certificates for Frustration-Free Spin Systems*, Quantum **10**, 2065 (2026). [DOI](https://doi.org/10.22331/q-2026-04-13-2065); [arXiv:2411.03680v3](https://arxiv.org/html/2411.03680v3).
2. D. Pérez-García, F. Verstraete, M. M. Wolf, J. I. Cirac, *Matrix Product State Representations*, Quantum Information and Computation **7**, 401–430 (2007). [arXiv:quant-ph/0608197](https://arxiv.org/abs/quant-ph/0608197).
3. J. I. Cirac, D. Pérez-García, N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states: Concepts, symmetries, theorems*, Rev. Mod. Phys. **93**, 045003 (2021), especially the parent-Hamiltonian and transfer-matrix discussion. [DOI](https://doi.org/10.1103/RevModPhys.93.045003).
4. Physics Open Problems, catalogue #058, *Completeness of the local translation-invariant spectral-gap SDP in one dimension*, [pinned problem statement](https://github.com/jgmcm/problems/blob/6eea3514ab25dc2c3f19bc7bebbd80aef7066ce4/catalogue/problems/058_lti_sdp_gap_hierarchy_completeness.txt), provisional status check 20 July 2026.
5. S. Rao, *A convergent hierarchy of spectral gap certificates for qubit Hamiltonians*, [arXiv:2510.08427v2](https://arxiv.org/abs/2510.08427v2) (first posted 9 October 2025; revised 2 October 2026; related finite-system hierarchy).
6. M. Á. Rozmán, A. Molnár and N. Schuch, *Lower Bounds on Spectral Gaps of Parent Hamiltonians via Tensor Networks*, [arXiv:2607.19078](https://arxiv.org/abs/2607.19078) (2026).
7. C. Fernández-González, N. Schuch, M. M. Wolf, J. I. Cirac and D. Pérez-García, *Frustration free gapless Hamiltonians for Matrix Product States*, [arXiv:1210.6613](https://arxiv.org/abs/1210.6613) (2012).
