# A buffered-sewing approach to completeness of the LTI spectral-gap hierarchy for injective MPS chains

**Research preprint · v0.1-preview · 8 December 2026**

This is an analytical proof manuscript for mathematical review, accompanied by a partial Lean formalization. The complete convergence theorem has not been certified in Lean or independently refereed. No priority claim is made.

## Abstract

We study the unrestricted local translation-invariant semidefinite hierarchy introduced by Rai et al. for lower certification of spectral gaps of frustration-free spin chains. For a nearest-neighbour interaction whose infinite frustration-free state is unique and represented by an eventually injective matrix product state, we give a buffered-sewing argument relating arbitrary positive locally translation-invariant dual matrices to finite-support excitations of periodic MPS vectors. A compactness argument controls the expectation of a standard parent projector by the original interaction, even when the original finite open-chain kernels are larger than the MPS support. Whitening the endpoint block maps then yields asymptotically sharp second-moment bounds. The argument gives convergence to a local variational gap, including the case in which this gap is zero, without assuming the existence of the periodic gap limit. In particular, it addresses the positive-gap injective-MPS case of the completeness question.

## 1. Setting and statement

Let the on-site Hilbert space be $\mathbb C^p$, and let $0\ne h\succeq0$ act on two adjacent sites, with $h\preceq I$. Write $h_i$ for the translate acting on sites $i,i+1$. Assume that there is exactly one infinite-chain state $\omega$ with $\omega(h_i)=0$ for every $i$, including among states not required to be translation invariant. Assume that $\omega$ is the translation-invariant MPS associated with a single eventually injective tensor $A=(A^s)_{s=1}^p$, of finite bond dimension $D$. Here eventual injectivity means that the block map defined below is injective at all sufficiently large lengths. We use the primitive transfer normalization.

For large $N$, put $H_N=\sum_{i=1}^N h_i$ on a periodic ring and denote by $\Delta_N$ its least strictly positive eigenvalue, above the full zero eigenspace. Existence of a periodic zero vector for large $N$ follows from the MPS construction below.

Define the local variational quantity

$$
g=\inf_{\substack{B\text{ finite support}\\v(B)>0}}\frac{E(B)}{v(B)},\qquad
v(B)=\omega(B^\dagger B)-|\omega(B)|^2,\qquad
E(B)=\sum_{i\in\mathbb Z}\omega(B^\dagger h_iB).
$$

The sum is finite: disjoint terms commute with $B$ and annihilate the frustration-free state in its quadratic form. Thus $0\le g<\infty$. There are local operators of positive variance, since a state on a full matrix algebra of dimension $p\ge2$ cannot be multiplicative on all its elements.

**Theorem 1 (analytical statement under review).** Under these assumptions, the unrestricted LTI SDP optimum $\gamma_n$ and the periodic gaps satisfy

$$
\lim_{n\to\infty}\gamma_n=\lim_{N\to\infty}\Delta_N=g.
$$

In particular, if the periodic gap has a positive limit $\Delta$, then $\gamma_n\to\Delta$. The result does not impose equality of the original open-chain kernels with the MPS support and does not require algebraic entries of $h$.

The target is the injective-MPS case of the open completeness question in §5 of [1], also recorded as catalogue problem 058 [4]. Uniqueness in the theorem is uniqueness of the infinite FF state. Every infinite FF state is a ground state in the local-stability sense, so uniqueness of the infinite ground state as in [4] supplies this assumption. No claim is made for uniqueness only within translation-invariant states.

## 2. The exact SDP and its soundness

We use the cutoff in [1, Eq. (9)] for nearest-neighbour interactions. For $n\ge5$ let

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

These are a matched primal and dual pair. The trace is not fixed. Strict feasibility of the dual follows by choosing the identity divided by $\operatorname{Tr}(h_1)$ on the $n$-site space. The inequality $\{h_1,h_2\}\succeq-h_1^2-h_2^2$ and LTI imply $\operatorname{Tr}(\rho C_n)\ge-\operatorname{Tr}(\rho h_1^2)\ge-1$. The other terms have disjoint supports and are positive. Hence the dual infimum is finite. Equivalently, the primal is feasible at $\gamma=-1$, taking $Y$ to be the embedded $h_1^2$ on $n-1$ sites. Finite-dimensional SDP Slater duality yields equality of the values and primal attainment. We do not require dual attainment.

The one extra disjoint term at distance $n-2$ in [1, Eq. (17)] can instead be included in both programs. All estimates below are unchanged, since its dual expectation is nonnegative. The additional restrictions of [1, Appendix D] are not part of our theorem.

On sufficiently large rings, summing any primal inequality cancels the two translates of $Y$. The terms of $H_N^2$ not included in the resulting sum are positive products of disjoint interactions. Consequently $H_N^2-\gamma H_N\succeq0$, which yields

$$
\gamma_n\le\liminf_{N\to\infty}\Delta_N.
\tag{2}
$$

## 3. MPS input and periodic local limits

For a word $\mathbf s$ of length $t$, put $A^{\mathbf s}=A^{s_1}\cdots A^{s_t}$. The block map $V_t:\mathbb C^D\otimes\mathbb C^D\to(\mathbb C^p)^{\otimes t}$ has columns

$$
(V_te_{ab})_{\mathbf s}=(A^{\mathbf s})_{ab}.
$$

Let $S_t=\operatorname{im}V_t$ and $P_t$ be its orthogonal projection. We use the standard injective-MPS transfer and parent-intersection theorems [2,3]. More explicitly, after rescaling the tensor so that its primitive transfer radius is one:

* the Gram matrices $V_t^\dagger V_t$ converge to a positive definite tensor product of two endpoint matrices, so $V_t$ is injective and uniformly bounded above and below at all large lengths;
* the unnormalized periodic trace MPS $\Phi_N$, with coefficients $\operatorname{tr}(A^{s_1}\cdots A^{s_N})$, has norm tending to one, and its normalized fixed-block density matrices converge to those of $\omega$;
* the support of the infinite-state marginal on a sufficiently long interval of length $t$ is $S_t$; for a sufficiently large fixed parent range $k$, the common kernel of all translates of $q=I-P_k$ on any sufficiently long open interval is $S_t$.

For clarity, the first two assertions follow from the same transfer limit. In conjugate-first coordinates the transfer entries are $\mathcal E_{(a,c),(b,d)}=\sum_s\overline{A^s_{ab}}A^s_{cd}$. Its powers converge to a rank-one spectral projection; reshuffling its indices gives the Gram limit. Also $\|\Phi_N\|^2=\operatorname{tr}(\mathcal E^N)\to1$. For a fixed block and any fixed block observable, the periodic expectation is a contraction with the transfer power of the complementary block. Passing to the rank-one limit gives the infinite MPS marginal. Positive definite endpoint matrices give the support assertion. The intersection theorem is used only for fixed finite windows, not for the original Hamiltonian's open-chain kernels.

Every internal $h_i$ annihilates $S_t$ for sufficiently long $t$, by positivity and the support of the FF marginal. The same is true of any fully supported parent term $q_i$, by the block tensor factorization. In particular the periodic trace vector is FF for large $N$: expand it across a local interval as a linear combination of its MPS block columns. Translation invariance also treats the periodic seam. Write $\Omega_N=\Phi_N/\|\Phi_N\|$.

## 4. Local excitation inequalities and the periodic upper bound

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

## 5. Buffered sewing and relative energy comparison

Choose a fixed $m$ large enough for the MPS block inverse at length $m$ and the parent intersection property at length $m+1$. Let $n$ be sufficiently large, and split the input into first and last $m$-site blocks and an interior $I$ of length $n-2m$. Insert a buffer of length $r$ to make the ring ordered first block, interior, last block, buffer.

On the two endpoint blocks use $W=V_m\otimes V_m$ and let $P$ be its image projection. Let $G=W^{-1}P$, the left inverse on the image extended by zero on its orthogonal complement. Arrange the outer virtual endpoints as $O=(L_1,R_2)$ and the inner endpoints as $J=(R_1,L_2)$. Write

$$
\eta_0=D^{-1}\sum_{a,b}e_{ab}^{O}\otimes e_{ba}^{\mathrm{buf}},\qquad
C_j=|\eta_0\rangle\langle j|_O\otimes I_J
$$

with the indicated rearrangements of factors. The normalized vector $\eta_0$ ensures $\sum_j C_j^\dagger C_j=I$. The physical Kraus maps, extended by identity on $I$, are

$$
K_j^{(r)}=(V_m\otimes V_m\otimes V_r)C_jG,\qquad
K_*^{(r)}v=((I-P)v)\otimes V_re_{11}.
\tag{7}
$$

All output factors are placed in ring order. Product Gram bounds, the inverse on $P$, the reset mass identity and the orthogonal complement give constants $0<a\le b<\infty$, depending only on $m$ and the tensor, such that for all sufficiently large $r$,

$$
aI\preceq\sum_\nu (K_\nu^{(r)})^\dagger K_\nu^{(r)}\preceq bI.
\tag{8}
$$

Indeed, if the Gram bounds for $V_t$ are $l_t I\preceq V_t^\dagger V_t\preceq u_t I$, the good branches have bounds $l_m^2l_r/u_m^2$ and $u_m^2u_r/l_m^2$ on $P$. The complement has bounds $l_r,u_r$. The inner tensor factor is unchanged, so these inequalities also hold for arbitrary entangled input vectors.

Let $P_{\rm ends}$ denote the product of the MPS support projections on the first and last $m+1$ sites; the windows are disjoint. The complement branch kills this space because its endpoint blocks are in $\operatorname{im}W$. On a product of the two window columns with arbitrary vector on the remaining middle sites, the good branches contract the old outer virtual endpoints with $\langle j|$ and replace them by the buffer contraction. In detail, if $L=A^{\mathbf s_{\rm first}}$, $R=A^{\mathbf s_{\rm last}}$, $B_r=A^{\mathbf s_{\rm buf}}$, and $A^i,A^t$ are the adjacent first and last interior site tensors, the sewn coefficient is proportional to

$$
\sum_{a,b}(A^t R)_{u b}(B_r)_{ba}(L A^i)_{a v}
=(A^t R B_r L A^i)_{uv}.
\tag{9}
$$

The old external endpoints contribute only a scalar depending on $j$. This is exactly a column of the MPS support on the cyclic window last $m+1$, buffer, first $m+1$. Such input columns span $\operatorname{im}P_{\rm ends}$, hence every interaction touching the modified endpoints or crossing a buffer seam annihilates $K_\nu P_{\rm ends}$. Interactions strictly internal to the buffer annihilate every output, since all buffer components belong to $S_r$.

Let $H_I$ contain the $L_n=n-2m-1$ interior bonds, and $H_{\partial}$ the remaining $2m+2$ bonds excluding those strictly internal to the buffer. Define $\sigma_r=\sum_\nu K_\nu^{(r)}\rho(K_\nu^{(r)})^\dagger$ for any positive input $\rho$. By identity action on $I$ and (8), and by boundary annihilation,

$$
\operatorname{Tr}(\sigma_r H_I)\le b\operatorname{Tr}(\rho H_I),\qquad
\operatorname{Tr}(\sigma_r H_{\partial})\le b(2m+2)\operatorname{Tr}\rho(I-P_{\rm ends}).
\tag{10}
$$

The second bound uses the fact that the positive boundary pullback is supported in $I-P_{\rm ends}$ and bounded above by $b(2m+2)I$. By the parent intersection property, the fixed $(m+1)$-site open parent Hamiltonian has kernel $S_{m+1}$. Its first positive eigenvalue $g'_{m+1}$ is strictly positive by finite dimensionality. The union bound for the two commuting endpoint projections yields

$$
I-P_{\rm ends}\preceq
\frac{\sum_{i:\,q_i\ {\rm in\ either\ end\ window}}q_i}{g'_{m+1}}.
\tag{11}
$$

For positive LTI $\rho$ with $\operatorname{Tr}(\rho q_1)=1$ and $\operatorname{Tr}(\rho h_1)=\epsilon$, every translated term of the same local range has the same expectation, by repeated restriction of the LTI marginal. Equations (10)–(11) give $\operatorname{Tr}(\sigma_r H_{n+r})\le bL_n\epsilon+B_m$, with $B_m=2b(2m+2)(m+2-k)/g'_{m+1}$.

Now put $X=I-P_{n-2m}$ on the interior. This is a local positive contraction annihilating the periodic MPS, and $\operatorname{Tr}(\sigma_r X)\ge a\operatorname{Tr}(\rho X)$.

For fixed $n,\rho$, decompose $\rho$ into finitely many rank-one summands. For each input vector $v$, each output in (7) can be expressed as $\sum_{a,b} f_{ab}\otimes V_r e_{ba}$ with $f_{ab}$ independent of $r$, because $r$ occurs only in the buffer map $V_r$. Injectivity of $V_n$ gives a fixed local operator $B$ with $BV_n e_{ab}=f_{ab}$, extended arbitrarily off the image. The output is exactly $B\Phi_{n+r}$ by expansion of the trace contraction. We may therefore use (4) for this finite family and take $r\to\infty$ while holding $n,\rho$ fixed. It follows that

$$
ag\operatorname{Tr}(\rho X)\le bL_n\epsilon+B_m.
\tag{12}
$$

**Lemma 2 (relative LTI comparison).** If $g>0$, there are $n_0$ and $C>0$ such that every positive LTI matrix on $n\ge n_0$ sites satisfies $\operatorname{Tr}(\rho q_1)\le C\operatorname{Tr}(\rho h_1)$.

If the conclusion fails, choose arbitrarily large $n$ and positive LTI matrices violating comparison with constant $n^2$, rescaled to $\operatorname{Tr}(\rho_n q_1)=1$, so that $\epsilon_n=\operatorname{Tr}(\rho_n h_1)<n^{-2}$. (Restriction of LTI marginals preserves both expectations, so comparison at one finite level propagates to all larger levels.) Let $\tau_n=X(\rho_n)_I X$ be the compressed interior marginal. Every $h_i$ and $q_i$ fully inside the interior annihilates $S_{|I|}$; thus their expectations in $\tau_n$ remain $\epsilon_n$ and $1$, respectively. In particular $1\le\operatorname{Tr}\tau_n$, since $q_i\preceq I$. By (12), $\operatorname{Tr}\tau_n\le (bL_n\epsilon_n+B_m)/(ag)$, uniformly bounded. The normalized compressed states, on growing centered intervals, have a convergent diagonal subsequence of marginals. Every fixed $h_i$ has zero expectation in the limiting infinite state while a fixed parent projector $q_i$ has strictly positive expectation. This contradicts uniqueness of $\omega$, since $\omega(q_i)=0$. This proves the lemma. No LTI condition on the compressed states or a trace bound on the original dual matrices is needed.

## 6. Whitening and second moments

Choose fixed invertible endpoint matrices $T_L,T_R$ such that

$$
W_s=V_s(T_L\otimes T_R),\qquad
l_s I\preceq W_s^\dagger W_s\preceq u_s I,\qquad l_s,u_s\to1.
$$

This follows from the strictly positive product Gram limit. We may choose $0<l_s\le1\le u_s$ for sufficiently large $s$. Replace $V_m,V_r$ in (7) by $W_m,W_r$. In the reset, replace $\eta_0$ by the normalized inverse image under the product of the endpoint transforms on the two outer and the two buffer indices. The inner endpoint transforms cancel against the inverse block map. In original coordinates (9) is unchanged up to a scalar from this normalization and from the input outer-index contraction. The complement uses $W_re_{11}$; it still annihilates the good endpoint support. Thus the exact annihilation and the fixed local excitation representation remain valid.

The mass bounds for this whitened construction can be taken as

$$
a_{mr}=l_m^2 l_r/u_m^2,\qquad b_{mr}=u_m^2u_r/l_m^2.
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
\operatorname{Tr}(\sigma_r H_{n+r})\ge a_{mr} L_n,\qquad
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

Only the fixed-window positive gap is needed. All buffer-internal terms annihilate the range of $\sigma_r^{1/2}$, so the Hilbert–Schmidt triangle inequality applied to $H_{n+r}\sigma_r^{1/2}$ gives

$$
\operatorname{Tr}(\sigma_r H_{n+r}^2)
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

For $g>0$, first take $n\to\infty$ at fixed $m$, then take $m\to\infty$. Equation (16) yields $\liminf_n\gamma_n\ge g$. Combining (2) and (6) proves the two claimed limits. The order of the three limits is essential: no uniformity in the local excitation operators or their norms as the input changes is required.

If $g=0$, (6) and nonnegativity of the periodic gaps give $\Delta_N\to0$ and (2) gives $\gamma_n\le0$. For any feasible dual matrix, take $L_n=n-2$ consecutive bonds, whose largest separation is $n-3$. The same count as (13) gives $0\le L_nF_n+2$, hence

$$
-\frac{2}{n-2}\le\gamma_n\le0.
$$

This proves Theorem 1 in the remaining case. The proof is qualitative; quantitative rates are deferred to a later version.

## 7. Review and verification boundaries

The mathematical mechanism is the buffered physical construction, the comparison on unnormalized LTI matrices, and the whitening estimate. Standard injective-MPS transfer and intersection facts and finite-dimensional SDP duality are used as mathematical literature inputs. The proof above must be independently checked, especially the identification of the hierarchy, virtual-to-physical factor ordering, support annihilation at both seams, and the order of limits in (12) and (16).

The release branch includes only the source tree from a previously successful strict Lean audit, plus documentation. The verified modules establish components of the argument; they do not yet certify Theorem 1. Later development commits are kept separate. See VERIFICATION.md.

A limited literature screen found the hierarchy question in [1, §5] and [4]; the finite-system NPA hierarchy in [5] is a distinct construction. This is not an exhaustive novelty search. This research preprint is not a claim of a first solution, publication acceptance, or independent verification.

## References

1. K. S. Rai, I. Kull, P. Emonts, J. Tura, N. Schuch, F. Baccari, *A Hierarchy of Spectral Gap Certificates for Frustration-Free Spin Systems*, Quantum **10**, 2065 (2026). [DOI](https://doi.org/10.22331/q-2026-04-13-2065); [arXiv:2411.03680v3](https://arxiv.org/html/2411.03680v3).
2. D. Pérez-García, F. Verstraete, M. M. Wolf, J. I. Cirac, *Matrix Product State Representations*, Quantum Information and Computation **7**, 401–430 (2007). [arXiv:quant-ph/0608197](https://arxiv.org/abs/quant-ph/0608197).
3. J. I. Cirac, D. Pérez-García, N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states: Concepts, symmetries, theorems*, Rev. Mod. Phys. **93**, 045003 (2021), especially the parent-Hamiltonian and transfer-matrix discussion. [DOI](https://doi.org/10.1103/RevModPhys.93.045003).
4. Physics Open Problems, catalogue #058, *Completeness of the local translation-invariant spectral-gap SDP in one dimension*, [pinned problem statement](https://github.com/jgmcm/problems/blob/6eea3514ab25dc2c3f19bc7bebbd80aef7066ce4/catalogue/problems/058_lti_sdp_gap_hierarchy_completeness.txt), provisional status check 20 July 2026.
5. *A convergent hierarchy of spectral gap certificates for qubit Hamiltonians*, [arXiv:2510.08427v2](https://arxiv.org/abs/2510.08427v2) (related finite-system hierarchy).
